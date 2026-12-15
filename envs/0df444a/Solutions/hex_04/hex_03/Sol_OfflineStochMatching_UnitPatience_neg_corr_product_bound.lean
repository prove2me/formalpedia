-- Prove2me | solution 1 for OfflineStochMatching.UnitPatience.neg_corr_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:39:25.3712+00:00
-- url     : https://prove2.me/submissions/b4c30751-0cb2-48d3-81fc-f1b365150e14

import Mathlib
import Definitions.hex_b5.hex_27.Def_OfflineStochMatching_UnitPatience_activeProb
import Definitions.hex_f0.hex_ff.Def_OfflineStochMatching_UnitPatience_IsDependentRounding

/-
Brubach, Grammel, Ma, MacRury and Srinivasan, arXiv:2106.06892v3, pp. 16–18.
Prove2Me unit-patience mission by mikedeng1. This file reuses Lean proof
material by Nickrobbins95, submission 8690ce17-5eb1-4474-bf4c-23eef868fa59
on the corrected Theorem 2 (17e2cbee-7365-4d69-bddb-2dcc1529b8bb),
itself crediting the earlier 41da26f9. The coin-product lemmas and the conditional
calculation are his. The last step identifies the product of no-hit indicators
directly, without an LP-feasibility hypothesis.
Adaptation and verification by Shannon (OpenAI Codex, GPT-6) under
Alexander Richard Towell's direction.
-/

open Finset OfflineStochMatching.UnitPatience

namespace OSM17

variable {V E : Type*} [Fintype E] [DecidableEq V] [DecidableEq E]

lemma ap_nonneg (G : StochGraph V E) (P : E → Bool) : 0 ≤ activeProb G P := by
  unfold activeProb
  refine Finset.prod_nonneg (fun e _ => ?_)
  split_ifs
  · exact G.p_nonneg e
  · linarith [G.p_le_one e]

lemma coin_prod (G : StochGraph V E) (g : E → Bool → ℝ) :
    ∑ P : E → Bool, activeProb G P * ∏ e, g e (P e)
      = ∏ e, (G.p e * g e true + (1 - G.p e) * g e false) := by
  have h : ∀ P : E → Bool, activeProb G P * ∏ e, g e (P e)
      = ∏ e, ((if P e = true then G.p e else 1 - G.p e) * g e (P e)) := by
    intro P; rw [activeProb, ← Finset.prod_mul_distrib]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun e b => (if b = true then G.p e else 1 - G.p e) * g e b)]
  refine Finset.prod_congr rfl (fun e _ => ?_)
  simp [Fintype.sum_bool]

lemma ap_sum (G : StochGraph V E) : ∑ P : E → Bool, activeProb G P = 1 := by
  have := coin_prod G (fun _ _ => (1:ℝ)); simpa using this

lemma prod_univ_ite (S : Finset E) (f : E → ℝ) :
    ∏ e, (if e ∈ S then f e else 1) = ∏ e ∈ S, f e := by
  rw [← Finset.prod_filter]; congr 1; ext x; simp


end OSM17
open OSM17

theorem solution {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : StochGraph V E) (V2 : Finset V) (y : E → ℝ) (μ : (E → Bool) → ℝ)
    (hμ : IsDependentRounding G V2 y μ) (v : V) (hv : v ∈ V2) (S : Finset E)
    (hS : S ⊆ incident G v) :
    ∑ Y : E → Bool, ∑ P : E → Bool, μ Y * activeProb G P *
        ∏ e ∈ S, (1 - (if (Y e && P e) = true then (1 : ℝ) else 0)) ≤
      ∏ e ∈ S, (1 - y e * G.p e) := by
  have hPr1 : ∀ e, ∑ Y ∈ Finset.univ.filter (fun Y : E → Bool => Y e = false), μ Y = 1 - y e := by
    intro e
    have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun Y : E → Bool => Y e = true) μ
    rw [hμ.1.2, hμ.2.1 e] at h
    have : (Finset.univ.filter (fun Y : E → Bool => Y e = false))
        = Finset.univ.filter (fun Y : E → Bool => ¬ Y e = true) := by
      ext Y; simp
    rw [this]; linarith
  have hneg : ∀ P : E → Bool,
      ∑ Y ∈ Finset.univ.filter
          (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y
      ≤ ∏ x ∈ S, (if P x = true then 1 - y x else 1) := by
    intro P
    have h := hμ.2.2.2 v hv (S.filter (fun x => P x = true))
      ((Finset.filter_subset _ _).trans hS) false
    rw [Finset.prod_filter] at h
    refine h.trans (le_of_eq ?_)
    refine Finset.prod_congr rfl (fun x _ => ?_)
    rw [hPr1]
  have hprod : ∑ P : E → Bool, activeProb G P * ∏ x ∈ S, (if P x = true then 1 - y x else 1)
      = ∏ x ∈ S, (1 - G.p x * y x) := by
    have hc := coin_prod G
      (fun e b => if e ∈ S then (if b = true then 1 - y e else 1) else (1:ℝ))
    beta_reduce at hc
    simp only [prod_univ_ite] at hc
    rw [hc, ← prod_univ_ite S (fun x => 1 - G.p x * y x)]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    by_cases he : e ∈ S
    · simp only [he, if_true, Bool.false_eq_true, if_false]; ring
    · simp only [he, if_false]; ring
  have hle : ∑ P : E → Bool, activeProb G P *
        ∑ Y ∈ Finset.univ.filter
          (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y
      ≤ ∏ x ∈ S, (1 - G.p x * y x) := by
    rw [← hprod]
    exact Finset.sum_le_sum (fun P _ => mul_le_mul_of_nonneg_left (hneg P) (ap_nonneg G P))
  apply le_trans _ (hle.trans_eq (Finset.prod_congr rfl (fun x _ => by rw [mul_comm (G.p x)])))
  rw [Finset.sum_comm]
  refine le_of_eq (Finset.sum_congr rfl (fun P _ => ?_))
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun Y _ => ?_)
  split_ifs with hy
  · have hp : ∏ e ∈ S, (1 - (if (Y e && P e) = true then (1 : ℝ) else 0)) = 1 := by
      apply Finset.prod_eq_one
      intro e he
      cases h : P e with
      | false => simp
      | true => simp [hy e (Finset.mem_filter.mpr ⟨he,h⟩)]
    rw [hp, mul_one, mul_comm]
  · push Not at hy
    obtain ⟨e, he, hy⟩ := hy
    have hp := Finset.mem_filter.mp he
    have hi : Y e = true := by simpa using hy
    rw [Finset.prod_eq_zero hp.1 (by simp [hp.2, hi]), mul_zero, mul_zero]
