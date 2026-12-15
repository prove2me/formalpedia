-- Prove2me | solution 1 for OfflineStochMatching.UnitPatience.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:40:04.768028+00:00
-- url     : https://prove2.me/submissions/b9114bca-23dc-408b-8f49-d601be6693c4

import Mathlib
import Definitions.hex_f0.hex_ff.Def_OfflineStochMatching_UnitPatience_IsDependentRounding
import Definitions.hex_71.hex_e8.Def_OfflineStochMatching_UnitPatience_IsWeightOrder
import Definitions.hex_3d.hex_73.Def_OfflineStochMatching_UnitPatience_expectStar

/-
Brubach, Grammel, Ma, MacRury and Srinivasan, arXiv:2106.06892v3, pp. 16–18.
Prove2Me unit-patience mission by mikedeng1. This file reuses Lean proof
material by Nickrobbins95, submission 8690ce17-5eb1-4474-bf4c-23eef868fa59
on the corrected Theorem 2 (17e2cbee-7365-4d69-bddb-2dcc1529b8bb),
itself crediting the earlier 41da26f9. Uses his Fv lemmas and adapts
the layer-cake induction and conditional probability argument. The new
independent first-success recursion, last-element shift and finite-index
conversion keep the exact product, with no LP hypothesis.
Adaptation and verification by Shannon (OpenAI Codex, GPT-6) under
Alexander Richard Towell's direction.
-/

open Finset OfflineStochMatching.UnitPatience

namespace OSM17

open Finset

/-- The reward of a list probed independently until its first success. -/
noncomputable def indValue {E : Type*} (w z : E → ℝ) : List E → ℝ
  | [] => 0
  | a :: L => w a * z a + (1 - z a) * indValue w z L

lemma indLast {E : Type*} (w z : E → ℝ) (L : List E) (a : E) :
    indValue w z (L ++ [a]) =
      w a * (1 - ((L ++ [a]).map (fun e => 1 - z e)).prod) +
        indValue (fun x => w x - w a) z L := by
  induction L with
  | nil => simp [indValue]
  | cons b L ih =>
    simp only [List.cons_append, indValue, ih, List.map_cons, List.prod_cons]
    ring

lemma indFin {E : Type*} (w z : E → ℝ) (L : List E) :
    ∑ i : Fin L.length, w (L.get i) * z (L.get i) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin L.length => j < i),
          (1 - z (L.get j)) = indValue w z L := by
  induction L with
  | nil => simp [indValue]
  | cons a L ih =>
    have sp : ∀ j : Fin L.length, (0 : Fin (L.length + 1)) < j.succ := fun j => Nat.succ_pos j.val
    have gs : ∀ j : Fin L.length, (a :: L).get j.succ = L.get j := fun _ => rfl
    rw [indValue, ← ih]
    simp only [List.length_cons, Fin.sum_univ_succ, Finset.prod_filter, Fin.prod_univ_succ,
      Fin.not_lt_zero, sp, Fin.succ_lt_succ_iff, if_true, if_false,
      Finset.prod_const_one, mul_one, List.get_cons_zero, gs]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring

/-- Value of the first hit edge of a list (0 if none). -/
def Fv {E : Type*} (w : E → ℝ) (h : E → Bool) (L : List E) : ℝ :=
  match L.find? h with
  | some e => w e
  | none => 0

lemma Fv_append_single {E : Type*} (w : E → ℝ) (h : E → Bool) (L : List E) (a : E)
    (hw : ∀ x ∈ L, w a ≤ w x) :
    Fv w h (L ++ [a]) = w a * (if ∃ x ∈ L ++ [a], h x = true then 1 else 0)
      + Fv (fun x => w x - w a) h L := by
  unfold Fv
  rw [List.find?_append]
  cases hL : L.find? h with
  | some x =>
    have hx : x ∈ L := List.mem_of_find?_eq_some hL
    have hhx : h x = true := List.find?_some hL
    have : ∃ y ∈ L ++ [a], h y = true := ⟨x, List.mem_append_left _ hx, hhx⟩
    rw [if_pos this]
    simp only [Option.some_or]
    ring
  | none =>
    have hno : ∀ y ∈ L, ¬ h y = true := by
      intro y hy; simpa using List.find?_eq_none.1 hL y hy
    by_cases ha : h a = true
    · have : ∃ y ∈ L ++ [a], h y = true := ⟨a, by simp, ha⟩
      rw [if_pos this]
      simp [ha]
    · have : ¬ ∃ y ∈ L ++ [a], h y = true := by
        rintro ⟨y, hy, hhy⟩
        rcases List.mem_append.1 hy with hy | hy
        · exact hno y hy hhy
        · simp at hy; subst hy; exact ha hhy
      rw [if_neg this]
      simp [ha]

lemma indBound {E ι : Type*} [Fintype ι] (π : ι → ℝ)
    (hit : ι → E → Bool) (z : E → ℝ) (L : List E) :
    ∀ (w : E → ℝ), L.Nodup → (∀ x ∈ L, 0 ≤ w x) → L.Pairwise (fun e f => w f ≤ w e) →
    (∀ S : List E, S.Nodup → (∀ x ∈ S, x ∈ L) →
      1 - (S.map (fun e => 1 - z e)).prod ≤ ∑ i, π i * (if ∃ x ∈ S, hit i x = true then 1 else 0)) →
    indValue w z L ≤ ∑ i, π i * Fv w (hit i) L := by
  induction L using List.reverseRecOn with
  | nil => intro w _ _ _ _; simp [Fv, indValue]
  | append_singleton L a ih =>
    intro w hnd hw hpw hq
    obtain ⟨hpL, -, hpLa⟩ := List.pairwise_append.1 hpw
    have hwa : ∀ x ∈ L, w a ≤ w x := fun x hx => hpLa x hx a (by simp)
    have hndL : L.Nodup := hnd.sublist (List.sublist_append_left L [a])
    have h1 := ih (fun x => w x - w a) hndL (fun x hx => sub_nonneg.2 (hwa x hx))
      (hpL.imp (fun h => sub_le_sub_right h _))
      (fun S hS hSL => hq S hS (fun x hx => List.mem_append_left _ (hSL x hx)))
    beta_reduce at h1
    have h2 := hq (L ++ [a]) hnd (fun x hx => hx)
    have hsum : ∑ i, π i * Fv w (hit i) (L ++ [a]) =
        w a * ∑ i, π i * (if ∃ x ∈ L ++ [a], hit i x = true then 1 else 0)
          + ∑ i, π i * Fv (fun x => w x - w a) (hit i) L := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Fv_append_single w (hit i) L a hwa]; ring
    rw [hsum]
    have hwa0 : 0 ≤ w a := hw a (by simp)
    rw [indLast]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hwa0) h1

section main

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

set_option maxHeartbeats 1000000 in
lemma hit_bound (G : StochGraph V E) (y : E → ℝ) (V2 : Finset V)
    (μ : (E → Bool) → ℝ) (hμ : IsDependentRounding G V2 y μ) (v : V) (hv : v ∈ V2)
    (S : Finset E) (hS : S ⊆ incident G v) :
    1 - ∏ x ∈ S, (1 - G.p x * y x) ≤
      ∑ Y : E → Bool, ∑ P : E → Bool,
        μ Y * activeProb G P * (if ∃ x ∈ S, Y x = true ∧ P x = true then 1 else 0) := by
  have hR : ∑ Y : E → Bool, ∑ P : E → Bool,
        μ Y * activeProb G P * (if ∃ x ∈ S, Y x = true ∧ P x = true then 1 else 0)
      = 1 - ∑ P : E → Bool, activeProb G P *
          ∑ Y ∈ Finset.univ.filter
            (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y := by
    have e1 : ∀ (Y P : E → Bool),
        μ Y * activeProb G P * (if ∃ x ∈ S, Y x = true ∧ P x = true then 1 else 0)
        = μ Y * activeProb G P - activeProb G P *
          (if ∀ e ∈ S.filter (fun x => P x = true), Y e = false then μ Y else 0) := by
      intro Y P
      by_cases h : ∃ x ∈ S, Y x = true ∧ P x = true
      · have h' : ¬ ∀ e ∈ S.filter (fun x => P x = true), Y e = false := by
          obtain ⟨x, hx, hxY, hPx⟩ := h
          intro hall
          have := hall x (by simp [hx, hPx])
          simp [hxY] at this
        rw [if_pos h, if_neg h']; ring
      · have h' : ∀ e ∈ S.filter (fun x => P x = true), Y e = false := by
          intro x hx
          simp only [Finset.mem_filter] at hx
          by_contra hY
          exact h ⟨x, hx.1, by simpa using hY, hx.2⟩
        rw [if_neg h, if_pos h']; ring
    simp_rw [e1, Finset.sum_sub_distrib]
    have A : ∑ Y : E → Bool, ∑ P : E → Bool, μ Y * activeProb G P = 1 := by
      simp_rw [← Finset.mul_sum, ap_sum, mul_one]; exact hμ.1.2
    have B : ∑ Y : E → Bool, ∑ P : E → Bool, activeProb G P *
          (if ∀ e ∈ S.filter (fun x => P x = true), Y e = false then μ Y else 0)
        = ∑ P : E → Bool, activeProb G P *
          ∑ Y ∈ Finset.univ.filter
            (fun Y : E → Bool => ∀ e ∈ S.filter (fun x => P x = true), Y e = false), μ Y := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun P _ => ?_)
      rw [← Finset.mul_sum, Finset.sum_filter]
    rw [A, B]
  rw [hR]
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
  exact sub_le_sub_left hle 1

lemma starWeight_eq (G : StochGraph V E) (σ : V → List E) (Y P : E → Bool) (v : V) :
    starWeight G σ Y P v = Fv G.w (fun e => Y e && P e) (σ v) := by
  unfold starWeight Fv algMatch
  split <;> split <;> simp_all

end main
end OSM17
open OSM17

theorem solution {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : StochGraph V E) (V2 : Finset V) (y : E → ℝ) (μ : (E → Bool) → ℝ)
    (hμ : IsDependentRounding G V2 y μ) (σ : V → List E) (hσ : IsWeightOrder G V2 σ)
    (v : V) (hv : v ∈ V2) (hw : ∀ e ∈ incident G v, 0 ≤ G.w e) :
    ∑ i : Fin (σ v).length, G.w ((σ v).get i) * (G.p ((σ v).get i) * y ((σ v).get i)) *
        ∏ j ∈ Finset.univ.filter (fun j : Fin (σ v).length => j < i),
          (1 - G.p ((σ v).get j) * y ((σ v).get j)) ≤
      expectStar G σ μ v := by
  obtain ⟨hnd, hmem, hpw⟩ := hσ v hv
  have hdel : incident G v = (σ v).toFinset := by
    ext e; simp [hmem e]
  have hq : ∀ S : List E, S.Nodup → (∀ x ∈ S, x ∈ σ v) →
      1 - (S.map (fun e => 1 - G.p e * y e)).prod ≤
        ∑ i : (E → Bool) × (E → Bool), μ i.1 * activeProb G i.2 *
          (if ∃ x ∈ S, (i.1 x && i.2 x) = true then 1 else 0) := by
    intro S hSnd hSL
    have hsub : S.toFinset ⊆ incident G v := by
      intro x hx; rw [hdel]; simp only [List.mem_toFinset] at hx ⊢; exact hSL x hx
    have h := hit_bound G y V2 μ hμ v hv S.toFinset hsub
    rw [List.prod_toFinset _ hSnd] at h
    refine h.trans (le_of_eq ?_)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun Y _ => Finset.sum_congr rfl (fun P _ => ?_))
    congr 1
    simp [List.mem_toFinset]
  have hab := indBound (fun i : (E → Bool) × (E → Bool) => μ i.1 * activeProb G i.2)
    (fun i e => i.1 e && i.2 e) (fun e => G.p e * y e) (σ v)
    G.w hnd (fun x hx => hw x ((hmem x).mp hx)) hpw hq
  refine le_trans (le_of_eq (indFin G.w (fun e => G.p e * y e) (σ v))) ?_
  refine hab.trans (le_of_eq ?_)
  rw [Fintype.sum_prod_type, expectStar]
  refine Finset.sum_congr rfl (fun Y _ => Finset.sum_congr rfl (fun P _ => ?_))
  rw [starWeight_eq]
