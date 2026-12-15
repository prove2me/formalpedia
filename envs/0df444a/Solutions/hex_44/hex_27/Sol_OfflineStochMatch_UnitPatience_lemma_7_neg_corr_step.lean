-- Prove2me | solution 1 for OfflineStochMatch.UnitPatience.lemma_7_neg_corr_step
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T14:39:50.85522+00:00
-- url     : https://prove2.me/submissions/938686ba-8fb4-40f4-8b30-499bb219df11

import Mathlib
import Definitions.hex_2d.hex_b3.Def_OfflineStochMatch_UnitPatience_Setting

/-
Brubach, Grammel, Ma, MacRury and Srinivasan, arXiv:2106.06892v3,
proof of Lemma 7, fourth display on p. 17 and (2) on p. 6.
Prove2Me statement and imported setting by mikedeng1.
The coin factorization and singleton argument adapt the reasoning of
Nickrobbins95, earlier Theorem 2 submission 1fbe504f-e5fc-452c-964b-35f2458ee2e4,
especially OSM41.coin_prod and OSM41.prob_bound.
The prefix reduction and direct no-hit proof are by Shannon (OpenAI Codex,
GPT-6) with Codex subagents under Alexander Richard Towell's direction.
-/

open Finset OfflineStochMatch.UnitPatience

namespace PrefixNoHit

open OfflineStochMatch.InfinitePatience
variable {E : Type} [Fintype E] [DecidableEq E]

lemma conditional (S : Finset E) (μ : Finset E → ℝ) (P : E → Bool) :
    (∑ Y, μ Y * ∏ e ∈ S, (1 - YP Y P e)) =
      PrAll μ (S.filter (fun e => P e = true)) false := by
  rw [PrAll, Finset.sum_filter]
  refine Finset.sum_congr rfl fun Y _ => ?_
  split_ifs with h
  · have hall : ∀ e ∈ S, 1 - YP Y P e = 1 := by
      intro e he
      have hmiss : ¬ (e ∈ Y ∧ P e = true) := by
        rintro ⟨hy, hp⟩
        exact (decide_eq_false_iff_not.mp (h e (mem_filter.mpr ⟨he, hp⟩))) hy
      simp [YP, hmiss]
    rw [Finset.prod_eq_one hall, mul_one]
  · simp only [decide_eq_false_iff_not] at h
    push Not at h
    obtain ⟨e, he, hy⟩ := h
    obtain ⟨hs, hp⟩ := mem_filter.mp he
    rw [Finset.prod_eq_zero hs (by simp [YP, hy, hp]), mul_zero]

lemma factor (p y : E → ℝ) (S : Finset E) :
    (∑ P : E → Bool, coinWeight p P *
      ∏ e ∈ S, (if P e = true then 1 - y e else 1)) =
        ∏ e ∈ S, (1 - y e * p e) := by
  let g (e : E) (b : Bool) := bern (p e) b * (if e ∈ S ∧ b = true then 1 - y e else 1)
  calc
    _ = ∑ P : E → Bool, ∏ e, g e (P e) := by
      refine Finset.sum_congr rfl fun P _ => ?_
      unfold g coinWeight
      rw [prod_mul_distrib]
      apply congrArg (_ * ·)
      have hS : univ.filter (fun e => e ∈ S) = S := by ext; simp
      conv_lhs => rw [← hS, prod_filter]
      refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S <;> simp [he]
    _ = ∏ e, ∑ b : Bool, g e b := (Fintype.prod_sum g).symm
    _ = _ := by
      have hS : univ.filter (fun e => e ∈ S) = S := by ext; simp
      conv_rhs => rw [← hS, prod_filter]
      refine prod_congr rfl fun e _ => ?_
      by_cases he : e ∈ S <;> simp [g, bern, Fintype.sum_bool, he] <;> ring

variable {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {G : BipGraph V₁ V₂ E} {y : E → ℝ} {t : V₂ → ℕ∞} {μ : Finset E → ℝ}

lemma missed (hμ : IsRounding G y t μ) (e : E) :
    PrAll μ {e} false = 1 - y e := by
  have hall := Finset.sum_filter_add_sum_filter_not univ (fun Y : Finset E => e ∈ Y) μ
  rw [hμ.sum_one, hμ.marginal e] at hall
  have hf : (univ.filter fun Y : Finset E => ∀ x ∈ ({e} : Finset E), decide (x ∈ Y) = false)
      = univ.filter (fun Y : Finset E => e ∉ Y) := by ext; simp
  rw [PrAll, hf]
  exact eq_sub_of_add_eq' hall

lemma no_hit (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (hμ : IsRounding G y t μ) (v : V₂) (S : Finset E) (hS : S ⊆ deltaR G v) :
    (∑ Y, μ Y * ∑ P : E → Bool, coinWeight p P * ∏ e ∈ S, (1 - YP Y P e)) ≤
      ∏ e ∈ S, (1 - y e * p e) := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm, ← factor p y S]
  refine Finset.sum_le_sum fun P _ => ?_
  simp_rw [mul_left_comm (μ _) (coinWeight p P), ← Finset.mul_sum, conditional]
  have hn : 0 ≤ coinWeight p P := by
    apply prod_nonneg
    intro e _
    unfold bern
    split
    · exact (hp e).1
    · exact sub_nonneg.mpr (hp e).2
  apply mul_le_mul_of_nonneg_left _ hn
  have hc := hμ.neg_corr v (S.filter (fun e => P e = true))
    ((Finset.filter_subset _ S).trans hS) false
  simpa only [Finset.prod_filter, missed hμ] using hc

end PrefixNoHit

theorem solution {V₁ V₂ E : Type} [Fintype E] [DecidableEq V₁] [DecidableEq V₂] [DecidableEq E]
    (G : BipGraph V₁ V₂ E) (w p y : E → ℝ) (t : V₂ → ℕ∞)
    (hw : ∀ e, 0 ≤ w e) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (hy : LPFeasible G p y t)
    (μ : Finset E → ℝ) (hμ : IsRounding G y t μ)
    (ord : V₂ → List E) (hord : IsWeightOrder G w ord) (v : V₂)
    (i : ℕ) (hi : i ≤ (ord v).length) :
    ∑ Y, μ Y * ∑ P : E → Bool, OfflineStochMatch.InfinitePatience.coinWeight p P *
        ∏ j ∈ univ.filter (fun j : Fin (ord v).length => j.val < i), (1 - YP Y P ((ord v).get j))
      ≤ ∏ j ∈ univ.filter (fun j : Fin (ord v).length => j.val < i),
          (1 - y ((ord v).get j) * p ((ord v).get j)) := by
  let J := univ.filter (fun j : Fin (ord v).length => j.val < i)
  have hinj : Function.Injective (ord v).get :=
    List.nodup_iff_injective_get.mp (hord v).1
  have hs : J.image (ord v).get ⊆ deltaR G v := by
    intro e he
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    exact mem_filter.mpr ⟨mem_univ _, ((hord v).2.1 _).mp (List.get_mem _ _)⟩
  have h := PrefixNoHit.no_hit p hp hμ v _ hs
  simp only [Finset.prod_image hinj.injOn] at h
  exact h
