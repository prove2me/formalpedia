-- Prove2me | solution 1 for DirectedGlobalMincut.Sampling.algorithm_1_sparse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:23:52.922138+00:00
-- url     : https://prove2.me/submissions/093e35c3-44c8-4c9e-9cbf-c036be7b4296

import Mathlib
import Theorems.hex_54.hex_63.Thm_DirectedGlobalMincut_Sampling_cut_polytope_caratheodory
import Theorems.hex_fd.hex_3d.Thm_DirectedGlobalMincut_Sampling_two_arborescence_decomposition

open Classical
open DirectedGlobalMincut.Sampling

namespace ASP

variable {n m : ℕ}

lemma inc_eq (A : Finset (Fin m)) (e : Fin m) :
    incidence A e = ((if e ∈ A then 1 else 0 : ℕ) : ℝ) := by
  unfold incidence; split_ifs <;> simp

end ASP

theorem solution {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m)) (hT : IsTree G r T)
    (h : Fin m → ℝ) (h0 : ∀ e, 0 ≤ h e) (htot : ∑ e, h e = (n : ℝ) - 1)
    (hcut : ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + h e) S) :
    ∃ (k : ℕ) (p : Fin k → ℝ) (T' : Fin k → Finset (Fin m)), k ≤ 2 * (m + 1) ∧
      (∀ i, 0 < p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsTree G r (T' i)) ∧
      ∀ e, ∑ i, p i * incidence (T' i) e = (incidence T e + h e) / 2 := by
  obtain ⟨k, c, R, hk, hc0, hc1, hR, hdec⟩ :=
    cut_polytope_caratheodory G r T hT h h0 htot hcut
  have hpair : ∀ i, ∃ T₁ T₂ : Finset (Fin m), IsTree G r T₁ ∧ IsTree G r T₂ ∧
      ∀ e, incidence T₁ e + incidence T₂ e = incidence T e + incidence (R i) e := by
    intro i
    obtain ⟨_, htotR, hcutR⟩ := hR i
    have hf : ∑ e, (if e ∈ R i then 1 else 0 : ℕ) = n - 1 := by
      have : ((∑ e, (if e ∈ R i then 1 else 0 : ℕ) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sum, Nat.cast_sub (Fin.pos r), Nat.cast_one, ← htotR]
        apply Finset.sum_congr rfl; intro e _; rw [ASP.inc_eq]
      exact_mod_cast this
    have hc2 : ∀ S, IsRootedCut r S → 2 ≤ ∑ e ∈ G.enteringArcs S,
        ((if e ∈ T then 1 else 0) + (if e ∈ R i then 1 else 0) : ℕ) := by
      intro S hS
      have h1 := hcutR S hS
      simp only [cutWeight] at h1
      have h2 : ((2 : ℕ) : ℝ) ≤ ((∑ e ∈ G.enteringArcs S,
          ((if e ∈ T then 1 else 0) + (if e ∈ R i then 1 else 0) : ℕ) : ℕ) : ℝ) := by
        rw [Nat.cast_sum]
        simp only [Nat.cast_add, ← ASP.inc_eq]
        simpa using h1
      exact_mod_cast h2
    obtain ⟨T₁, T₂, h1, h2, h3⟩ := two_arborescence_decomposition G r T hT _ hf hc2
    refine ⟨T₁, T₂, h1, h2, fun e => ?_⟩
    rw [ASP.inc_eq, ASP.inc_eq, ASP.inc_eq, ASP.inc_eq, ← Nat.cast_add, ← Nat.cast_add, h3 e]
  choose T₁ T₂ hT1 hT2 hsum using hpair
  let T' : Fin k × Bool → Finset (Fin m) := fun x => if x.2 then T₁ x.1 else T₂ x.1
  let p : Fin k × Bool → ℝ := fun x => c x.1 / 2
  let eqv := Fintype.equivFin (Fin k × Bool)
  refine ⟨Fintype.card (Fin k × Bool), fun j => p (eqv.symm j), fun j => T' (eqv.symm j),
    ?_, fun j => ?_, ?_, fun j => ?_, fun e => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; omega
  · have := hc0 (eqv.symm j).1; simp only [p]; positivity
  · rw [Equiv.sum_comp eqv.symm p]
    simp only [p, Fintype.sum_prod_type, Fintype.sum_bool]
    rw [← hc1]; apply Finset.sum_congr rfl; intro i _; ring
  · simp only [T']; split_ifs
    · exact hT1 _
    · exact hT2 _
  · rw [Equiv.sum_comp eqv.symm (fun x => p x * incidence (T' x) e)]
    simp only [p, T', Fintype.sum_prod_type, Fintype.sum_bool, if_true, Bool.false_eq_true,
      if_false]
    have : ∀ i, c i / 2 * incidence (T₁ i) e + c i / 2 * incidence (T₂ i) e =
        c i / 2 * (incidence T e + incidence (R i) e) := by
      intro i; rw [← mul_add, hsum i e]
    simp_rw [this]
    rw [hdec e]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, ← Finset.sum_div, hc1]
    have : ∑ i, c i / 2 * incidence (R i) e = (∑ i, c i * incidence (R i) e) / 2 := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
    rw [this]; ring
