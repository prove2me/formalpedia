-- Prove2me | solution 1 for ConicQuadIPM.Complementarity.explicit_form
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:10:04.079505+00:00
-- url     : https://prove2.me/submissions/f30f604e-5245-4cbd-a926-ef876e8a34f0

import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Definitions.hex_1c.hex_fd.Def_ConicQuadIPM_Complementarity_Setting
import Theorems.hex_e1.hex_0b.Thm_ConicQuadIPM_Complementarity_eq_61

open Matrix ConicQuadIPM.Complementarity
set_option autoImplicit false
set_option maxHeartbeats 800000

private lemma p2m_arrow_e1 {d : ℕ} (v : Fin d → ℝ) :
    arrow v *ᵥ e1 = v := by
  ext a
  change (∑ j : Fin d, arrow v a j * e1 j) = v a
  rw [Finset.sum_eq_single (⟨0, a.pos⟩ : Fin d)]
  · by_cases ha : a.val = 0
    · have he : a = (⟨0, a.pos⟩ : Fin d) := Fin.ext ha
      rw [← he]
      simp [arrow, e1, ha]
    · simp [arrow, e1, ha]
  · intro j _ hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    simp [e1, hj0]
  · simp

private lemma p2m_arrow_apply {d : ℕ} (u v : Fin d → ℝ) (a : Fin d) :
    (arrow u *ᵥ v) a =
      if a.val = 0 then u ⬝ᵥ v
      else coord u 0 * v a + coord v 0 * u a := by
  by_cases ha : a.val = 0
  · simp [mulVec, dotProduct, arrow, ha]
  · simp only [ha, if_false]
    have hrow : ∀ j : Fin d, arrow u a j * v j =
        (if j.val = 0 then u a * v j else 0) +
        (if j = a then coord u 0 * v j else 0) := by
      intro j
      by_cases hj0 : j.val = 0
      · have hja : j ≠ a := by
          intro he
          subst j
          exact ha hj0
        simp [arrow, ha, hj0, hja]
      · by_cases hja : j = a
        · subst j
          simp [arrow, ha]
        · simp [arrow, ha, hj0, hja, Ne.symm hja]
    change (∑ j : Fin d, arrow u a j * v j) = _
    simp_rw [hrow, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have hhead :
        (∑ j : Fin d, if j.val = 0 then u a * v j else 0) = u a * coord v 0 := by
      simp [coord, Finset.mul_sum, mul_ite]
    rw [hhead]
    ring

private lemma p2m_arrow_product_apply {d : ℕ} (u v : Fin d → ℝ) (a : Fin d) :
    ((arrow u * arrow v) *ᵥ e1) a =
      if a.val = 0 then u ⬝ᵥ v
      else coord u 0 * v a + coord v 0 * u a := by
  rw [← mulVec_mulVec, p2m_arrow_e1, p2m_arrow_apply]

private lemma p2m_arrow_products_zero_iff {d : ℕ} (hd : 0 < d) (u v : Fin d → ℝ) :
    ((arrow u * arrow v) *ᵥ e1 = 0 ∧ (arrow v * arrow u) *ᵥ e1 = 0) ↔
      (u ⬝ᵥ v = 0 ∧ ∀ j : Fin d, 1 ≤ j.val →
        coord u 0 * v j + coord v 0 * u j = 0) := by
  constructor
  · intro h
    constructor
    · have h0 := congrFun h.1 (⟨0, hd⟩ : Fin d)
      simpa only [p2m_arrow_product_apply, Fin.val_mk, if_true, Pi.zero_apply] using h0
    · intro j hj
      have h0 := congrFun h.1 j
      have hj0 : j.val ≠ 0 := by omega
      simpa only [p2m_arrow_product_apply, hj0, if_false, Pi.zero_apply] using h0
  · rintro ⟨hdot, htail⟩
    constructor
    · ext j
      by_cases hj : j.val = 0
      · simpa only [p2m_arrow_product_apply, hj, if_true, Pi.zero_apply] using hdot
      · simpa only [p2m_arrow_product_apply, hj, if_false, Pi.zero_apply] using
          htail j (by omega)
    · ext j
      by_cases hj : j.val = 0
      · simpa only [p2m_arrow_product_apply, hj, if_true, Pi.zero_apply, dotProduct_comm] using hdot
      · simpa only [p2m_arrow_product_apply, hj, if_false, Pi.zero_apply, add_comm] using
          htail j (by omega)

theorem solution {k : ℕ} (kind : Fin k → ConeKind) (n : Fin k → ℕ)
    (hwf : WellFormed kind n) (x s : (i : Fin k) → Fin (n i) → ℝ) (i : Fin k) :
    ((arrow (Tmat (kind i) (n i) *ᵥ x i) * arrow (Tmat (kind i) (n i) *ᵥ s i)) *ᵥ e1 = 0 ∧
      (arrow (Tmat (kind i) (n i) *ᵥ s i) * arrow (Tmat (kind i) (n i) *ᵥ x i)) *ᵥ e1 = 0) ↔
    (x i ⬝ᵥ s i = 0 ∧
      ∀ j : Fin (n i), 1 ≤ j.val →
        coord (Tmat (kind i) (n i) *ᵥ x i) 0 * (Tmat (kind i) (n i) *ᵥ s i) j +
          coord (Tmat (kind i) (n i) *ᵥ s i) 0 * (Tmat (kind i) (n i) *ᵥ x i) j = 0) := by
  have hd : 0 < n i := by
    have hw := hwf i
    cases h : kind i with
    | nonneg => have := hw.1 h; omega
    | quad => have := hw.2.1 h; omega
    | rot => have := hw.2.2 h; omega
  rw [p2m_arrow_products_zero_iff hd]
  rw [((ConicQuadIPM.Complementarity.eq_61 kind n hwf x s).1 i).2]
