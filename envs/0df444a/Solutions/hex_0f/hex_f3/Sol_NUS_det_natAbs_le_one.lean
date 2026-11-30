-- Prove2me | solution 1 for NUS.det_natAbs_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:16:32.007546+00:00
-- url     : https://prove2.me/submissions/dad0d422-6952-46a0-8f6f-da955a6e796d

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Theorems.hex_ec.hex_2f.Thm_NUS_NearUni_comp

set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
namespace NUS
theorem _root_.solution : ∀ {N : ℕ} (A : Matrix (Fin N) (Fin N) ℤ),
    (∀ r, NearUni (A r)) → A.det.natAbs ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro A _
    rw [Matrix.det_fin_zero]
    exact le_refl 1
  | succ N ih =>
    intro A hA
    by_cases hall : ∀ r, (∃ c, A r c = 1) ∧ ∃ c, A r c = -1
    · -- every row has both a `+1` and a `-1`: all row sums vanish, so `det = 0`
      have hdet : A.det = 0 := by
        rw [← Matrix.exists_mulVec_eq_zero_iff]
        refine ⟨fun _ => 1, fun h => one_ne_zero (congrFun h 0), ?_⟩
        funext r
        obtain ⟨⟨cp, hcp⟩, cm, hcm⟩ := hall r
        have hcpm : cp ≠ cm := by
          intro h
          rw [h, hcm] at hcp
          norm_num at hcp
        have hzero : ∀ c ∈ (Finset.univ : Finset (Fin (N + 1))),
            c ∉ ({cp, cm} : Finset (Fin (N + 1))) → A r c * 1 = 0 := by
          intro c _ hc
          have hccp : c ≠ cp := fun h => hc (by simp [h])
          have hccm : c ≠ cm := fun h => hc (by simp [h])
          rcases (hA r).1 c with h1 | h1 | h1
          · exact absurd ((hA r).2.1 c cp h1 hcp) hccp
          · rw [h1, zero_mul]
          · exact absurd ((hA r).2.2 c cm h1 hcm) hccm
        show ∑ c, A r c * 1 = 0
        rw [← Finset.sum_subset (Finset.subset_univ ({cp, cm} : Finset (Fin (N + 1)))) hzero,
          Finset.sum_pair hcpm, hcp, hcm]
        norm_num
      rw [hdet]
      norm_num
    · -- some row misses `+1` or misses `-1`: it has at most one nonzero entry
      rcases not_forall.mp hall with ⟨r₀, hr₀⟩
      have hone : ∀ c c', A r₀ c ≠ 0 → A r₀ c' ≠ 0 → c = c' := by
        intro c c' hc hc'
        rcases (hA r₀).1 c with h1 | h1 | h1
        · rcases (hA r₀).1 c' with h2 | h2 | h2
          · exact (hA r₀).2.1 c c' h1 h2
          · exact absurd h2 hc'
          · exact absurd ⟨⟨c, h1⟩, ⟨c', h2⟩⟩ hr₀
        · exact absurd h1 hc
        · rcases (hA r₀).1 c' with h2 | h2 | h2
          · exact absurd ⟨⟨c', h2⟩, ⟨c, h1⟩⟩ hr₀
          · exact absurd h2 hc'
          · exact (hA r₀).2.2 c c' h1 h2
      by_cases hex : ∃ c₀, A r₀ c₀ ≠ 0
      · -- expand along the almost-zero row `r₀`
        obtain ⟨c₀, hc₀⟩ := hex
        rw [Matrix.det_succ_row A r₀,
          Finset.sum_eq_single_of_mem c₀ (Finset.mem_univ c₀) ?_]
        · rw [Int.natAbs_mul, Int.natAbs_mul]
          have h1 : ((-1 : ℤ) ^ ((r₀ : ℕ) + (c₀ : ℕ))).natAbs = 1 := by
            rw [Int.natAbs_pow]
            norm_num
          have h2 : (A r₀ c₀).natAbs = 1 := by
            rcases (hA r₀).1 c₀ with h | h | h
            · rw [h]; rfl
            · exact absurd h hc₀
            · rw [h]; rfl
          have h3 : ((A.submatrix r₀.succAbove c₀.succAbove).det).natAbs ≤ 1 := by
            apply ih
            intro r'
            exact (hA (r₀.succAbove r')).comp Fin.succAbove_right_injective
          rw [h1, h2, one_mul, one_mul]
          exact h3
        · intro c _ hcne
          have hc : A r₀ c = 0 := by
            by_contra h
            exact hcne (hone c c₀ h hc₀)
          rw [hc, mul_zero, zero_mul]
      · -- the row is zero
        have hz : ∀ c, A r₀ c = 0 := by
          intro c
          by_contra h
          exact hex ⟨c, h⟩
        rw [Matrix.det_eq_zero_of_row_eq_zero r₀ hz]
        norm_num
end NUS
