-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_finitePlace_evalCone_le_9ece4bca17d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:46:34.457659+00:00
-- url     : https://prove2.me/submissions/d0e470de-8f18-4483-94d9-88097fe31e48

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_3a.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_LowerBound
import Theorems.hex_e1.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_isNonarchimedean_d020cbb2feee
import Theorems.hex_f7.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_finitePlace_monomial_le_182b166de7b5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Heights₂.Heights
theorem _root_.solution (v : FinitePlace K) (y : Cone n K) {f : MvPolynomial (Coord n) ℤ}
    {δ : ι → ℕ} (hf : IsWeightedHomogeneous (coordDeg n) f δ) :
    v (evalCone y f) ≤ ∏ k, (⨆ i, v (y k i)) ^ δ k := by
  classical
  have hR : 0 ≤ ∏ k, (⨆ i, v (y k i)) ^ δ k :=
    Finset.prod_nonneg fun k _ ↦ pow_nonneg (Real.iSup_nonneg fun i ↦ apply_nonneg v _) _
  rcases eq_or_ne f 0 with rfl | hf0
  · simpa [evalCone] using hR
  rw [evalCone, eval₂_eq]
  obtain ⟨m, hm, hle⟩ := (finitePlace_isNonarchimedean v).finset_image_add_of_nonempty
    (fun d ↦ (Int.castRingHom K) (coeff d f) * ∏ p ∈ d.support, y p.1 p.2 ^ d p)
    (support_nonempty.mpr hf0)
  refine hle.trans ?_
  rw [map_mul]
  have h1 : v ((Int.castRingHom K) (coeff m f)) ≤ 1 := by
    rw [eq_intCast]
    exact (finitePlace_isNonarchimedean v).apply_intCast_le_one
  calc v ((Int.castRingHom K) (coeff m f)) * v (∏ p ∈ m.support, y p.1 p.2 ^ m p)
      ≤ 1 * ∏ k, (⨆ i, v (y k i)) ^ δ k :=
        mul_le_mul h1 (finitePlace_monomial_le v y (hf (mem_support_iff.mp hm)))
          (apply_nonneg v _) zero_le_one
    _ = _ := one_mul _
end GroundTheory.Heights₂.Heights
