-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalSpectrum.val_inv_mul_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:38:25.561226+00:00
-- url     : https://prove2.me/submissions/058ef6ff-e106-40f6-9acf-627182471bae

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
import Theorems.hex_6a.hex_07.Thm_GroundTheory_Automorphic_CuspidalSpectrum_altPoint_mul_altPoint
import Theorems.hex_92.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_altPoint_neg_mul
import Theorems.hex_9e.hex_05.Thm_GroundTheory_Automorphic_CuspidalSpectrum_val_inv_eq_of_val_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (ν : Measure (ArchUnits K n)) [ν.IsHaarMeasure] {β : ArchMatrix K n → ℝ}
namespace GroundTheory.Automorphic.CuspidalSpectrum
theorem _root_.solution {k : ℕ} {Y : Fin k → ArchMatrix K n} (hY : ∀ i j, Y i * Y j = 0)
    {C : ArchUnits K n} {ε : Fin k → Bool} (hC : (C : ArchMatrix K n) = 1 + altPoint Y ε)
    (A : ArchUnits K n) :
    ((C⁻¹ * A : ArchUnits K n) : ArchMatrix K n) =
      (A : ArchMatrix K n) + altPoint (fun i => -(Y i * (A : ArchMatrix K n))) ε := by
  rw [Units.val_mul, val_inv_eq_of_val_eq (altPoint_mul_altPoint hY ε) hC, altPoint_neg_mul,
    sub_mul, one_mul, sub_eq_add_neg]
end GroundTheory.Automorphic.CuspidalSpectrum
