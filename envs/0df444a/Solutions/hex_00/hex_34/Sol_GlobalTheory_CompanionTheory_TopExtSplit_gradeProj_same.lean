-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TopExtSplit.gradeProj_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:19:26.865564+00:00
-- url     : https://prove2.me/submissions/24ebf5fa-502c-4c1b-9063-8572c6a67bb4

import Mathlib
import Definitions.hex_e6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsDetEquivOfSubsingleton
import Definitions.hex_a6.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExteriorPowerSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TopExtSplit
open GlobalTheory.TopExt
variable {R F H L : Type*} [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup H] [Module R H]
  [AddCommGroup L] [Module R L]
namespace GlobalTheory.CompanionTheory.TopExtSplit
theorem _root_.solution {n : ℕ} (x : ⋀[R]^n F) :
    gradeProj R F n (x : ExteriorAlgebra R F) = x := by
  change (DirectSum.decompose (fun k : ℕ => ⋀[R]^k F) (x : ExteriorAlgebra R F)) n = x
  rw [DirectSum.decompose_coe, DirectSum.of_eq_same]
end GlobalTheory.CompanionTheory.TopExtSplit
