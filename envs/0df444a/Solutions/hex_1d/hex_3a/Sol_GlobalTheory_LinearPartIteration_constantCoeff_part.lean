-- Prove2me | solution 1 for GlobalTheory.LinearPartIteration.constantCoeff_part
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:10:12.452479+00:00
-- url     : https://prove2.me/submissions/4a624004-7657-4497-b2a1-e49c44a6bbcd

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_80.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantDerivationFormalGroupLawIsLinearStatement
import Definitions.hex_bf.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantCoeffIteratePInvariantDerivationMulStatement
import Definitions.hex_38.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterateLinearPart
import Theorems.hex_c8.hex_a1.Thm_GlobalTheory_LinearPartIteration_coeff_part
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries
open GlobalTheory GlobalTheory.LinearPartIteration
variable {R : Type} [CommRing R] {d : ℕ}
theorem solution (F : MvPowerSeries (Fin d) R) (j : Fin d) :
    constantCoeff (part F j) = coeff (Finsupp.single j 1) F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_part]
  simp
