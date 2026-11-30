-- Prove2me | solution 1 for GlobalTheory.ThLoc.GoodTwo.full_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:49:30.778612+00:00
-- url     : https://prove2.me/submissions/b1f90299-cf51-4df9-86d8-7062748f4146

import Mathlib
import Definitions.hex_71.hex_f3.Def_Formalism_PeriodIntegrals_GoodTwo
import Definitions.hex_78.hex_7e.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_Deuring
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_72.hex_eb.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_StatementH
import Definitions.hex_db.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ChainPC
import Definitions.hex_0d.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DyadicStableLattices_ExistsNormEqTwoPow
import Definitions.hex_3e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGoodReductionAlgebraicWeierstrassModel
import Definitions.hex_dd.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUnitConjugateNormTwoPowerTwoAdic
import Theorems.hex_cd.hex_b3.Thm_GlobalTheory_ThLoc_GoodTwo_deuring_lattice_homothety_two_adic
import Theorems.hex_80.hex_c0.Thm_GlobalTheory_ThLoc_GoodTwo_integral_root_cubic_X_add_sixteen_two_adic
import Theorems.hex_0a.hex_85.Thm_GlobalTheory_ThLoc_GoodTwo_unit_root_cubic_forces_unit_jInvariant
import Theorems.hex_1e.hex_fa.Thm_GlobalTheory_ThLoc_GoodTwo_full_of_steps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Filter Topology
open GlobalTheory GlobalTheory.ThLoc GlobalTheory.ThLoc.GoodTwo
open PI.GoodTwo
namespace GlobalTheory.ThLoc.GoodTwo
theorem _root_.solution (hW : TwoIsog) (hN : NormPow) (hC : Chain) (hP : UnitChoice) : Full :=
  full_of_steps deuring_lattice_homothety_two_adic hW hN hC integral_root_cubic_X_add_sixteen_two_adic unit_root_cubic_forces_unit_jInvariant hP
end GlobalTheory.ThLoc.GoodTwo
