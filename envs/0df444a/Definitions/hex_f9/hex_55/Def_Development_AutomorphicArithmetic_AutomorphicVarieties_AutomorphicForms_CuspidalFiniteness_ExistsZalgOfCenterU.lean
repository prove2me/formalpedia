-- Prove2me | Definitions.hex_f9.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CuspidalFiniteness_ExistsZalgOfCenterU
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T10:06:40.976065+00:00
-- url     : https://prove2.me/theorems/f955a9bf-931e-5d41-b7de-57c50c507eec
-- title:
--   Exists Zalg Of Center U
-- statement:
--   Definitions and structural lemmas for Exists Zalg Of Center U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CuspidalFiniteness/ExistsZalgOfCenterU.lean

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_4b.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConstantTermEqZeroOfIsCuspidal
import Definitions.hex_bf.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsKFiniteTotallyRealModelOfIsKFinite
import Definitions.hex_44.hex_b4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ModerateGrowthTotallyRealModelOfModerateGrowth
import Definitions.hex_4a.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_MapCenterEnvelopingProductGLMemCapelliAlgebra
import Definitions.hex_76.hex_75.Def_GroundTheory_AutomorphicForms_UnitaryAdmissible_CuspFinite
import Theorems.hex_ba.hex_6f.Thm_UpperTheory_isArchSmooth_of_contDiff_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep UpperTheory.V GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
attribute [local instance 100] LieRing.ofAssociativeRing
namespace UpperTheory.V.Af.CuspFin
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {a : ℕ}
def toArch (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) : TR.Sm F a →ₗ[ℂ] archSmooth F a :=
  Submodule.inclusion fun φ h => UpperTheory.isArchSmooth_of_contDiff_chart F a φ h
end UpperTheory.V.Af.CuspFin


