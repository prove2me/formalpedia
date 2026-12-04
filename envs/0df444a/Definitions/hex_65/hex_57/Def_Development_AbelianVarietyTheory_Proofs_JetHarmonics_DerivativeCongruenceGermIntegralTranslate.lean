-- Prove2me | Definitions.hex_65.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivativeCongruenceGermIntegralTranslate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:45:09.377701+00:00
-- url     : https://prove2.me/theorems/6557dc1d-4998-5b99-8ca5-3d0bc35dc149
-- title:
--   Derivative Congruence Germ Integral Translate
-- statement:
--   Definitions and structural lemmas for Derivative Congruence Germ Integral Translate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DerivativeCongruenceGermIntegralTranslate.lean

import Mathlib
import Definitions.hex_81.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Jets_ColValMonomial
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_11.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CoeffDofSubMem
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveAppTop
import Definitions.hex_a5.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CharacterEqWeilPairing
import Definitions.hex_bf.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsIntegralExpansionsOfValuationGeStatement
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FnEigenEquationOfForallGeometricPointStatement
import Definitions.hex_12.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsLiftPointTranslationFieldPointStatement
import Definitions.hex_01.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EigenEquationTranslationKernelGenericFibreStatement
import Theorems.hex_05.hex_59.Thm_GlobalTheory_ExpInt_gs_scal
import Theorems.hex_9b.hex_c9.Thm_GlobalTheory_GenericCross_gs_scal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
open GlobalTheory GlobalTheory.FamGerm
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.EigenGerm
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt FB FGLaw ev pt Dof)
open GlobalTheory.FieldBaseChange (constVal constVal_specMap gs_scal)
open GlobalTheory.JetSer (fnVal IsSer1)
end GlobalTheory.EigenGerm


