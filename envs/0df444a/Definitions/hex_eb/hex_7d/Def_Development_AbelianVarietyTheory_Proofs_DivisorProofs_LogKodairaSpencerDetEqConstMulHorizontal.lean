-- Prove2me | Definitions.hex_eb.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerDetEqConstMulHorizontal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogKodairaSpencerDetEqConstMulHorizontal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-11T06:16:40.640702+00:00
-- url     : https://prove2.me/theorems/eb7df39b-edf4-52e9-9942-59b36d4b8df7
-- title:
--   Log Kodaira Spencer Det Eq Const Mul Horizontal
-- statement:
--   Definitions and structural lemmas for Log Kodaira Spencer Det Eq Const Mul Horizontal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogKodairaSpencerDetEqConstMulHorizontal.lean

import Mathlib
import Definitions.hex_09.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBaseFrame
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_00.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLieCombIffIsCombAt
import Definitions.hex_1e.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalRingPointDualNumberSndLinearDerivation
import Definitions.hex_6a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualNumberTangentPointOfLogarithmicDerivatStatement
import Definitions.hex_10.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentDerivativeLinearInKodairaSpencerMatrixOfIStatement
import Definitions.hex_73.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BalancedSymmetricPairMatrixHorizontalSingleStatement
import Definitions.hex_ea.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFlagTangentConjugateMatrixChangeEqOneStatement
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LogPole
end GlobalTheory.LogPole


