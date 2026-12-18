-- Prove2me | Definitions.hex_2e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipThetaTranslateHalfLevel
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipThetaTranslateHalfLevel
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-17T23:48:58.943481+00:00
-- url     : https://prove2.me/theorems/2e56d5cf-18b3-5960-a12c-90be915bdbc3
-- title:
--   Exists Central Flip Theta Translate Half Level
-- statement:
--   Definitions and structural lemmas for Exists Central Flip Theta Translate Half Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCentralFlipThetaTranslateHalfLevel.lean

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_d6.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaKernelFockVectorEqOfFinitePointMoveStatement
import Definitions.hex_86.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipTranslateHalfPlacesThetaPairStatement
import Definitions.hex_a1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipScalarMemCoefficientRingAuxiliaryLevelStatement
import Definitions.hex_dc.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipScalarPrimePowIntegralAtLevelPlacesStatement
import Definitions.hex_bf.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HalfTranslatesLeLevelHalfTranslatesOfDvdStatement
import Definitions.hex_41.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIdempotentSumSubsetAndConjugateFlipStatement
import Definitions.hex_35.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelHalfLeConjPlaceOfNotLeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open GlobalTheory.SingleDatum GlobalTheory.CoverRead
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory.LevelSeries
noncomputable section
namespace GlobalTheory.LevelSeries
variable {D : D7}
end GlobalTheory.LevelSeries
end


