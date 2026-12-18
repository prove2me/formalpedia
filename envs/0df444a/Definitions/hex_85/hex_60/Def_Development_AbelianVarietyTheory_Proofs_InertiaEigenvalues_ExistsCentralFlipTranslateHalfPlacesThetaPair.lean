-- Prove2me | Definitions.hex_85.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipTranslateHalfPlacesThetaPair
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralFlipTranslateHalfPlacesThetaPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:41:36.236599+00:00
-- url     : https://prove2.me/theorems/8560103c-d166-58f5-95e8-c0506beb0cec
-- title:
--   Exists Central Flip Translate Half Places Theta Pair
-- statement:
--   Definitions and structural lemmas for Exists Central Flip Translate Half Places Theta Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCentralFlipTranslateHalfPlacesThetaPair.lean

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_4c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCentralConjugateFlipScalarFiniteAdelicStatement
import Definitions.hex_08.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdemSumConjugatePlacesSubsetEqFlipStatement
import Definitions.hex_4e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipVacuumEqMultipleOfTranslateMeanStatement
import Definitions.hex_69.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MovedVacuumTranslateSumFlipScalarStatement
import Definitions.hex_88.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipMapsHalfTranslatesSpanStatement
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
end GlobalTheory.LevelSeries
end


