-- Prove2me | Definitions.hex_f4.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipVacuumEqMultipleOfTranslateMean
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralFlipVacuumEqMultipleOfTranslateMean
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:04:02.957477+00:00
-- url     : https://prove2.me/theorems/f40d9245-2a03-5236-b7c6-f17cc6b7799e
-- title:
--   Central Flip Vacuum Eq Multiple Of Translate Mean
-- statement:
--   Definitions and structural lemmas for Central Flip Vacuum Eq Multiple Of Translate Mean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CentralFlipVacuumEqMultipleOfTranslateMean.lean

import Mathlib
import Definitions.hex_4f.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFlipDet
import Definitions.hex_76.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FlipIdxNeZero
import Definitions.hex_02.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdemSumMulOfSubset
import Definitions.hex_0e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ApplyAddInfRat
import Definitions.hex_f0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EqZeroOfLintegralEqZero
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_4b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNeZeroOfIsVacO
import Definitions.hex_0c.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompAtMtOfMemGfC
import Definitions.hex_a0.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsLevelPointRepsConjugateHalfModLatticeStatement
import Definitions.hex_ac.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjugateHalfVacuumTranslateSumIsThetaFockVacuumStatement
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumTranslateSumFixedByFlippedLatticeStatement
import Definitions.hex_21.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacuumTranslateSumConjugateHalfNeZeroStatement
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
namespace GlobalTheory.LevelSeries
end GlobalTheory.LevelSeries
namespace GlobalTheory.LevelSeries
end GlobalTheory.LevelSeries


