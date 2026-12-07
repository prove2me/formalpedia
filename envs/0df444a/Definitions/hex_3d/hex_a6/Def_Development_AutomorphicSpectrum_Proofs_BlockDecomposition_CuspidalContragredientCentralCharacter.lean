-- Prove2me | Definitions.hex_3d.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalContragredientCentralCharacter
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalContragredientCentralCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:31.906075+00:00
-- url     : https://prove2.me/theorems/3da67f97-6831-59f1-a112-faaf572d04fb
-- title:
--   Cuspidal Contragredient Central Character
-- statement:
--   Definitions and structural lemmas for Cuspidal Contragredient Central Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalContragredientCentralCharacter.lean

import Mathlib
import Definitions.hex_8f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulVec
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_a8.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassCuspidal
import Definitions.hex_da.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUniformiser
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraMapIntertwiningMapBijectiveOfIsSmooth
import Definitions.hex_b0.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCuspidalOfIsSupercuspidal
import Definitions.hex_a4.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSupercuspidalOfIsCuspidal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibOrd GlobalTheory.SplitWeil GlobalTheory.JHMult GlobalTheory.CompanionTheory.BZShell GlobalTheory.CompanionTheory.MirPair
namespace GlobalTheory.CompanionTheory.ContraCusp
end GlobalTheory.CompanionTheory.ContraCusp


