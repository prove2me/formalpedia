-- Prove2me | Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryGramAdelicMatrixHaarEq
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryGramAdelicMatrixHaarEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T21:37:39.627859+00:00
-- url     : https://prove2.me/theorems/74774b0d-152a-5794-b2a4-e065115dbf79
-- title:
--   Map Mul Right Unitary Gram Adelic Matrix Haar Eq
-- statement:
--   Definitions and structural lemmas for Map Mul Right Unitary Gram Adelic Matrix Haar Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MapMulRightUnitaryGramAdelicMatrixHaarEq.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_fc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapPiEqOfMapAddHaarEq
import Definitions.hex_d8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsHermNDInvTranspose
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory
end GlobalTheory


