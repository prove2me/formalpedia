-- Prove2me | Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOMapHaar
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ActOMapHaar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T22:52:51.813185+00:00
-- url     : https://prove2.me/theorems/c3bd64d0-f82d-473f-bb64-306974cf141f
-- title:
--   Act OMap Haar
-- statement:
--   Definitions and structural lemmas for Act OMap Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ActOMapHaar.lean

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEqStatement
import Definitions.hex_ad.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMulRightUnitaryAdelicMatrixAddHaarStatement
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


