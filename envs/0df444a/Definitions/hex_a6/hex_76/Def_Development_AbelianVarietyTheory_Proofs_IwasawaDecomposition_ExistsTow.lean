-- Prove2me | Definitions.hex_a6.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTow
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:04:33.418935+00:00
-- url     : https://prove2.me/theorems/a6762cba-abf8-57f7-8b7e-16a86340b5da
-- title:
--   Exists Tow
-- statement:
--   Definitions and structural lemmas for Exists Tow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTow.lean

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
namespace GlobalTheory.TowerSpaces
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.TowerSpaces


