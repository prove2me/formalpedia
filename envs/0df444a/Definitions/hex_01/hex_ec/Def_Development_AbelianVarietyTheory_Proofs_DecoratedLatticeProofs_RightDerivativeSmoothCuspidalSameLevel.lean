-- Prove2me | Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightDerivativeSmoothCuspidalSameLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RightDerivativeSmoothCuspidalSameLevel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T09:30:23.420229+00:00
-- url     : https://prove2.me/theorems/01ec4926-b13d-5fb4-ae1d-f643e0a22e4a
-- title:
--   Right Derivative Smooth Cuspidal Same Level
-- statement:
--   Definitions and structural lemmas for Right Derivative Smooth Cuspidal Same Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RightDerivativeSmoothCuspidalSameLevel.lean

import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_0e.hex_1e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnifModGrowthOfIsUnifModerate
import Definitions.hex_65.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RderMemAutFormsCuspForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta MeasureTheory NumberField Matrix GlobalTheory.CuspGeo
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Mem.Th GlobalTheory.Cusp GlobalTheory.Mem.AutSpace GlobalTheory.Mem.RealTranslate
open scoped TensorProduct Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CuspStab
end GlobalTheory.CuspStab
end


