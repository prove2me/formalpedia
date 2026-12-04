-- Prove2me | Definitions.hex_d0.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLevelGroupFaceLevelIffFlagGroup
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemLevelGroupFaceLevelIffFlagGroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:24:26.68735+00:00
-- url     : https://prove2.me/theorems/d0ed520a-5371-5032-a256-91e899a4fdef
-- title:
--   Mem Level Group Face Level Iff Flag Group
-- statement:
--   Definitions and structural lemmas for Mem Level Group Face Level Iff Flag Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemLevelGroupFaceLevelIffFlagGroup.lean

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
namespace GlobalTheory.TopBridge
variable {D : D7} (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank)
end GlobalTheory.TopBridge


