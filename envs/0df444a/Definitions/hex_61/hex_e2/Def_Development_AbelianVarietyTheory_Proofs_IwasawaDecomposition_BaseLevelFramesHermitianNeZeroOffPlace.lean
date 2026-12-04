-- Prove2me | Definitions.hex_61.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelFramesHermitianNeZeroOffPlace
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseLevelFramesHermitianNeZeroOffPlace
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:46:04.63552+00:00
-- url     : https://prove2.me/theorems/61e25186-0661-54ab-bae6-cf8127d6525f
-- title:
--   Base Level Frames Hermitian Ne Zero Off Place
-- statement:
--   Definitions and structural lemmas for Base Level Frames Hermitian Ne Zero Off Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BaseLevelFramesHermitianNeZeroOffPlace.lean

import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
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
open scoped ComplexOrder
namespace GlobalTheory.Mem.FramePos
open Formalism.L2.DIV
end GlobalTheory.Mem.FramePos


