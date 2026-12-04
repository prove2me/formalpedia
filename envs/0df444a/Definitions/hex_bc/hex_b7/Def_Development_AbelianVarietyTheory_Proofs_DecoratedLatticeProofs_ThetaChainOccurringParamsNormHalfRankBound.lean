-- Prove2me | Definitions.hex_bc.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainOccurringParamsNormHalfRankBound
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainOccurringParamsNormHalfRankBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:20:04.205161+00:00
-- url     : https://prove2.me/theorems/bcb795c0-a02c-5c00-83e0-86e000277573
-- title:
--   Theta Chain Occurring Params Norm Half Rank Bound
-- statement:
--   Definitions and structural lemmas for Theta Chain Occurring Params Norm Half Rank Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaChainOccurringParamsNormHalfRankBound.lean

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_72.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ParBoundW
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont
import Definitions.hex_3c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaChainHeckeParamsTrivialBoundRapidDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace ComplexConjugate
open GlobalTheory.ChainOnto
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.ChainOnto
end GlobalTheory.ChainOnto


