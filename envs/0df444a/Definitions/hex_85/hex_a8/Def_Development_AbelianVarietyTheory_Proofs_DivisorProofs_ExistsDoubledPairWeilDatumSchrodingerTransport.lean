-- Prove2me | Definitions.hex_85.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubledPairWeilDatumSchrodingerTransport
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubledPairWeilDatumSchrodingerTransport
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-08T04:17:58.985523+00:00
-- url     : https://prove2.me/theorems/85a85532-e563-5a18-b3b7-3ad547291c83
-- title:
--   Exists Doubled Pair Weil Datum Schrodinger Transport
-- statement:
--   Definitions and structural lemmas for Exists Doubled Pair Weil Datum Schrodinger Transport, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDoubledPairWeilDatumSchrodingerTransport.lean

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_42.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTransStatement
import Definitions.hex_0d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledGramSatisfiesXiRelationStatement
import Definitions.hex_15.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsRationalOfRationalStatement
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.DblSchr
end GlobalTheory.DblSchr


