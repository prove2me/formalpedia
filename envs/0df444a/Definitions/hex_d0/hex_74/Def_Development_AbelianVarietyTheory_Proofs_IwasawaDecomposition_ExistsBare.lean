-- Prove2me | Definitions.hex_d0.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBare
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBare
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T13:00:11.387717+00:00
-- url     : https://prove2.me/theorems/d074601a-15b2-54f3-b6b1-a2f6a38a447d
-- title:
--   Exists Bare
-- statement:
--   Definitions and structural lemmas for Exists Bare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsBare.lean

import Mathlib
import Definitions.hex_25.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WeakCharInertPartRealAdelicDataTransport
import Definitions.hex_a6.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotBaseCondFalse
import Definitions.hex_a9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeIdempotentCoeffAcrossLayers
import Definitions.hex_7d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExplicitParameters
import Definitions.hex_76.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SzRowNumAt
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Theorems.hex_28.hex_c0.Thm_GlobalTheory_Mem_Top_GrpTrue_typeIdempotent_coeff_across_layers
import Theorems.hex_f0.hex_b8.Thm_GlobalTheory_Mem_Top_TypesTrue_plGw_plEquiv
import Theorems.hex_9e.hex_77.Thm_GlobalTheory_Mem_Top_TypesTrue_typeIdempotent_coeff_across_layers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
namespace GlobalTheory.Mem.R3.LedRec
def bare {B : Base} {C : Cols B} (W : RowsRest B C) : RowsRest B C :=
  { GaloisStage.adapt W with Ij := fun _ _ _ => 0, jw := fun _ _ _ => 0 }
def sameGrp {B : Base} {C : Cols B} {a b : Late B C} {f : Fr B.toPre} (h : GrpTrue a.N f) (h' : GrpTrue b.N f) : SameGrp a b where
  e := plEquiv a.N.naut b.N.naut
  pl := TypesTrue.plGw_plEquiv h h'
  e0 := h.typeIdempotent_coeff_across_layers h'
end GlobalTheory.Mem.R3.LedRec
end


