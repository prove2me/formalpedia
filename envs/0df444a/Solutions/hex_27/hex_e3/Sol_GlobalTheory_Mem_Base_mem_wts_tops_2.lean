-- Prove2me | solution 2 for GlobalTheory.Mem.Base.mem_wts_tops
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:07.398302+00:00
-- url     : https://prove2.me/submissions/3f28e8f8-d4e8-41e8-a016-50ca2fb418e4

import Mathlib
import Definitions.hex_c4.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpreadLe
import Definitions.hex_44.hex_76.Def_Formalism_LocalToGlobal_Columns_AbelianHostFieldConditions
import Definitions.hex_eb.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BaseDataEmbeddingConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mem
open Formalism.BasicNotions NumberField IsDedekindDomain
noncomputable section
open Formalism.L2.Col
open GlobalTheory.Mem.Base
variable (B : Base)
theorem solution (τ : Tau B.R) : τ ∈ B.wts.tops ↔ (τ : B.R.GG) ∈ B.host.topPlaces := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold B.R.GG; try unfold B.host.topPlaces; first | tauto | simp_all | grind | aesop)
