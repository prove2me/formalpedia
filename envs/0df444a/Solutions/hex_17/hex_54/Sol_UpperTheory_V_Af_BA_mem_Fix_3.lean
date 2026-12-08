-- Prove2me | solution 3 for UpperTheory.V.Af.BA.mem_Fix
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:55:09.418483+00:00
-- url     : https://prove2.me/submissions/8b631e52-504b-4427-853d-868dbae15d3b

import Definitions.hex_ca.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HomologyRank_RankHomology
import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TupleActions_InstMulActionTup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField CategoryTheory
open UpperTheory UpperTheory.V UpperTheory.V.Af UpperTheory.V.Af.BA
open UpperTheory.V.Af.CohB
open UpperTheory.V.KT
variable (L : Type) [Field L] [NumberField L] (N : ℕ)
variable {L N}
theorem solution {σ : 𝓞 L →+* 𝓞 L} {g : Gm L N} : g ∈ Fix N σ ↔ sGm N σ g = g := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold Fix; try unfold sGm; first | tauto | simp_all | grind | aesop)
