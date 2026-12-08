-- Prove2me | solution 3 for GlobalTheory.Eis.Conv.mem_upper
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:56:30.228118+00:00
-- url     : https://prove2.me/submissions/38374a23-f794-45ea-80cb-68742337d0ba

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_28.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneMemEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open Matrix Formalism.UG GlobalTheory.Doubling
open scoped NNReal
variable {A : Type} [CommRing A] {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι]
  (e : n ⊕ n ≃ ι)
variable [Invertible (2 : A)]
theorem solution {x : GL ι A} : x ∈ upper e ↔ (cayley e)⁻¹ * x * cayley e ∈ stabGL (diagSub A e) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold upper; try unfold cayley; try unfold stabGL; first | tauto | simp_all | grind | aesop)
