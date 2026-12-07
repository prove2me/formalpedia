-- Prove2me | solution 2 for GlobalTheory.TorsionForm.Pullback.nablaE_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:25:17.093986+00:00
-- url     : https://prove2.me/submissions/76013ac7-a6c1-4483-932c-54538bdee1d4

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
theorem solution (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    (s : Pt E g → Ext (n + n + g)) (Q : Pt E g) :
    nablaE τ h β s Q = ∑ i, nabPiece τ h s Q i (β i) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
