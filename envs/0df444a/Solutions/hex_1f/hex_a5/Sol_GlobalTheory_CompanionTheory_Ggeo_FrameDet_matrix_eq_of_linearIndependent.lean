-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.FrameDet.matrix_eq_of_linearIndependent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:38:35.553213+00:00
-- url     : https://prove2.me/submissions/9652cc10-ab8f-468e-9e25-08044749b815

import Mathlib
import Definitions.hex_b0.hex_01.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MatrixEqOfLinearIndependent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.FrameDet
open scoped BigOperators
namespace GlobalTheory.CompanionTheory.Ggeo.FrameDet
theorem _root_.solution {Ω M : Type} [Field Ω] [AddCommGroup M] [Module Ω M]
    {n : ℕ} {w : Fin n → M} (hw : LinearIndependent Ω w)
    {C D : Matrix (Fin n) (Fin n) Ω}
    (h : ∀ i, ∑ j, C i j • w j = ∑ j, D i j • w j) : C = D := by
  ext i j
  have h' : ∑ k, (C i k - D i k) • w k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, h i, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hw (fun k => C i k - D i k) h' j)
end GlobalTheory.CompanionTheory.Ggeo.FrameDet
