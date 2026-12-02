-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.dSpan_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-01T23:54:41.930617+00:00
-- url     : https://prove2.me/submissions/e3131fe1-3dd6-4e54-a1ec-c8767acbe6da

import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
theorem _root_.solution {st : Start A} {X φ τ M α' : SlopeTestRemainingChoices S A} (hM : M ∈ dSpan st X φ τ) (hα : kMat st α')
    (hφ : Commute α' φ) (hτ : Commute α' τ) : α' * M ∈ dSpan st X φ τ  := by
  have hmul : ∀ a b : SlopeTestRemainingChoices S A, kMat st a → kMat st b → kMat st (a * b) := by
    intro a b ha hb i j
    rw [Matrix.mul_apply]
    exact Subalgebra.sum_mem _ (fun l _ => Subalgebra.mul_mem _ (ha i l) (hb l j))
  have key : ∀ M ∈ dSpan st X φ τ, α' * M ∈ dSpan st X φ τ := by
    intro M hM
    unfold dSpan at hM ⊢
    induction hM using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨a, b, c, ha, hb, hc, rfl⟩ | ⟨c, hc, rfl | rfl⟩
      · apply Submodule.subset_span
        left
        exact ⟨α' * a, b, c, hmul _ _ hα ha, hb, hc, by simp only [mul_assoc]⟩
      · apply Submodule.subset_span
        right
        refine ⟨α' * c, hmul _ _ hα hc, Or.inl ?_⟩
        rw [← mul_assoc, hφ.eq, mul_assoc]
      · apply Submodule.subset_span
        right
        refine ⟨α' * c, hmul _ _ hα hc, Or.inr ?_⟩
        calc α' * (φ * τ * c) = (α' * φ) * τ * c := by simp only [mul_assoc]
          _ = φ * (α' * τ) * c := by rw [hφ.eq]; simp only [mul_assoc]
          _ = φ * τ * (α' * c) := by rw [hτ.eq]; simp only [mul_assoc]
    | zero => simp
    | add x y _ _ ihx ihy => rw [mul_add]; exact add_mem ihx ihy
    | smul a x _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ ih
  exact key M hM

