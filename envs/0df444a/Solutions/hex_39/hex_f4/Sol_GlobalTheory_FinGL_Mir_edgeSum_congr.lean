-- Prove2me | solution 1 for GlobalTheory.FinGL.Mir.edgeSum_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:50:31.768354+00:00
-- url     : https://prove2.me/submissions/fad8bd60-ffca-4c4c-951e-6fba6a5bf6ac

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_46.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankMirabolicWhittakerEigenspace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.Mir
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] [Fintype F] {n : ℕ}
omit [Fintype F]
namespace GlobalTheory.FinGL.Mir
theorem _root_.solution (Ed Ed' : Fin n → Fin n → Prop) [DecidableRel Ed] [DecidableRel Ed'] (σ : Equiv.Perm (Fin n))
    {x y : GL (Fin n) F}
    (h : ∀ i j, (Ed i j ∧ Ed' (σ i) (σ j) ∧
        (x : Matrix (Fin n) (Fin n) F) i j = (y : Matrix (Fin n) (Fin n) F) (σ i) (σ j)) ∨ (¬ Ed i j ∧ ¬ Ed' (σ i) (σ j)) ∨
      ((x : Matrix (Fin n) (Fin n) F) i j = 0 ∧ (y : Matrix (Fin n) (Fin n) F) (σ i) (σ j) = 0)) :
    edgeSum Ed x = edgeSum Ed' y := by
  unfold edgeSum
  refine Fintype.sum_equiv σ _ _ fun i => Fintype.sum_equiv σ _ _ fun j => ?_
  rcases h i j with h | h | h
  · rw [if_pos h.1, if_pos h.2.1, h.2.2]
  · rw [if_neg h.1, if_neg h.2]
  · rw [h.1, h.2, ite_self, ite_self]
end GlobalTheory.FinGL.Mir
