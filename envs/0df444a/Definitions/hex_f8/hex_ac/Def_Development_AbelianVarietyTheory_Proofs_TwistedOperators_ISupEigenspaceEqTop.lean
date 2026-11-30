-- Prove2me | Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T07:42:27.655073+00:00
-- url     : https://prove2.me/theorems/f8ac3c5d-d9e2-4c34-bbff-9cbbbd046d49
-- title:
--   ISup Eigenspace Eq Top
-- statement:
--   Definitions and structural lemmas for ISup Eigenspace Eq Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ISupEigenspaceEqTop.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH
namespace GlobalTheory.JointHarm
section Blocks
variable {σ : Type} {p r : ℕ}
def BlockHW (z : Fin p × Fin r → σ) (α : ℕ → ℕ) (P : MvPolynomial σ ℂ) : Prop :=
  (∀ a b : Fin p, a < b → rowOp ℂ z a b P = 0) ∧ (∀ k l : Fin r, k < l → colOp ℂ z k l P = 0) ∧
    (∀ a : Fin p, rowOp ℂ z a a P = (α a : ℂ) • P) ∧ ∀ k : Fin r, colOp ℂ z k k P = (α k : ℂ) • P
def minorPoly (z : Fin p × Fin r → σ) (α : ℕ → ℕ) : MvPolynomial σ ℂ :=
  ∏ i : Fin (min p r), (Matrix.of fun a b : Fin (i.val + 1) =>
    (X (z (Fin.castLE (Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt (min_le_left p r))) a,
      Fin.castLE (Nat.succ_le_of_lt (lt_of_lt_of_le i.isLt (min_le_right p r))) b)) :
        MvPolynomial σ ℂ)).det ^ (α i - α (i + 1))
end Blocks
def FnShape (p q r s : ℕ) (μ : Ix p q → ℚ) (μ' : Ix r s → ℚ) : Prop :=
  ∃ α β γ δ : ℕ → ℕ, Antitone α ∧ Antitone β ∧ Antitone γ ∧ Antitone δ ∧
    (∀ i, min p r ≤ i → α i = 0) ∧ (∀ i, min p s ≤ i → β i = 0) ∧
    (∀ i, min q s ≤ i → γ i = 0) ∧ (∀ i, min q r ≤ i → δ i = 0) ∧
    (∀ i : Fin p, α i = 0 ∨ β i.rev = 0) ∧ (∀ i : Fin q, γ i = 0 ∨ δ i.rev = 0) ∧
    (∀ i : Fin r, α i = 0 ∨ δ i.rev = 0) ∧ (∀ i : Fin s, γ i = 0 ∨ β i.rev = 0) ∧
    (∀ i : Fin p, shiftNu (cPair r s) μ (.inl i) = (α i : ℚ) - β i.rev) ∧
    (∀ i : Fin q, shiftNu (cPair r s) μ (.inr i) = (γ i : ℚ) - δ i.rev) ∧
    (∀ i : Fin r, shiftNu (cPair p q) μ' (.inl i) = (α i : ℚ) - δ i.rev) ∧
    (∀ i : Fin s, shiftNu (cPair p q) μ' (.inr i) = (γ i : ℚ) - β i.rev)
end GlobalTheory.JointHarm


