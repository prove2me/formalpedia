-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ColimEx.tr_eq_trA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:57.30808+00:00
-- url     : https://prove2.me/submissions/33b32913-06a1-4f9f-9e6d-93c22f1b30b3

import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_dc.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DirectedSystemTrR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison.D
open scoped LaurentPolynomial
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ColimEx
variable {A : Type} [CommRing A] {G : ℕ → Type} [∀ n, CommRing (G n)] [∀ n, Algebra A (G n)]
  (f : ∀ n, G n →ₐ[A] G (n + 1))
namespace GlobalTheory.CompanionTheory.ColimEx
theorem _root_.solution (n k : ℕ) (x : G n) : tr f n k x = trA f n (n + k) (Nat.le_add_right n k) x := by
  induction k with
  | zero =>
    show tr f n 0 x = trA f n n (Nat.le_refl n) x
    rw [trA_self]; rfl
  | succ k ih =>
    have h := trA_succ f n (n + k) (Nat.le_add_right n k) (Nat.le_add_right n (k + 1))
    show f (n + k) (tr f n k x) = trA f n (n + k + 1) (Nat.le_add_right n (k + 1)) x
    rw [h, AlgHom.comp_apply, ih]
end GlobalTheory.CompanionTheory.ColimEx
