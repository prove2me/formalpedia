-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WpCoface.coface_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:32:02.304022+00:00
-- url     : https://prove2.me/submissions/131fc2ee-8744-49e1-ad19-01eb03985787

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_41.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CofaceRel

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WpCoface
namespace GlobalTheory.CompanionTheory.WpCoface
theorem _root_.solution (A : Type) [CommRing A] (B : Type) [CommRing B] [Algebra A B] (K : ℕ → Type)
    [∀ n, CommRing (K n)] [∀ n, Algebra A (K n)] (ι : ∀ n, Fin n → (B →ₐ[A] K n))
    (δ : ∀ n, Fin (n + 1) → (K n →ₐ[A] K (n + 1))) (hwp : ∀ n, IsWP (ι n))
    (hδ : ∀ n k i, (δ n k).comp (ι n i) = ι (n + 1) (k.succAbove i))
    (n : ℕ) (k : Fin (n + 2)) (i : Fin (n + 1)) :
    (δ (n + 1) (k.succAbove i)).comp (δ n (i.predAbove k)) = (δ (n + 1) k).comp (δ n i) := by
  have key : ∀ j : Fin n,
      (k.succAbove i).succAbove ((i.predAbove k).succAbove j) = k.succAbove (i.succAbove j) :=
    fun j => Fin.succAbove_succAbove_succAbove_predAbove k i j
  apply AlgHom.coe_ringHom_injective
  refine (hwp n).uniq (K (n + 1 + 1)) _ _ ?_ ?_
  · rw [AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
  · intro j
    have h1 : ((δ (n + 1) (k.succAbove i)).comp (δ n (i.predAbove k))).comp (ι n j)
        = ((δ (n + 1) k).comp (δ n i)).comp (ι n j) := by
      rw [AlgHom.comp_assoc, hδ, hδ, AlgHom.comp_assoc, hδ, hδ, key]
    ext x
    exact AlgHom.congr_fun h1 x
end GlobalTheory.CompanionTheory.WpCoface
