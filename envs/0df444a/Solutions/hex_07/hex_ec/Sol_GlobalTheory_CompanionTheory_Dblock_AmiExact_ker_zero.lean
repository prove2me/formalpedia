-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Dblock.AmiExact.ker_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:07:37.151338+00:00
-- url     : https://prove2.me/submissions/8222039d-1773-4809-a972-e472be5c3736

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_a3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftCommLTensorNatural
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProductStatement
import Definitions.hex_4a.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorPunitEqZero
import Theorems.hex_dd.hex_21.Thm_GlobalTheory_CompanionTheory_Dblock_AmiExact_almost_injective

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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Dblock GlobalTheory.CompanionTheory.Dblock.AmiExact
namespace GlobalTheory.CompanionTheory.Dblock.AmiExact
theorem _root_.solution {p : ℕ} {A : Type} [CommRing A] {B : Type} [CommRing B] [Algebra A B]
    {r : ℕ → A} (hCov : Cov p r B) (K : ℕ → Type) [∀ n, CommRing (K n)] [∀ n, Algebra A (K n)]
    (d : ∀ n, K n →ₗ[A] K (n + 1)) (H : ∀ n, K (n + 1) →ₗ[A] B ⊗[A] K n)
    (hK : ∀ n, Pf p (K n)) (h0 : ∀ z, H 0 (d 0 z) = (1 : B) ⊗ₜ[A] z)
    (z : K 0) (hz : d 0 z = 0) (k : ℕ) : r k • z = 0 :=
  almost_injective hCov (K 0) (hK 0) z (by rw [← h0, hz, map_zero]) k
end GlobalTheory.CompanionTheory.Dblock.AmiExact
