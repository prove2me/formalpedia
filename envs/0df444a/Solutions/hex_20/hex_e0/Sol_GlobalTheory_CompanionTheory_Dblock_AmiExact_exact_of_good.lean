-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Dblock.AmiExact.exact_of_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:01:02.159137+00:00
-- url     : https://prove2.me/submissions/3cea6680-c9c5-41c6-bef5-a6b75059f052

import Mathlib
import Definitions.hex_15.hex_66.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_IsCompl
import Definitions.hex_a3.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeftCommLTensorNatural
import Definitions.hex_34.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PerfectTensorProductStatement
import Definitions.hex_4a.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorPunitEqZero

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
    (hK : ∀ n, Pf p (K n))
    (hS : ∀ n z, (d n).lTensor B (H n z) + H (n + 1) (d (n + 1) z) = (1 : B) ⊗ₜ[A] z)
    (n : ℕ) (hG : Good p r (d n)) (z : K (n + 1)) (hz : d (n + 1) z = 0) (k : ℕ) :
    r k • z ∈ LinearMap.range (d n) :=
  hCov (K n) (K (n + 1)) (hK n) (hK (n + 1)) (d n) hG z
    ⟨H n z, by simpa [hz] using hS n z⟩ k
end GlobalTheory.CompanionTheory.Dblock.AmiExact
