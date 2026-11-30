-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BoundaryPull.coe_aeval_subalgebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:11:27.245704+00:00
-- url     : https://prove2.me/submissions/3ffbe96d-6704-48f9-a34e-d3c10a2191d1

import Mathlib
import Definitions.hex_f8.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationKaehlerPrimeIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BoundaryPull
open MvPolynomial
namespace GlobalTheory.CompanionTheory.Ar.BoundaryPull
theorem _root_.solution {K : Type} [Field K] [CharZero K] {τ : Type}
    (S : Subalgebra ℚ K) (r : τ → K) (h : ∀ p, r p ∈ S) (g : MvPolynomial τ ℤ) :
    ((aeval (fun p => (⟨r p, h p⟩ : S)) g : S) : K) = aeval r g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
end GlobalTheory.CompanionTheory.Ar.BoundaryPull
