-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.PrimeRead.aeval_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T14:45:36.862351+00:00
-- url     : https://prove2.me/submissions/dfa6aa7e-4a3e-4a77-883f-e62c1e449f34

import Mathlib
import Definitions.hex_ca.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FiniteMinimalPrimes
import Definitions.hex_fb.hex_75.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChPrime
import Definitions.hex_97.hex_94.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAlgHomAdjoinInv
import Definitions.hex_b4.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BoundaryOnPrimes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.AnForm.R GlobalTheory.CompanionTheory.Ar.Cmp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.SncRes GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.PrimeRead
namespace GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.PrimeRead
theorem _root_.solution {σ E : Type} [CommRing E] [Algebra ℚ E] (π : MvPolynomial σ ℂ →+* E)
    (G : MvPolynomial σ ℚ) :
    aeval (fun q => π (X q)) G = π (map (algebraMap ℚ ℂ) G) := by
  have h : (aeval (fun q => π (X q)) : MvPolynomial σ ℚ →ₐ[ℚ] E).toRingHom =
      π.comp (map (algebraMap ℚ ℂ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact DFunLike.congr_fun (RingHom.ext_rat
        ((aeval (fun q => π (X q)) : MvPolynomial σ ℚ →ₐ[ℚ] E).toRingHom.comp C)
        ((π.comp (map (algebraMap ℚ ℂ))).comp C)) r
    · intro i
      simp
  exact DFunLike.congr_fun h G
end GlobalTheory.CompanionTheory.Ar.Cmp.SncRes.PrimeRead
