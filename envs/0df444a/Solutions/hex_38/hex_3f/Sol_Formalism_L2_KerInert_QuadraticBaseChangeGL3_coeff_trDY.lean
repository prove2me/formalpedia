-- Prove2me | solution 1 for Formalism.L2.KerInert.QuadraticBaseChangeGL3.coeff_trDY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:33:06.647019+00:00
-- url     : https://prove2.me/submissions/0c65671f-2e90-47c6-8b24-3937b7e81b6a

import Definitions.hex_e0.hex_ad.Def_Formalism_LocalToGlobal_InertKernelTheory_DelPolOfTies
import Definitions.hex_13.hex_a5.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_QuadraticBaseChangeGL3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.QuadraticBaseChangeGL3
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Ker Formalism.L2.KerInert.K2 Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelSeries
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc] (j : ℕ)
namespace Formalism.L2.KerInert.QuadraticBaseChangeGL3
theorem _root_.solution (D : D7) {N N' : ℕ} {ι : ℂ →+* Kc} (e : GL3Theta.Idx D N N' → X.ZA j) (he : Function.Injective e)
    (Φ₀ : MvPolynomial (GL3Theta.FrV D N') ℂ →ₛₗ[ι] XspC (X.Pj (j + 1)) Kc)
    (R : MvPolynomial (GL3Theta.Idx D N N') (MvPolynomial (GL3Theta.FrV D N') ℂ)) (α : GL3Theta.Idx D N N' →₀ ℕ) :
    MvPolynomial.coeff (α.mapDomain e) (trDY X Kc j D e Φ₀ R) = Φ₀ (MvPolynomial.coeff α R) := by
  classical
  unfold trDY
  rw [MvPolynomial.coeff_sum]
  by_cases hα : α ∈ R.support
  · rw [Finset.sum_eq_single α]
    · rw [MvPolynomial.coeff_monomial, if_pos rfl]
    · intro β _ hβ
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      exact hβ (Finsupp.mapDomain_injective he h)
    · intro h
      exact absurd hα h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.1 hα, map_zero]
    · intro β hβ
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro h
      exact hα (by rwa [← Finsupp.mapDomain_injective he h])
end Formalism.L2.KerInert.QuadraticBaseChangeGL3
