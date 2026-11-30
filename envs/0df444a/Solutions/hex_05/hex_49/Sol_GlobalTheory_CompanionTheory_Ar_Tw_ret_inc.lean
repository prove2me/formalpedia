-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Tw.ret_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:46:21.120858+00:00
-- url     : https://prove2.me/submissions/6b2ba174-9643-4df1-8401-160618c4cf48

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_32.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsHorizontalTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Tw
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Tw
theorem _root_.solution (f : MRing ι) : ret (inc f) = f := by
  have : (ret.comp inc : MRing ι →+* MRing ι) = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [ret, inc]
    · intro i; simp [ret, inc, oldIdx]
  exact congrArg (fun g => g f) this
end GlobalTheory.CompanionTheory.Ar.Tw
