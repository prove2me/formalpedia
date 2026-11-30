-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.disc_power_monomial_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:09.654059+00:00
-- url     : https://prove2.me/submissions/27785318-306e-4195-b2d7-a8f4f45a068c

import Definitions.hex_2e.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerTimesMonomial
import Definitions.hex_ec.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_DiscPowerMonomialMemSupported
import Theorems.hex_b8.hex_26.Thm_Formalism_MainNotions_SelectionLemmas_Pf_mem_det_supported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.G.Joints.StandardMonomialSpace
variable {p n' r K : ℕ} [NeZero n'] [NeZero r] [NeZero K] {X : Dat n' r}
namespace Formalism.MainNotions.SelectionLemmas.Pf
theorem _root_.solution (O : Type) [CommRing O] (j : ℤ) (b : ℤ → ℕ) (s : Set (ℤ × Fin r))
    (h : ∀ (a c : Fin r), (X.F.fr (j - 1) a.val, c) ∈ s) : X.discPowerTimesMonomial p K O j b ∈ supported O s := by
  have hXm : ∀ v ∈ s, (MvPolynomial.X v : MvPolynomial (ℤ × Fin r) O) ∈ supported O s :=
    fun v hv => Algebra.subset_adjoin ⟨v, hv, rfl⟩
  unfold Dat.discPowerTimesMonomial Dat.Dw
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mem_det_supported O _ s h) _)
    (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hXm _ (h i 0)) _)
end Formalism.MainNotions.SelectionLemmas.Pf
