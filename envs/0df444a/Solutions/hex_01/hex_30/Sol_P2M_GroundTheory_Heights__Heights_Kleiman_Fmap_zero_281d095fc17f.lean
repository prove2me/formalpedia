-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_zero_281d095fc17f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:30:31.91515+00:00
-- url     : https://prove2.me/submissions/dda1373a-c237-481d-8d24-5c8c2b489199

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_19.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Kleiman__fun_zero_a6ee71220e94
import Theorems.hex_98.hex_66.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_pos_5851278e9d9c
import Theorems.hex_ae.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_neg_3a0ad8cd3f9a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise AddMonoidAlgebra
noncomputable section
universe u w
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω} {r : ℕ}
variable (η : Fin (r + 1) → Ω) (M₀ : FinGradedSub (S := S) (x := x) Ω) (n : ℕ) (c : ℤ)
variable {G B : SubSystem S x Ω} (hG : ∀ I, M₀.tilde 0 I = G.sub I)
  (hB : ∀ I, Submodule.span (chartRing S x I) (Set.range η) = B.sub I)
namespace GroundTheory.Heights₂.Heights.Kleiman
theorem _root_.solution (i : ℕ) : Fmap η M₀ n c hG hB i 0 = 0 := by
  funext J
  by_cases h : J.1.1 ⊆ support x
  · rw [Fmap_pos η M₀ n c hG hB i _ J h, Pi.zero_apply, Pi.zero_apply, ιfun_zero]
    rfl
  · rw [Fmap_neg η M₀ n c hG hB i _ J h, Pi.zero_apply]
end GroundTheory.Heights₂.Heights.Kleiman
