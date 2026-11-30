-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_Fmap_add_6cd54d27859e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:14:33.2414+00:00
-- url     : https://prove2.me/submissions/19a51ea5-9f3b-48aa-8520-c87522bc7fad

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_bf.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman__fun_add_38c9a93bb370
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
theorem _root_.solution (i : ℕ) (t t' : Cech.Cochain (fun K : Chart x => ↥(((G.twist (B.pow n)).twist (twistSys S x c)).sub K)) i) :
    Fmap η M₀ n c hG hB i (t + t') = Fmap η M₀ n c hG hB i t + Fmap η M₀ n c hG hB i t' := by
  funext J
  by_cases h : J.1.1 ⊆ support x
  · rw [Pi.add_apply, Fmap_pos η M₀ n c hG hB i _ J h, Fmap_pos η M₀ n c hG hB i _ J h,
      Fmap_pos η M₀ n c hG hB i _ J h, Pi.add_apply, ιfun_add]
    rfl
  · rw [Pi.add_apply, Fmap_neg η M₀ n c hG hB i _ J h, Fmap_neg η M₀ n c hG hB i _ J h,
      Fmap_neg η M₀ n c hG hB i _ J h, add_zero]
end GroundTheory.Heights₂.Heights.Kleiman
