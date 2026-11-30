-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman__fun_mem__660cab85a774
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:37:38.180108+00:00
-- url     : https://prove2.me/submissions/6ee05475-440b-4c39-a0ad-5a9d79cd1236

import Mathlib
import Definitions.hex_4b.hex_ff.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitLoc
import Definitions.hex_bd.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistSplitCech
import Theorems.hex_fb.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Kleiman__fun_mem_2d912700dd51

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
theorem _root_.solution {i : ℕ} (J : Cech.Idx (Finset.univ : Finset (Fin (N + 1))) i) (h : J.1.1 ⊆ support x)
    (z : ((G.twist (B.pow n)).twist (twistSys S x c)).sub (downI J h).1) :
    ιfun η M₀ n c hG hB (downI J h).1 z ∈ degLoc (twGraded η M₀) c J.1 :=
  ιfun_mem η M₀ n c hG hB (downI J h).1 z
end GroundTheory.Heights₂.Heights.Kleiman
