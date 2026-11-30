-- Prove2me | solution 1 for LateralTheory.EtaleTrace.LPdCut.vanish
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:40:27.039135+00:00
-- url     : https://prove2.me/submissions/ca623dbb-cde7-4745-97f8-daafa0b168ce

import Definitions.hex_70.hex_a1.Def_Development_EtaleCohomology_EtaleTrace_LadicH0LocallyConstant
import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_d4.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafTwistPf
import Definitions.hex_34.hex_77.Def_Development_EtaleCohomology_EtaleTrace_LPdCut
import Theorems.hex_af.hex_f4.Thm_LateralTheory_EtaleTrace_LPdCut_cast_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.LPdCut
namespace LateralTheory.EtaleTrace.LPdCut
theorem _root_.solution (a9 : A9) (e8 : E8) (q : ℕ) [NeZero q] (k : Type) [Field k] [IsAlgClosed k] (hq : IsUnit (q : k))
    {X : Scheme.{0}} [IsIntegral X] (p : X ⟶ S k) [IsProper p] (d : ℕ) [SmoothOfRelativeDimension d p] (n i : ℤ)
    (hn : 2 * (d : ℤ) < n) : Subsingleton (Ht q (sch.obj X) n i) := by
  obtain ⟨tr, h⟩ := e8 q k hq p d
  have hs : Subsingleton (Ht q (sch.obj X) (2 * d - n) (d - i)) := (a9 _ _).1 _ _ (by omega)
  refine ⟨fun a a' => (h n i 0).unique (fun b => ?_) (fun b => ?_)⟩ <;>
    rw [Subsingleton.elim b 0, map_zero, map_zero, cast_zero, map_zero]
end LateralTheory.EtaleTrace.LPdCut
