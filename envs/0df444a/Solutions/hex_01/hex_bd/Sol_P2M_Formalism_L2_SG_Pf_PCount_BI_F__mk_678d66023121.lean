-- Prove2me | solution 1 for P2M_Formalism_L2_SG_Pf_PCount_BI_F__mk_678d66023121
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:33.001956+00:00
-- url     : https://prove2.me/submissions/40b47b6b-3dca-4121-892d-92f686135223

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Submodule
variable {E : Type} [CommRing E] (R : Subring E)
variable {R}
variable {C₁ C₂ : Type} [AddCommGroup C₁] [Module R C₁] [AddCommGroup C₂] [Module R C₂]
  {α₁ : C₁ →ₗ[R] Qt R} {α₂ : C₂ →ₗ[R] Qt R} {β₁ : C₁} {β₂ : C₂} {u : E} (hu : IsUnit u)
  (hb₁ : α₁ β₁ + (Rs R).mkQ u = 0) (hb₂ : α₂ β₂ + (Rs R).mkQ u = 0)
namespace Formalism.L2.SG.Pf.PCount.BI
theorem _root_.solution (φ : IsoT R β₁ β₂ α₁ α₂) (x : NF α₁) :
    (Fψ hu hb₁ hb₂ φ).1 (Submodule.Quotient.mk x) = Submodule.Quotient.mk (PhiN φ.1 φ.2.2 x) := rfl
end Formalism.L2.SG.Pf.PCount.BI
