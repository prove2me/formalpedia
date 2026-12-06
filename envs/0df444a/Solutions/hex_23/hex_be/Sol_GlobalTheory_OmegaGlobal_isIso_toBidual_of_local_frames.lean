-- Prove2me | solution 1 for GlobalTheory.OmegaGlobal.isIso_toBidual_of_local_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:54:17.175516+00:00
-- url     : https://prove2.me/submissions/bc8c6663-f974-4f2d-b68b-c659bb92c4ac

import Mathlib
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoToBidualOfLocalFrames
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_93.hex_68.Thm_GlobalTheory_QCoh_coe_appLinear
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6c.hex_db.Thm_GlobalTheory_Twist_isIso_of_cover
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_00.hex_09.Thm_GlobalTheory_VB_IsFrame_toBidual_app
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite
  CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.LieVB
open GlobalTheory.VB
open GlobalTheory.Twist (resM resM_self app_resM)
open GlobalTheory.QCoh (appLinear freeModule)
open GlobalTheory GlobalTheory.OmegaGlobal
variable {X : Scheme.{0}} {F : X.Modules}
namespace GlobalTheory.OmegaGlobal
theorem _root_.solution (h : ∀ x : X, ∃ (U : X.Opens) (n : ℕ) (e : Fin n → Γ(F, U)),
    x ∈ U ∧ IsFrame e) : IsIso (cartierDualToBidual F) := by
  choose U n e hx he using h
  refine Twist.isIso_of_cover _ (U := U) (top_le_iff.1 fun x _ => Opens.mem_iSup.2 ⟨x, hx x⟩)
    fun x W hW => ?_
  have : appLinear (cartierDualToBidual F) W = ((he x).equiv (he x).dual.dual hW).toLinearMap :=
    ((he x).basis hW).ext fun i => by
      rw [IsFrame.basis_apply, LinearEquiv.coe_coe, IsFrame.equiv_resM_frame,
        ← (he x).toBidual_app]
      exact app_resM (cartierDualToBidual F) hW (e x i)
  rw [← QCoh.coe_appLinear, this]
  exact ((he x).equiv (he x).dual.dual hW).bijective
end GlobalTheory.OmegaGlobal
