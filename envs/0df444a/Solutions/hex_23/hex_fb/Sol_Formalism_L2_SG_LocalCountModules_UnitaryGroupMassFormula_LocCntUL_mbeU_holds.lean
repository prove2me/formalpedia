-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL.mbeU_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:53:50.474015+00:00
-- url     : https://prove2.me/submissions/8c124ed3-012e-4e75-bb07-6efa8cfb10cc

import Definitions.hex_eb.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_MulVecMemHeadColsU
import Definitions.hex_ac.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_CornerDeterminantCounts_DetEqEllUB
import Theorems.hex_90.hex_8a.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_head_map
import Theorems.hex_cb.hex_13.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUL_det_eq_ellU_b
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
theorem _root_.solution (M : Model F E) (r : ℕ) : MbeU M r := by
  intro Z₁ Z₂ Y₁ Y₂ be₁ be₂ al₁ al₂ hY hb hdet
  have hY₁ : ∀ a b : Fin r, Y₁.Z a b = Z₁.Z a.castSucc b.castSucc := fun a b => (hY a b).1
  have hY₂ : ∀ a b : Fin r, Y₂.Z a b = Z₂.Z a.castSucc b.castSucc := fun a b => (hY a b).2
  have hbe₁ : ∀ a : Fin r, be₁ a = Z₁.Z a.castSucc (Fin.last r) := fun a => (hb a).1
  have hbe₂ : ∀ a : Fin r, be₂ a = Z₂.Z a.castSucc (Fin.last r) := fun a => (hb a).2.1
  have hal₁ : ∀ a : Fin r, al₁ a = Z₁.Z (Fin.last r) a.castSucc := fun a => (hb a).2.2.1
  have hal₂ : ∀ a : Fin r, al₂ a = Z₂.Z (Fin.last r) a.castSucc := fun a => (hb a).2.2.2
  have hζ : ellU hY₁ hal₁ (bCls Z₁.Z) = ellU hY₂ hal₂ (bCls Z₂.Z) := by
    have h := hdet
    rw [headDet, headDet, head_map hY₁, head_map hY₂, det_eq_ellU_b hY₁ hal₁, det_eq_ellU_b hY₂ hal₂] at h
    have u₁ := Y₁.unit
    have u₂ := Y₂.unit
    have h' : ((Y₁.Z.map M.R.subtype).det * (Y₂.Z.map M.R.subtype).det) * ellU hY₂ hal₂ (bCls Z₂.Z) =
        ((Y₁.Z.map M.R.subtype).det * (Y₂.Z.map M.R.subtype).det) * ellU hY₁ hal₁ (bCls Z₁.Z) := by
      linear_combination h
    exact ((u₁.mul u₂).mul_left_cancel h').symm
  rw [Model.nIsoBA]
  exact Nat.card_congr (isoEquivU hY₁ hal₁ hY₂ hal₂ hbe₁ hbe₂ hζ)
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUL
