-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.op_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:17.398127+00:00
-- url     : https://prove2.me/submissions/bb418318-8181-41c2-a877-52a955a3ea03

import Definitions.hex_d9.hex_50.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceLine
import Definitions.hex_ac.hex_0d.Def_Development_WeilBound_ThetaLifts_FrameEstimates_GrpTop
import Definitions.hex_4b.hex_9d.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_ExistsMaximalCompactInfinite
import Definitions.hex_70.hex_35.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_SliceMain
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_08.hex_d0.Thm_GlobalTheory_WeilM_IsUWeilPair_isUSplitting
import Theorems.hex_63.hex_6e.Thm_PositivityTheory_ThKG_Loc_Bump_opI_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKCT PositivityTheory.ThKF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {n d n₁ d₁ : ℕ} {X : Spc F E n} {W : Spc F E d} {X₁ : Spc F E n₁} {W₁ : Spc F E d₁} {B : Base F E}
variable {M : Model σ X W} {M₁ : Model σ X₁ W₁} {H : Plane E n n₁} {H' : Plane E d d₁} {e : Fn F n d →ₗ[ℂ] Fn F n₁ d₁}
  {u : (AE F E)ˣ → Matrix (Fin n) (Fin d) (AE F E)} {ei ev}
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (hH : ArchHeis) (hU : ArchUniq) {χX χW om r s r' s'} (hP : IsPair B M χX χW om r s r' s') {k T}
    (hT : IsArchOp om (k, 1) T) {w} (hw : At (evI F) w) (f : SInf F (Fin n × Fin d)) :
    opI (fun Φ => M.co.rho B.ψ w (om (k, 1) Φ)) f = opI (M.co.rho B.ψ w) (T f) := by
  obtain ⟨f₁, hf⟩ := (hH F E σ B n d X W M hP.base).2 w hw (T f)
  rw [opI_eq hU hf]
  refine opI_eq hU fun r hr => ?_
  have h1 := hT.2 f r hr
  show M.co.rho B.ψ w (om (k, 1) _) = _
  rw [h1]
  exact hf r ⟨hr.1, h1 ▸ (IsUWeilPair.isUSplitting hP.weil).pres _ _ hr.2⟩
end PositivityTheory.ThKG.Loc.Bump
