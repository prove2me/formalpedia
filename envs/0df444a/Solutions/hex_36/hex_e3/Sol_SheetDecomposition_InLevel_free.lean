-- Prove2me | solution 1 for SheetDecomposition.InLevel.free
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:25:58.286349+00:00
-- url     : https://prove2.me/submissions/a5a254a1-3a22-4d4b-a212-2614b7e098d7

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_dc.hex_47.Def_Development_WeilBound_CoreStatements_VolumeEquality_LocInj
import Definitions.hex_24.hex_fc.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_RmulScalOne
import Definitions.hex_c4.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolFam
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_5d.hex_21.Thm_SheetDecomposition_InLevel_congr
import Theorems.hex_15.hex_4a.Thm_SheetDecomposition_reForm_eqv
import Theorems.hex_4a.hex_0a.Thm_SheetDecomposition_reForm_pos
import Theorems.hex_5f.hex_61.Thm_SheetDecomposition_rigid_of_congr
import Theorems.hex_1a.hex_ef.Thm_SheetDecomposition_short_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Dict
  GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace SheetDecomposition
namespace InLevel
theorem _root_.solution {H : Host E} {l : Level H} {D : Datum H} {γ : D.La ≃ₗ[𝓞 E] D.La} (h : InLevel l D γ) {g : ℕ}
    (R : RiemLat E g D.La) (hF : R.form = D.EF ∨ R.form = -D.EF) (he : R.EqvBy R γ) (v : D.La) : γ v = v := by
  refine rigid_of_congr (reForm R) (reForm_pos _) (fun C => ?_) γ.toLinearMap.toAddMonoidHom
    (reForm_eqv (h.form hF) he) l.M l.three_le h.congr v
  obtain ⟨S, hS₁, hS₂⟩ := short_finite (fun _ : Unit => R) (fun _ => continuous_const) continuous_const () C
  exact hS₁.subset hS₂.self_of_nhds
end InLevel
end SheetDecomposition
