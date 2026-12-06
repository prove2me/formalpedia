-- Prove2me | solution 1 for PositivityTheory.ThKCT.IwaG.iwa_glob
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:31:54.979983+00:00
-- url     : https://prove2.me/submissions/a688972f-af3c-4f83-9cd1-650ba7c59dc1

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_db.hex_81.Def_Development_WeilBound_ThetaLifts_SmallCones_MatCancel
import Definitions.hex_30.hex_41.Def_Development_WeilBound_ThetaLifts_TowerModels_ExistsRefl
import Definitions.hex_8d.hex_ed.Def_Development_WeilBound_ThetaLifts_LatticeBasics_EulerProd
import Definitions.hex_d4.hex_06.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InertDef
import Definitions.hex_5e.hex_ad.Def_Development_WeilBound_ThetaLifts_SmallCones_IwaGlob
import Theorems.hex_dc.hex_39.Thm_GlobalTheory_ThK_Dbl_Euler_ae_mulVec
import Theorems.hex_1c.hex_42.Thm_PositivityTheory_ThKCT_Fr_mat_mul
import Theorems.hex_66.hex_b5.Thm_PositivityTheory_ThKCT_IwaG_exists_arch
import Theorems.hex_6b.hex_f5.Thm_PositivityTheory_ThKCT_IwaG_exists_fin
import Theorems.hex_ed.hex_09.Thm_PositivityTheory_ThKCT_IwaG_stab_of_int
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK Fr GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Euler
open PositivityTheory.ThKG.Tow.Levi (hf hf_apply hf_mulVec iso_of_hf exists_move piInf_incl piInf_cA iso_map_piInf exists_lift exists_inf ad_ext)
open PositivityTheory.ThK (latW KAt)
open PositivityTheory.ThKCT.IwaG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {B : Base F E} {n r s : ℕ} {X : Spc F E n} {x : Fin n → E} {v : Pl F}
theorem solution {n₁ : ℕ} {H : Plane E n n₁} (hB : B.IsGood σ) (hX : X.IsHerm σ B r s) (hx : H.x ≠ 0)
    (h0 : form σ X.J H.x H.x = 0) (hl : LocIwa σ X H.x) {K : Subgroup (UA σ X.J)} (hK : IsStab B K) (g : UA σ X.J) :
    ∃ (p k : UA σ X.J) (l : (AE F E)ˣ), k ∈ K ∧ mat p *ᵥ incV F H.x = l.1 • incV F H.x ∧ g = p * k := by
  obtain ⟨q, t, h1, h2⟩ := exists_arch hB hX hx h0 g
  have hf : ∀ᶠ v in cofinite, IntAt v (q⁻¹ * g) := by
    filter_upwards [ae_mulVec hX.lat (mat (q⁻¹ * g)), ae_mulVec hX.lat (mat (q⁻¹ * g)⁻¹)] with v a b z hz h
    exact ⟨a z hz h, b z hz h⟩
  obtain ⟨p, t', e1, e2, e3⟩ := exists_fin B hl (Set.Finite.toFinset hf) (q⁻¹ * g) fun v hv =>
    not_not.1 fun c => hv ((Set.Finite.mem_toFinset hf).2 c)
  refine ⟨q * p, p⁻¹ * (q⁻¹ * g), t' * t, (hK _).2 ⟨fun w => ?_, fun z hz => ⟨?_, ?_⟩⟩, ?_, by group⟩
  · rw [mat_mul, Matrix.map_mul, e2, one_mul]
    exact h2 w
  · exact stab_of_int hX.lat (fun v z hz h => (e3 v z hz h).1) hz
  · exact stab_of_int hX.lat (fun v z hz h => (e3 v z hz h).2) hz
  · rw [mat_mul, ← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul, h1, smul_smul, Units.val_mul]
