-- Prove2me | solution 1 for GlobalTheory.Published.ArDegreeModel.birational_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:20.135678+00:00
-- url     : https://prove2.me/submissions/2b1a45ec-1c4c-42ed-b28e-3ce59358be9e

import Mathlib
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Definitions.hex_85.hex_67.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqGenericPoint
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Theorems.hex_29.hex_58.Thm_GlobalTheory_ArInt_Model_IsConst_isArithHeight
import Theorems.hex_bb.hex_6a.Thm_GlobalTheory_TwistTop_Refines_isArithHeight
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_db.hex_a6.Thm_P2M_GlobalTheory_Weight_pull___11e08d8efad4
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.CxPts
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ArDegreeModel
variable {F : Type} [Field F] (Y : Var F) (σ : F →+* ℂ)
namespace GlobalTheory.Published.ArDegreeModel
theorem _root_.solution {k : Type} [CommRing k] {X : Scheme.{0}} [IsIntegral X] {p : X ⟶ Sp k} {D : ℕ}
    (hX : IsArithVar p D) (L : HermLB p) (a : ℝ) (h : L.IsSelfInter a) :
    (L.pull (𝟙 X) (Category.id_comp p)).IsSelfInter a := by
  obtain ⟨f, hf, e⟩ := h
  have hr : TwistTop.Refines L (L.pull (𝟙 X) (Category.id_comp p)) (fun c _ => c) 0 := by
    refine ⟨fun c y hy => Set.mem_iInter.2 fun _ => hy, fun Z r z c c' hc hc' => ?_, fun σ c y _ => ?_⟩
    · refine Eq.trans ?_ (ReciprocityTheory.ChartRestriction.G.Geo.Tor.gm_pull_g L.B (𝟙 X) r z (fun _ => c) (fun _ => c')
        (Set.mem_iInter.2 fun _ => hc) (Set.mem_iInter.2 fun _ => hc')).symm
      rw [Category.comp_id]
    · refine Eq.trans ?_ (((L.φ σ).pull_φ (𝟙 X) (Category.id_comp p) (fun _ => c) y).symm.trans (add_zero _).symm)
      exact congrArg _ (Subtype.ext (Category.comp_id _).symm)
  exact ⟨f, hr.isArithHeight hX hf, e⟩
end GlobalTheory.Published.ArDegreeModel
