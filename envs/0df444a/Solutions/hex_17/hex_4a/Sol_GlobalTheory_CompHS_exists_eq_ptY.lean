-- Prove2me | solution 1 for GlobalTheory.CompHS.exists_eq_ptY
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:35.799212+00:00
-- url     : https://prove2.me/submissions/d5eac342-8621-45c7-b331-af4d42ac35b5

import Mathlib
import Definitions.hex_ce.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_VolMeasureOfAdd
import Definitions.hex_f5.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomWeightHomWeight
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_29.hex_52.Thm_GlobalTheory_FlagMod_FlagCover_points
import Theorems.hex_9e.hex_7e.Thm_GlobalTheory_FlagMod_FlagCover_ptY_frBor
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompHS
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CxPts
open GlobalTheory.AllWt (secZ exOf wtOf lieFacZ modelWt homN)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag kap)
open scoped ENNReal
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {Y : Model Xo c (RingHom.id c.F)} {r : ℕ}
variable (X : FlagCover Y) {σ : c.F →+* ℂ} (U : Unf Xo c σ r) (x : ℝ)
variable {X U} {z : Sp (CAt σ) ⟶ X.YY} {j j' : X.F.J} {k k' : U.Comp} {w : (U.X k).dom} {w' : (U.X k').dom}
  {t t' : Ix Dw → (CAt σ)ˣ}
namespace GlobalTheory.CompHS
theorem _root_.solution (hU : IsUnf U) (hz : z ≫ flagStr X = spMap σ) (hO : ⊤ ≤ z ⁻¹ᵁ flagOpen X) :
    ∃ k w, z = X.ptY (U.un k w) := by
  have hr : Set.range z ⊆ Set.range X.inc := by
    rintro _ ⟨s, rfl⟩; exact (opensRange_inc X).ge (hO (Set.mem_univ s))
  obtain ⟨v, rfl⟩ : ∃ v, v ≫ X.inc = z := ⟨_, IsOpenImmersion.lift_fac X.inc z hr⟩
  have e : Y.j ≫ Y.s = pullback.snd _ _ := by
    rw [Model.j, Category.assoc, pullback.condition, ← Category.assoc Y.jQ, Y.jQ_over]
    exact (congrArg (_ ≫ ·) (Spec.map_id _)).trans (Category.comp_id _)
  letI : Field (CAt σ) := inferInstanceAs (Field ℂ)
  obtain ⟨P, rfl⟩ := (X.points.1 v).1 (by
    rw [← e, ← pullback.condition_assoc]; exact (Category.assoc _ _ _).symm.trans hz)
  obtain ⟨k, w, t, ht⟩ := hU.2.2.1 P
  exact ⟨k, w, (X.pt_inc P).trans (X.ptY_frBor ht).symm⟩
end GlobalTheory.CompHS
