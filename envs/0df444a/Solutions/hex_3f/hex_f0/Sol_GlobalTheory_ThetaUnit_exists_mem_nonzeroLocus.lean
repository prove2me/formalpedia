-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_mem_nonzeroLocus
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:38:51.521147+00:00
-- url     : https://prove2.me/submissions/30d9ccd9-ca33-48b8-81ac-a073cfcc2c92

import Mathlib
import Definitions.hex_8a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfAppEqZero
import Definitions.hex_49.hex_20.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionIntegralSectionIntegralNoetherianLocal
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SecIsMulOfSval
import Definitions.hex_e6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecBGenerates
import Definitions.hex_35.hex_be.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSmulMemSpanOfExpandsAt
import Definitions.hex_51.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_StalkMapInjectiveOfFlat
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Theorems.hex_73.hex_71.Thm_GlobalTheory_ThetaUnit_exists_group_pt
import Theorems.hex_67.hex_7c.Thm_GlobalTheory_ThetaUnit_isUnit_gs_iff
import Theorems.hex_db.hex_42.Thm_GlobalTheory_ThetaUnit_isUnit_sval
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_1f.hex_ad.Thm_GlobalTheory_GermDiv_cst_zero
import Theorems.hex_98.hex_eb.Thm_GlobalTheory_IndivisibleSection_sval_of_secIsMul
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_d6.hex_d2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_expandsAt_val
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_cd.hex_63.Thm_ReciprocityTheory_ChartRestriction_G_H1_SectionArithmetic_isUnit_sval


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {I : Ideal R} {D : DegData R I}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G]
  [IsCommMonObj G]
namespace GlobalTheory.ThetaUnit
theorem _root_.solution (hI : I ≤ maximalIdeal R) (U : UnifPre I D A G) {σ : H0 U.LG.L 1}
    {f : ∀ α, D.toPre.SecB 1 α} (hE : U.ExpandsAt 0 1 σ f)
    (h0 : ∃ x, D.toPre.P.A.hom x = closedPoint R ∧ x ∈ nonzeroLocus (f 0))
    (hf : ∀ α, α ≠ 0 → ∃ a ∈ I, ∃ g : D.toPre.SecB 1 α, SecIsMul D.toPre.P.A.hom a (f α) g) :
    ∃ g, G.hom g = closedPoint R ∧ g ∈ nonzeroLocus σ := by
  obtain ⟨x, hx, hn⟩ := h0
  obtain ⟨y, rfl⟩ := exists_group_pt hI U 0 x hx
  have hc : pGl U 0 ≫ D.toPre.P.A.hom = fGl I G 0 ≫ G.hom := (Over.w (U.gt 0).pG).trans (Over.w (fstG I 0 G)).symm
  have hc' : pGl U 0 ≫ D.toPre.P.A.hom = (thickObj R I 0 G).hom ≫ spMap (Ideal.Quotient.mk (I ^ (0 + 1))) :=
    Over.w (U.gt 0).pG
  refine ⟨fGl I G 0 y, (congrArg (fun q => q y) hc).symm.trans hx, ?_⟩
  obtain ⟨S, hS⟩ := expandsAt_val U 0 1 σ f hE
  obtain ⟨J, hJ⟩ := exists_good' D.toPre.P.isLB y
  obtain ⟨jL, hL⟩ := exists_chart U.LG.isLB (fGl I G 0 y)
  obtain ⟨H₁, H₂⟩ := hS _ (𝟙 _) y J hJ
  have H := H₂ jL hL
  simp only [Category.id_comp] at H H₁
  have hu := isUnit_sval (f 0) (pGl U 0) y hn hJ
  rw [Finset.sum_eq_single 0 (fun α _ hα => by
    obtain ⟨a, ha, g, hg⟩ := hf α hα
    rw [sval_of_secIsMul hg _ y hJ, hc', cst_comp, Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using ha),
      GermDiv.cst_zero, zero_mul, zero_mul]) (fun h => absurd (H₁ 0 h) hu.ne_zero)] at H
  have hm : fGl I G 0 y ∈ LB.wchart U.LG.L (fun _ : Fin 1 => 𝟙 G.left) (fun _ => jL) := Set.mem_iInter.2 fun _ => hL
  exact (SectionBaseChange.mem_nonzeroLocus σ _).2 ⟨fun _ => jL, hm, (isUnit_gs_iff (fGl I G 0) y _ hm _).1
    (isUnit_of_mul_isUnit_right (H ▸ hu.mul (Units.isUnit _)))⟩
end GlobalTheory.ThetaUnit
