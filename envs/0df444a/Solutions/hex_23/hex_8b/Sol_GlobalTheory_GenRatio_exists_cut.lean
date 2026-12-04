-- Prove2me | solution 1 for GlobalTheory.GenRatio.exists_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:51:03.149615+00:00
-- url     : https://prove2.me/submissions/c1a0fdb8-97b7-4270-af6d-1bc00ae86226

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_ca.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_EqZeroOfForallExistsLsumETwoPi
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Definitions.hex_b0.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsPChartOfFramedPoint
import Definitions.hex_94.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ModelChartLiftCoordsGeneratorIndep
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_59.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SecValuesComplexFibreAbelianScheme
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_HasSumThetaGeneratorChartRatio
import Theorems.hex_63.hex_8d.Thm_GlobalTheory_GenRatio_cstOne
import Theorems.hex_60.hex_b4.Thm_GlobalTheory_GenRatio_mem_over
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_LBGerm_gs_secOn
import Theorems.hex_73.hex_bb.Thm_GlobalTheory_Reg_ChartInhab_exists_comp_rig
import Theorems.hex_34.hex_ac.Thm_GlobalTheory_Reg_ChartInhab_exists_inv
import Theorems.hex_cd.hex_96.Thm_GlobalTheory_Reg_ChartInhab_exists_rigIso
import Theorems.hex_50.hex_ca.Thm_GlobalTheory_Reg_ChartInhab_exists_up
import Theorems.hex_fb.hex_62.Thm_GlobalTheory_SecGlue_gs_appLE
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_ThetaUnit_gs_secOn
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_19.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_appLE
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_1d.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sabPull
import Theorems.hex_f2.hex_f2.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_down
import Theorems.hex_90.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_cubePull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.GenRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open GlobalTheory.Reg.ChartInhab GlobalTheory.Reg.LiftUnique
open scoped LaurentSeries
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable (Y : Model Xo c β) (V : Y.X.Opens) (s₀ : ∀ j, Γ(Y.t.G.left, Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j))
  (w₀ : LB.Iso Y.oF.t.PP.L (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ)) (w₁ : LB.Iso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ))
variable {Y V s₀ w₀ w₁}
namespace GlobalTheory.GenRatio
theorem _root_.solution (h₀ : RigIso Y.m0.toSABMap w₀) (h₁ : RigIso Y.m w₁)
    (hs : s₀ ∈ secOn Y.t.PP.L (Y.t.G.hom ⁻¹ᵁ V)) {T : Type} [CommRing T] {z : Sp T ⟶ Xo.XF c} {x : Sp T ⟶ Xo.X}
    (hx : z ≫ pullback.fst _ _ = x) (hV : ⊤ ≤ (z ≫ Y.j) ⁻¹ᵁ V) : ∃ S, Cut Y V s₀ w₀ w₁ z x 1 S := by
  obtain ⟨t', ⟨n⟩⟩ : ∃ t' : SAB H (Sp T), Nonempty (SABMap t' Y.oF.t z) := by
    obtain ⟨_, _, _, _, _, m, -⟩ := sabPull Out.CubePf.cubePull z Y.oF.t
    exact ⟨_, ⟨m⟩⟩
  obtain ⟨wn, rn⟩ := exists_rigIso n
  obtain ⟨m1, e1, w1, r1, T1⟩ := exists_comp_rig Y.m0.toSABMap n x hx.symm h₀ rn
  obtain ⟨m2, e2, w2, r2, T2⟩ := exists_comp_rig Y.m n _ rfl h₁ rn
  have hm : ∀ p, m2.φ p ∈ Y.t.G.hom ⁻¹ᵁ V := fun p =>
    (congrArg (fun q => q p ∈ Y.t.G.hom ⁻¹ᵁ V) e2).mpr (mem_over hV n.cart.1.w p)
  have le : ∀ j, m2.φ ⁻¹ᵁ Y.t.PP.L.U j ≤ m2.φ ⁻¹ᵁ (Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j) := fun j p hp => ⟨hm p, hp⟩
  obtain ⟨τ, hτ⟩ := sec_down ((isGen_iff w2).1 r2.1) Y.t.PP.isLB t'.PP.isLB
    (fun j => (m2.φ.appLE _ _ (le j)).hom (s₀ j)) (fun y j j' a b => by
      rw [gs_appLE m2.φ _ _ (le j) (𝟙 _) y a, gs_appLE m2.φ _ _ (le j') (𝟙 _) y b, Category.id_comp]
      exact GlobalTheory.ThetaUnit.gs_secOn hs m2.φ y (hm y) a b)
  obtain ⟨S, hS⟩ := exists_up m1 ((isGen_iff w1).1 r1.1) τ
  obtain ⟨h, hφ, hh, -, h0g⟩ := exists_inv m1
  refine ⟨S, fun Z g f p j k j₀ a₁ a₂ b₁ b₂ b₃ => ?_⟩
  have ef : (g ≫ h) ≫ n.φ = f := by
    apply Y.m0.toSABMap.cart.1.hom_ext
    · refine Eq.trans ?_ a₁.symm
      rw [Category.assoc, Category.assoc, ← hφ, e1]
    · rw [a₂, Category.assoc, n.cart.1.w, Category.assoc, reassoc_of% hh]
  subst ef
  obtain ⟨k', hk'⟩ := exists_chart t'.PP.isLB ((g ≫ h) p)
  have c₁ : m1.φ ((g ≫ h) p) ∈ Xo.univ.t.PP.L.U j₀ :=
    (congrArg (fun q => q ((g ≫ h) p) ∈ Xo.univ.t.PP.L.U j₀) e1).mpr b₃
  have c₂ : m2.φ ((g ≫ h) p) ∈ Y.t.PP.L.U j :=
    (congrArg (fun q => q ((g ≫ h) p) ∈ Y.t.PP.L.U j) e2).mpr b₁.2
  have u₁ := hS Z (g ≫ h) p j₀ k' c₁ hk'
  have u₂ := hτ Z (g ≫ h) p j k' c₂ hk'
  rw [gs_appLE m2.φ _ _ (le j) (g ≫ h) p c₂, T2 Z _ p j k k' b₁.2 b₂ hk'] at u₂
  rw [Category.assoc, h0g, Category.comp_id, T1 Z _ p j₀ k k' b₃ b₂ hk'] at u₁
  have eg : ((g ≫ h) ≫ n.φ) ≫ Y.m.φ = (g ≫ h) ≫ m2.φ := by rw [e2, Category.assoc]
  rw [eg, u₁, u₂, cstOne, Units.val_mul, Units.val_mul]
  ring
end GlobalTheory.GenRatio
