-- Prove2me | solution 1 for GlobalTheory.GenRatio.cut_complex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:56:47.656563+00:00
-- url     : https://prove2.me/submissions/0d900b8c-3d76-4afa-afd7-f35a7fdafe69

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
import Theorems.hex_27.hex_a2.Thm_P2M_GlobalTheory_GenRatio_exists_lift__27eb2546f9d6
import Theorems.hex_60.hex_b4.Thm_GlobalTheory_GenRatio_mem_over
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_72.hex_1f.Thm_GlobalTheory_PushInv_mem_chart
import Theorems.hex_cc.hex_76.Thm_GlobalTheory_SecGlue_Rel_gs_eq
import Theorems.hex_b4.hex_2b.Thm_GlobalTheory_SecGlue_mem_chart
import Theorems.hex_5f.hex_62.Thm_GlobalTheory_sec_values_complex_fibre
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
theorem _root_.solution (hT : Out.SecTwistSt) {z : Sp ℂ ⟶ Xo.XF c} {x : Sp ℂ ⟶ Xo.X} (hx : z ≫ pullback.fst _ _ = x)
    (hV : ⊤ ≤ (z ≫ Y.j) ⁻¹ᵁ V) {s : LB.Sec (PPx x)} (hg : SecGen x s) {a : ℂ} (hc : Cut Y V s₀ w₀ w₁ z x a s) (b : ℂ)
    (hb : ∀ (pt : Sp ℂ ⟶ Gx x) (f : Sp ℂ ⟶ Y.oF.t.G.left) j k j₀, pt ≫ Formalism.L2.PjFree.gxSnd x = 𝟙 _ →
      f ≫ Y.m0.toSABMap.φ = pt ≫ Formalism.L2.PjFree.gxFst x → f ≫ Y.oF.t.G.hom = z →
      ⊤ ≤ f ⁻¹ᵁ (LB.div (Y.t.PP.L.pull Y.m.φ) Y.oF.t.PP.L).U (fun _ => j, k) →
      ⊤ ≤ f ⁻¹ᵁ (LB.div (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ) Y.oF.t.PP.L).U (fun _ => j₀, k) →
      valAt' f _ (w₀.s (fun _ => j₀, k)).val * valAt' (f ≫ Y.m.φ) _ (s₀ j) =
        valAt' f _ (w₁.s (fun _ => j, k)).val * (b * valAt' pt ((PPx x).U (fun _ => j₀)) (s.f (fun _ => j₀)))) :
    a = b := by
  obtain ⟨i, pt, hpt, hne⟩ := (GlobalTheory.sec_values_complex_fibre hT E H Dw l Xo x s).2.1.1 hg
  obtain ⟨j₀, rfl⟩ : ∃ j₀ : Xo.univ.t.PP.L.ι, i = fun _ => j₀ :=
    ⟨i 0, funext fun k => congrArg i (Subsingleton.elim k 0)⟩
  have hpt' : pt ≫ (fst (Over.mk x) Xo.univ.t.G).left = 𝟙 _ := hpt
  have hU : ⊤ ≤ pt ⁻¹ᵁ (PPx x).U (fun _ => j₀) := by
    by_contra h
    exact hne (dif_neg h)
  obtain ⟨f, e₁, e₂⟩ := exists_lift' (Y := Y) z hx pt
  have e₃ : f ≫ Y.oF.t.G.hom = z := by rw [e₂, reassoc_of% hpt']
  let p : Sp ℂ := IsLocalRing.closedPoint ℂ
  have all : ∀ {X : Scheme.{0}} (u : Sp ℂ ⟶ X) (U : X.Opens), u p ∈ U → ⊤ ≤ u ⁻¹ᵁ U := fun u U h q _ =>
    (Subsingleton.elim (α := PrimeSpectrum ℂ) p q) ▸ h
  obtain ⟨j, hj⟩ := exists_chart Y.t.PP.isLB (Y.m.φ (f p))
  obtain ⟨k, hk⟩ := exists_chart Y.oF.t.PP.isLB (f p)
  have hm : Y.m.φ (f p) ∈ Y.t.G.hom ⁻¹ᵁ V ⊓ Y.t.PP.L.U j :=
    ⟨mem_over hV (e₂.trans (Category.assoc _ _ _).symm) p, hj⟩
  have h0 := (mem_chart e₁ p j₀).1 (hU (x := p) trivial)
  have c₁ : f p ∈ (LB.div (Y.t.PP.L.pull Y.m.φ) Y.oF.t.PP.L).U (fun _ => j, k) := ⟨mem_pull.2 hj, hk⟩
  have c₀ : f p ∈ (LB.div (Xo.univ.t.PP.L.pull Y.m0.toSABMap.φ) Y.oF.t.PP.L).U (fun _ => j₀, k) :=
    ⟨mem_pull.2 h0, hk⟩
  have e := hc _ pt f p j k j₀ e₁ e₂ hm hk h0
  have e' := congrArg (TorusExt.stalkConst p) (hb pt f j k j₀ hpt e₁ e₃ (all f _ c₁) (all f _ c₀))
  have v₀ : TorusExt.stalkConst p (valAt' f _ (w₀.s (fun _ => j₀, k)).val) = (gw w₀ f p j₀ k).val :=
    (TorusExt.gs_eq_stalkConst f p (all f _ c₀) _).symm.trans (gs_unit f p _ c₀ _)
  have v₁ : TorusExt.stalkConst p (valAt' f _ (w₁.s (fun _ => j, k)).val) = (gw w₁ f p j k).val :=
    (TorusExt.gs_eq_stalkConst f p (all f _ c₁) _).symm.trans (gs_unit f p _ c₁ _)
  have v₂ : TorusExt.stalkConst p (valAt' (f ≫ Y.m.φ) _ (s₀ j)) = gs (f ≫ Y.m.φ) p _ (s₀ j) :=
    (TorusExt.gs_eq_stalkConst (f ≫ Y.m.φ) p (all (f ≫ Y.m.φ) _ hm) _).symm
  have v₃ : TorusExt.stalkConst p (valAt' pt ((PPx x).U (fun _ => j₀)) (s.f (fun _ => j₀))) =
      gs pt p _ (s.f (fun _ => j₀)) := (TorusExt.gs_eq_stalkConst pt p hU _).symm
  have v₄ : Geo.Tor.cst (𝟙 (Sp ℂ)) p a = TorusExt.stalkConst p a := gs_eq _ p ⊤ trivial _
  rw [map_mul, map_mul, v₀, v₁, v₂, e, Units.mul_right_inj, hpt', v₄, ← v₃, ← map_mul] at e'
  exact mul_right_cancel₀ hne ((TorusExt.stalkConst p).injective e')
end GlobalTheory.GenRatio
