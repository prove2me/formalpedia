-- Prove2me | solution 1 for GlobalTheory.Reg.exists_fChart_cell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:05:04.6417+00:00
-- url     : https://prove2.me/submissions/3763423b-5edf-4b1d-98b9-5a9b8cc33462

import Mathlib
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_IsTriangularReframeExistsAndUniqueStatement
import Definitions.hex_70.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_TriangularReframeCompBaseChangeBorelStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidPropertiesStatement
import Definitions.hex_4d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCoordinatesCellChangeBirationalStatement
import Definitions.hex_e1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_PolyChartSmoothFractionLift
import Definitions.hex_e6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsLowerMulUpperOfLeadingMinors
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFlagCellChartOverFramedAffineOpen
import Theorems.hex_53.hex_cc.Thm_GlobalTheory_Reg_CellChart_closure_range_mem
import Theorems.hex_4c.hex_e1.Thm_GlobalTheory_Reg_CellChart_exists_residue_embed
import Theorems.hex_22.hex_d9.Thm_GlobalTheory_Reg_CellChart_exists_generic
import Theorems.hex_e2.hex_13.Thm_GlobalTheory_Reg_CellChart_exists_poly_embed
import Theorems.hex_54.hex_00.Thm_GlobalTheory_Reg_CellChart_isUnit_det_cellM
import Theorems.hex_b1.hex_ec.Thm_GlobalTheory_Reg_CellChart_reframe_cancel
import Theorems.hex_38.hex_60.Thm_GlobalTheory_Reg_CellChart_reframe_pt
import Theorems.hex_cd.hex_d5.Thm_GlobalTheory_Reg_CellChart_catches
import Theorems.hex_82.hex_e6.Thm_GlobalTheory_Reg_CellChart_mono_chart
import Theorems.hex_ea.hex_30.Thm_GlobalTheory_Reg_CellChart_open_chart
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_5c.hex_6b.Thm_Formalism_L2_Pj_frMap_trans
import Theorems.hex_13.hex_ad.Thm_Formalism_L2_Pj_isGenFr_genFr
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_8e.hex_14.Thm_GlobalTheory_T_exists_flagCoordinates_cellChange_birational
import Theorems.hex_40.hex_4f.Thm_GlobalTheory_T_frameBorel_groupoid_properties
import Theorems.hex_db.hex_54.Thm_GlobalTheory_T_isTriangularReframe_exists_and_unique
import Theorems.hex_14.hex_08.Thm_GlobalTheory_T_triangularReframe_comp_baseChange_borel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg
open CellChart
namespace GlobalTheory.Reg
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l), FrBC Xo c → ∀ (h : GenFrEx Xo c) (A : Type) [CommRing A] [IsDomain A] [Algebra c.F A] (j : Sp A ⟶ Xo.XF c) (yA : FrPt Xo c A), IsOpenImmersion j → j ≫ pullback.snd _ _ = spMap (algebraMap c.F A) → Algebra.Smooth c.F A → yA.x = j ≫ pullback.fst _ _ → ∀ σ : ∀ τ : E →+* ℂ, Equiv.Perm (Fin (Dw.mult τ)), ∃ C : FChart h, ∀ (L : Type) [Field L] [Algebra c.F L] (f : A →ₐ[c.F] L) (z₀ y : FrPt Xo c L) (x : FlagVar Dw → L) (b : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) L), FrMap f yA z₀ → (∀ τ, (b τ).BlockTriangular id ∧ ∀ i, b τ i i ≠ 0) → Reframe (fun τ => (lowM x τ).submatrix (σ τ).symm id * b τ) z₀ y → ∃ (ψ : C.R →ₐ[c.F] L) (z : FrPt Xo c L) (t' : Ix Dw → Lˣ), FrMap ψ C.y z ∧ FrBor t' z y := by
  intro E _ _ _ H Dw l Xo c bc h A _ _ _ j yA hjo hj hsm hA σ
  let Z : Comp Xo c := ⟨_, closure_range_mem j⟩
  obtain ⟨hr, β, hβ⟩ := exists_residue_embed j (genPt Z)
    ((Z.2.1 : IsIrreducible (Z : Set (Xo.XF c))).isGenericPoint_genericPoint isClosed_closure)
  obtain ⟨f, hf, hfi, hfr⟩ := exists_generic (K := c.F) (κ := kap Z) (pullback.snd _ _) j hj (genSp Z)
    (Spec.map_preimage (genSp Z ≫ strK)).symm hr β.hom hβ
  haveI : Infinite (kap Z) := Infinite.of_injective _ (algebraMap c.F (kap Z)).injective
  obtain ⟨hgx, y₀, hy₀, hgu⟩ := isGenFr_genFr h Z
  obtain ⟨zκ, hzκ⟩ := bc _ _ f yA
  obtain ⟨G, ⟨hGu, hG⟩, _⟩ := (GlobalTheory.T.isTriangularReframe_exists_and_unique E H Dw l Xo c _ zκ).2 y₀ (by
    rw [hy₀, hzκ.1, hA, ← Category.assoc, hf]; rfl)
  obtain ⟨e, b, hb, he⟩ := GlobalTheory.T.exists_flagCoordinates_cellChange_birational (kap Z) (E →+* ℂ) Dw.mult G σ hGu
  obtain ⟨θ, hθ, hθC, hθX, hθf⟩ := exists_poly_embed (V := FlagVar Dw) f hfi hfr e
  let q : MvPolynomial (FlagVar Dw) A ≃ₐ[c.F] θ.range := AlgEquiv.ofInjective θ hθ
  obtain ⟨u₀, hu₀⟩ := bc _ _ (cst q) yA
  obtain ⟨u, hu⟩ := (GlobalTheory.T.isTriangularReframe_exists_and_unique E H Dw l Xo c _ u₀).1 _ (isUnit_det_cellM σ fun v => q (MvPolynomial.X v))
  obtain ⟨yg, hyg⟩ := bc _ _ θ.range.val u
  let k : kap Z →ₐ[c.F] Om Z := IsScalarTower.toAlgHom c.F (kap Z) (Om Z)
  obtain ⟨zΩ, hzΩ⟩ := bc _ _ k zκ
  obtain ⟨yΩ, hyΩ⟩ := bc _ _ k y₀
  have h1 := (GlobalTheory.T.triangularReframe_comp_baseChange_borel E H Dw l Xo c _).2.1 _ k _ _ _ _ _ hG hzΩ hyΩ
  have hx : (genFr h Z).x = yΩ.x := by rw [hgx, hyΩ.1, hy₀]; rfl
  have h2 : Reframe (lowM fun v => algebraMap (MvPolynomial (FlagVar Dw) (kap Z)) (Om Z) (MvPolynomial.X v)) yΩ
      (genFr h Z) := by
    refine ⟨hx, fun τ i => ?_⟩
    have := hgu τ i
    rw [hx] at this
    rw [funext (hyΩ.2.1 τ)]
    exact this
  have h3 := (GlobalTheory.T.triangularReframe_comp_baseChange_borel E H Dw l Xo c _).1 _ _ _ _ _ h1 h2
  have hc : θ.range.val.comp (cst q) = k.comp f := AlgHom.ext hθC
  have h4 := reframe_pt σ q hu₀ hu (hc ▸ frMap_trans _ _ _ _ _ _ _ _ hzκ hzΩ) hyg
  have hX : (fun v => θ.range.val (q (MvPolynomial.X v))) =
      fun v => e (algebraMap (MvPolynomial (FlagVar Dw) (kap Z)) (Om Z) (MvPolynomial.X v)) := funext hθX
  rw [hX] at h4
  have h5 : Reframe b yg (genFr h Z) := reframe_cancel (isUnit_det_cellM σ _) h4 (by
    have := funext he
    exact this ▸ h3)
  obtain ⟨t, ht⟩ := ((GlobalTheory.T.triangularReframe_comp_baseChange_borel E H Dw l Xo c _).2.2 _ _).2
    ⟨b, fun τ => ⟨(hb τ).1, fun i => IsUnit.mk0 _ ((hb τ).2 i)⟩, h5⟩
  have hsm' : Algebra.Smooth c.F θ.range := by
    have : Algebra.Smooth A (MvPolynomial (FlagVar Dw) A) := ⟨inferInstance, inferInstance⟩
    have : Algebra.Smooth c.F (MvPolynomial (FlagVar Dw) A) := Algebra.Smooth.comp c.F A _
    exact Algebra.Smooth.of_equiv q
  refine ⟨⟨Z, θ.range, hsm', hθf, u, yg, t⁻¹, hyg, (GlobalTheory.T.frameBorel_groupoid_properties E H Dw l Xo c _).2.2.1 _ _ _ ht,
    fun L _ _ => mono_chart bc σ q hj hA hu₀ hu, open_chart bc σ q hj hA hu₀ hu⟩, ?_⟩
  intro L _ _ f' z₀ y x b' hz₀ hb' hr
  exact catches bc σ q hu₀ hu f' z₀ y x b' hz₀ (fun τ => ⟨(hb' τ).1, fun i => IsUnit.mk0 _ ((hb' τ).2 i)⟩) hr
end GlobalTheory.Reg
