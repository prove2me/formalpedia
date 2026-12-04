-- Prove2me | solution 1 for GlobalTheory.BorelDescent.borDesc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:57:12.214005+00:00
-- url     : https://prove2.me/submissions/22555060-3be7-4f2a-8c07-d4f1c06a0f2c

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_cf.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SpanInst
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_19.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LowerTriIsUnitDet
import Definitions.hex_01.hex_77.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameChangeCommBaseChange
import Definitions.hex_f4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueFrameChangeByMatrices
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_09.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameEqOfBaseChangeInjective
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_2c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsTestRingInjective
import Theorems.hex_92.hex_10.Thm_GlobalTheory_BorelDescent_exists_testRing_injective
import Theorems.hex_e4.hex_d9.Thm_GlobalTheory_BorelDescent_point_eq_of_injective
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_df.hex_ff.Thm_Formalism_L2_Pj_frMap_cancel
import Theorems.hex_ef.hex_9a.Thm_GlobalTheory_Frames_ChgBC_frChg_baseChange
import Theorems.hex_e5.hex_26.Thm_GlobalTheory_Frames_FramedBaseChange_exists_frMap
import Theorems.hex_2b.hex_47.Thm_GlobalTheory_Frames_existsUnique_frChg
import Theorems.hex_00.hex_45.Thm_GlobalTheory_Frames_frBor_calculus
import Theorems.hex_34.hex_b6.Thm_GlobalTheory_Frames_frPt_eq_of_frMap_injective
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_lawsFieldsSeparately
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_reduced_finiteType_iff_testRing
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
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory GlobalTheory.BorelDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.BorelDescent
theorem _root_.solution (Xo : Moduli Dw l) (c : Coeff l) : BorDesc Xo c := by
  classical
  intro S _ _ t y y' hb p q φ ψ yp yq hp hq
  have hS : Out.SecBaseChangeSt := GlobalTheory.lawsFieldsSeparately.2.1
  obtain ⟨g, hg0, hgd, hchg⟩ := ((GlobalTheory.Frames.frBor_calculus E H Dw l Xo c S y y' y').1 t).1 hb
  let s : Set S := (Set.range fun k : (Σ τ : E →+* ℂ, Fin (Dw.mult τ) × Fin (Dw.mult τ)) => g k.1 k.2.1 k.2.2) ∪
    ((Set.range fun i => (t i : S)) ∪ Set.range fun i => ((t i)⁻¹ : Sˣ).val)
  have hs : s.Finite := (Set.finite_range _).union ((Set.finite_range _).union (Set.finite_range _))
  obtain ⟨r, α, β, χ, hχ, hα, hβ, hl⟩ := exists_testRing_injective p q φ ψ s hs
  have hred : IsReduced r.R := ((GlobalTheory.reduced_finiteType_iff_testRing c.F).2 r).2
  choose g₀ hg₀ using fun τ i j => hl (g τ i j) (Or.inl ⟨⟨τ, i, j⟩, rfl⟩)
  choose a ha using fun i => hl (t i : S) (Or.inr (Or.inl ⟨i, rfl⟩))
  choose b hb' using fun i => hl ((t i)⁻¹ : Sˣ).val (Or.inr (Or.inr ⟨i, rfl⟩))
  have hab : ∀ i, a i * b i = 1 := fun i => hχ (by rw [map_mul, ha, hb', map_one, Units.mul_inv])
  let t₀ : Ix Dw → (r.R)ˣ := fun i => ⟨a i, b i, hab i, (mul_comm _ _).trans (hab i)⟩
  let G : ∀ τ : E →+* ℂ, Matrix (Fin (Dw.mult τ)) (Fin (Dw.mult τ)) r.R := fun τ => Matrix.of (g₀ τ)
  have hG0 : ∀ τ i j, i < j → G τ i j = 0 := fun τ i j hij =>
    hχ ((hg₀ τ i j).trans ((hg0 τ i j hij).trans (map_zero χ).symm))
  have hGd : ∀ τ i, G τ i i = (t₀ (some ⟨τ, i⟩) : r.R) := fun τ i =>
    hχ ((hg₀ τ i i).trans ((hgd τ i).trans (ha _).symm))
  have hdet : ∀ τ, IsUnit (G τ).det := fun τ => by
    have hlow : (G τ).IsLowerTriangular := fun i j hij => hG0 τ i j hij
    rw [Matrix.det_of_isLowerTriangular _ hlow, IsUnit.prod_univ_iff]
    intro i
    rw [hGd]
    exact Units.isUnit _
  obtain ⟨z, hz⟩ := GlobalTheory.Frames.FramedBaseChange.exists_frMap hS E H Dw l Xo c _ _ α yp
  obtain ⟨z', hz'⟩ := GlobalTheory.Frames.FramedBaseChange.exists_frMap hS E H Dw l Xo c _ _ β yq
  have hzy : FrMap χ z y := frMap_cancel _ _ _ α χ yp z y hz (hα ▸ hp)
  have hzy' : FrMap χ z' y' := frMap_cancel _ _ _ β χ yq z' y' hz' (hβ ▸ hq)
  obtain ⟨w, hw, -⟩ := GlobalTheory.Frames.existsUnique_frChg E H Dw l Xo c r.R z G (t₀ none) hdet
  have hGg : (fun τ => (G τ).map χ) = g := funext fun τ => Matrix.ext fun i j => hg₀ τ i j
  have hwy : FrMap χ w y' := by
    rw [GlobalTheory.Frames.ChgBC.frChg_baseChange E H Dw l Xo c _ _ χ z w y y' G _ hw hzy, hGg]
    have : χ (t₀ none : r.R) = (t none : S) := ha none
    rw [this]
    exact hchg
  have hx : z'.x = w.x := point_eq_of_injective Xo.qproj χ.toRingHom hχ _ _ (z'.x_over.trans w.x_over.symm)
    (hzy'.1.symm.trans hwy.1)
  have hwz : w = z' := GlobalTheory.Frames.frPt_eq_of_frMap_injective hS E H Dw l Xo c _ _ χ w z' y' hχ hx hwy hzy'
  subst hwz
  exact ⟨r, α, β, χ, z, w, t₀, hα, hβ, hz, hz',
    ((GlobalTheory.Frames.frBor_calculus E H Dw l Xo c r.R z w w).1 t₀).2 ⟨G, hG0, hGd, hw⟩, ha⟩
end GlobalTheory.BorelDescent
