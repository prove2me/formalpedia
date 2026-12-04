-- Prove2me | solution 1 for PositivityTheory.HtPt.Cd.chart_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:14:43.86253+00:00
-- url     : https://prove2.me/submissions/40517b10-3ad0-449a-8732-c9f62235d912

import Definitions.hex_fd.hex_56.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartOfBasis
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_53.hex_35.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CdChart
import Theorems.hex_5d.hex_eb.Thm_PositivityTheory_HtPt_Cd_tanBasis_of_basis
import Theorems.hex_54.hex_74.Thm_PositivityTheory_HtPt_Cd_exists_basis_away
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_23.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Conj_GermInh_chart_of_basis
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_30.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_Chart_chart_of_basis
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Cd
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace PositivityTheory.HtPt.Cd
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X0 : Scheme.{0}) (t : SAB H X0) (z : X0), ∃ (A : Type) (_ : CommRing A) (j : Sp A ⟶ X0) (d : ℕ) (G : Germ.FGLaw A d) (a : Germ.OAct (𝓞 E) G) (tg : Fin d → (Sp (DualNumber A) ⟶ t.G.left)) (x : ∀ m, jOG j d m 1 ⟶ t.G) (c : t.PP.L.ι), IsOpenImmersion j ∧ z ∈ Set.range j ∧ IsChartG t j d G.F a.act tg (fun l i => if l = i then 1 else 0) x ∧ (∀ l, IsTanAtG t j (tg l)) ∧ (∀ w, IsTanAtG t j w → ∃! b : Fin d → A, IsCombAtG t j tg b w) ∧ Set.range (j ≫ eSec t.G) ⊆ (t.PP.L.U c : Set t.G.left) := by
  intro E _ _ _ H X0 t z
  obtain ⟨c, hc⟩ := exists_chart t.PP.isLB (eSec t.G z)
  obtain ⟨V, hV, hzV, hVU⟩ := exists_isAffineOpen_mem_and_subset (X := X0) (x := z)
    (U := eSec t.G ⁻¹ᵁ t.PP.L.U c) hc
  let R : Type := Γ(X0, V)
  let x : Sp R ⟶ X0 := hV.fromSpec
  let p : PrimeSpectrum R := hV.primeIdealOf ⟨z, hzV⟩
  obtain ⟨r, hr, n, ⟨b⟩⟩ := exists_basis_away t x p.asIdeal
  obtain ⟨G, A, tg, y, h1, h2, h3⟩ := GermInh.chart_of_basis t _ _ (tanBasis_of_basis t _ b)
  have hx : IsOpenImmersion x := hV.isOpenImmersion_fromSpec
  have hj : IsOpenImmersion (spMap (algebraMap R (Localization.Away r))) :=
    IsOpenImmersion.of_isLocalization r
  refine ⟨Localization.Away r, inferInstance, spMap (algebraMap R (Localization.Away r)) ≫ x, _, G, A, tg, y, c,
    inferInstance, ?_, h1, h2, h3, ?_⟩
  · have : p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away r))) := by
      rw [PrimeSpectrum.localization_away_comap_range (Localization.Away r) r]
      exact hr
    obtain ⟨q, hq⟩ := this
    refine ⟨q, ?_⟩
    show x (PrimeSpectrum.comap (algebraMap R (Localization.Away r)) q) = z
    rw [hq]
    exact hV.fromSpec_primeIdealOf ⟨z, hzV⟩
  · rintro _ ⟨q, rfl⟩
    have : x (spMap (algebraMap R (Localization.Away r)) q) ∈ (V : Set X0) := by
      rw [← hV.range_fromSpec]
      exact ⟨_, rfl⟩
    exact hVU this
end PositivityTheory.HtPt.Cd
