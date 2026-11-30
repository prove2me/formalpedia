-- Prove2me | solution 1 for GlobalTheory.PushSym.famSy_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:08.58329+00:00
-- url     : https://prove2.me/submissions/f77e6e23-d01c-44f4-bd71-8bfa1274ff29

import Mathlib
import Definitions.hex_d4.hex_10.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_AdditionLawSecondIdentity
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_af.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FamSyPush
import Theorems.hex_aa.hex_d3.Thm_GlobalTheory_PushSym_val_carries
import Theorems.hex_41.hex_a2.Thm_GlobalTheory_PushSym_val_scaleGenG
import Theorems.hex_99.hex_3e.Thm_GlobalTheory_PushSym_prod_swap
import Theorems.hex_04.hex_e5.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_relabel_jpt
import Theorems.hex_37.hex_8c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermFun_exists_chart
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open ReciprocityTheory.ChartRestriction.G.TB (dLin transF IsInvPair dAct)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ChartCmp
open GlobalTheory GlobalTheory.PushSym
namespace GlobalTheory.PushSym
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (V : Type) [CommRing V] (t t' : SAB H (Sp V)) (n : SABMap t t' (𝟙 (Sp V))) (w : LB.Iso t.PP.L (t'.PP.L.pull n.φ)) (d : ℕ) (x : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G) (x' : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t'.G) (e : ∀ m, FrTyG t (𝟙 (Sp V)) d x m) (e' : ∀ m, FrTyG t' (𝟙 (Sp V)) d x' m), CubIso n w → (∀ m, (x' m).left = (x m).left ≫ n.φ) → (∀ m, (e m).IsGen) → PushFr n w x x' e e' → ∀ sy : PS V 2 d, FamSy t (𝟙 (Sp V)) d x sy e → FamSy t' (𝟙 (Sp V)) d x' sy e' := by
  intro E _ _ _ H V _ t t' n w d x x' e e' _ _ _ hP sy hs m
  obtain ⟨u, hu, hc⟩ := hs m
  obtain ⟨-, c, -, hce, hcar⟩ := hP m
  refine ⟨u, hu, corr_of_val t'.PP.isLB fun y J hJ => ?_⟩
  choose J' hJ' using fun χ : (jOG (𝟙 (Sp V)) d m 2).left ⟶ t.G.left => exists_chart t.PP.isLB (χ y)
  have hJ'' : Good t.PP.L y J' := hJ'
  have hsub : (fun p : Fin 2 × Fin d => (![fun j => MvPolynomial.X ((1 : Fin 2), j), fun j => MvPolynomial.X ((0 : Fin 2), j)] :
      Fin 2 → Fin d → MvPolynomial (Fin 2 × Fin d) V) p.1 p.2) = Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh.rel d ![1, 0] := by
    funext ⟨i, j⟩; fin_cases i <;> rfl
  have k := (val_corr hJ'' hc (𝟙 _)).trans ((val_scaleGenG t _ _ _ _ _ y hJ'').trans
    (congrArg₂ (· * ·) rfl (val_pull hJ'' _ _ _)))
  refine Eq.trans ?_ ((val_scaleGenG t' _ _ _ _ _ y hJ).trans (congrArg₂ (· * ·) rfl (val_pull hJ _ _ _))).symm
  have v := fun r : (jOG (𝟙 (Sp V)) d m 2).left ⟶ (jOG (𝟙 (Sp V)) d m 2).left =>
    (val_corr hJ hce r).symm.trans (val_carries _ _ w _ _ _ _ hcar r y hJ hJ'')
  refine (v _).trans (Eq.trans ?_ (congrArg₂ (· * ·) rfl (v _)).symm)
  refine (congrArg₂ (· * ·) ?_ k).trans (mul_left_comm _ _ _)
  have p := (prod_swap t _ _ _ (Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh.relabel_jpt t (𝟙 (Sp V)) d x m ![1, 0] 0)
    (Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdPh.relabel_jpt t (𝟙 (Sp V)) d x m ![1, 0] 1)
    (fun ψ => gm ψ y ((t'.PP.L.pull n.φ).U (fun _ => J (ψ ≫ n.φ)) ⊓ t.PP.L.U (J' ψ)) (w.s (fun _ => J (ψ ≫ n.φ), J' ψ)))).symm
  rw [← hsub] at p
  refine Eq.trans (Finset.prod_congr rfl fun k _ => ?_) (p.trans (Finset.prod_congr rfl fun k _ => ?_))
  · rw [Category.id_comp]; rfl
  · rw [Category.id_comp]; rfl
end GlobalTheory.PushSym
