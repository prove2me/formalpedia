-- Prove2me | solution 1 for GlobalTheory.PowGerm.UnivJets.isUnivJ_of_isChartG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T05:59:23.046073+00:00
-- url     : https://prove2.me/submissions/b956e3a1-3f69-423e-b7e9-ef215bcd626c

import Mathlib
import Definitions.hex_fc.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_Jets_JetsOnCopiesCompatibleFrames
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_28.hex_20.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_SaturationChartsHolds
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SurjectiveOfKerLeMapSupSq
import Definitions.hex_eb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UniversalStatement
import Theorems.hex_27.hex_c5.Thm_GlobalTheory_PowGerm_UnivJets_idAt_homAt
import Theorems.hex_62.hex_33.Thm_GlobalTheory_PowGerm_UnivJets_isUnivJ_of_dirs
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_8d.hex_84.Thm_Formalism_L2_Pj_SaturatedCharts_chartTan_of
import Theorems.hex_a4.hex_fe.Thm_Formalism_L2_Pj_SaturatedCharts_combAt_of_prodPts
import Theorems.hex_2d.hex_03.Thm_Formalism_L2_Pj_SaturatedCharts_fst_comp_jetTan
import Theorems.hex_5a.hex_59.Thm_Formalism_L2_Pj_SaturatedCharts_prodPts_of_combAt
import Theorems.hex_bf.hex_ec.Thm_Formalism_L2_Pj_SaturatedCharts_tanAt_of
import Theorems.hex_d2.hex_e9.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Chart_comp_one__39cc6a6ed057
import Theorems.hex_b0.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Chart_dualLift_comp_jetSub
import Theorems.hex_15.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isUnivChart_sub
import Theorems.hex_c1.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_prodPts_tan
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_cd.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tan_ext
import Theorems.hex_82.hex_ca.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_congr
import Theorems.hex_66.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tcoord_spec
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowGerm GlobalTheory.PowGerm.UnivJets
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {V : Type} [CommRing V] [IsLocalRing V]
open ReciprocityTheory.ChartRestriction.G.Chart (tcoord tan_ext prodPts prodPts_tan)
open Formalism.L2.Pj.SaturatedCharts
namespace GlobalTheory.PowGerm.UnivJets
theorem _root_.solution (t : SAB H (Sp V)) (d : ℕ) (FT : Fin d → MvPowerSeries (Fin 2 × Fin d) V)
    (act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) V) (tg : Fin d → (Sp (DualNumber V) ⟶ t.G.left))
    (xT : ∀ m, jOG (𝟙 (Sp V)) d m 1 ⟶ t.G)
    (hb1 : ∀ j, IsTanAtG t (𝟙 (Sp V)) (tg j))
    (hb2 : ∀ w, IsTanAtG t (𝟙 (Sp V)) w → ∃! a : Fin d → V, IsCombAtG t (𝟙 (Sp V)) tg a w)
    (hc : IsChartG t (𝟙 (Sp V)) d FT act tg (fun j : Fin d => Pi.single j (1 : V)) xT) :
    IsUnivJ t.G (Fin 1 × Fin d) xT := by
  have hsm : Smooth t.G.hom := t.semi.smooth
  obtain ⟨n, x, hx⟩ := Chart.univChartLoc (R := V) t.G
  let D' : Fin d → (Chart.sp (R₀ := V) (DualNumber V) ⟶ t.G) := fun j => idAt _ ≫ Formalism.L2.Pj.homAt (𝟙 (Sp V))
    (jetTan ((0 : Fin 1), j) : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] DualNumber V) ≫ xT 1
  let D : Fin d → (Sp (DualNumber V) ⟶ t.G.left) := fun j => (Formalism.L2.Pj.homAt (𝟙 (Sp V))
    (jetTan ((0 : Fin 1), j) : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] DualNumber V) ≫ xT 1).left
  have hDo : ∀ j, D j ≫ t.G.hom = spMap (algebraMap V (DualNumber V)) := fun j =>
    (Over.w (Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetTan ((0 : Fin 1), j) :
      Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] DualNumber V) ≫ xT 1)).trans (Category.comp_id _)
  have hDD : ∀ j, toT t (D j) (hDo j) = D' j := fun j => Over.OverMorphism.ext (Category.id_comp _).symm
  have hD't : ∀ j, Chart.IsTan (D' j) := fun j => by
    have e1 := idAt_homAt (jetTan ((0 : Fin 1), j) : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] DualNumber V) (xT 1)
    have e2 := idAt_homAt (jetAug : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] V) (xT 1)
    have e3 : Formalism.L2.Pj.homAt (𝟙 (Sp V)) (jetAug : Jet V (Fin 1 × Fin d) (0 + 1) →ₐ[V] V) ≫ xT 1 = 1 := hc.zero 1
    rw [e3, Chart.comp_one', ← fst_comp_jetTan ((0 : Fin 1), j), ← Chart.spMap_comp, Category.assoc, ← e1] at e2
    exact e2.symm
  have hDt : ∀ j, Chart.IsTan (toT t (D j) (hDo j)) := fun j => (hDD j).symm ▸ hD't j
  let Mv : Fin d → (Fin n → V) := fun j => tcoord hx _ (hDt j)
  let L : (Fin d → V) →ₗ[V] (Fin n → V) :=
    { toFun := fun a => ∑ j, a j • Mv j
      map_add' := fun a b => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r a => by simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have hL : ∀ a, L a = ∑ j, a j • Mv j := fun _ => rfl
  have hLs : ∀ k, L (Pi.single k 1) = Mv k := fun k => by
    rw [hL]
    simp [Pi.single_apply]
  have htgo : ∀ k, tg k ≫ t.G.hom = spMap (algebraMap V (DualNumber V)) := fun k =>
    ((hb1 k).1).trans (Category.comp_id _)
  have htgt : ∀ k, Chart.IsTan (toT t (tg k) (htgo k)) := fun k => chartTan_of t (tg k) (hb1 k)
  have htgc : ∀ k, tcoord hx _ (htgt k) = Mv k := by
    intro k
    have e := prodPts_of_combAt t D hDo _ _ (htgo k) (hc.tan k)
    obtain ⟨h, hh⟩ := prodPts_tan hx (Pi.single k (1 : V)) _ hDt
    exact ((Chart.tcoord_congr hx e _ h).trans hh).trans (hLs k)
  let tg' : Fin d → (Chart.sp (R₀ := V) (DualNumber V) ⟶ t.G) := fun k => toT t (tg k) (htgo k)
  have hpt : ∀ a, ∃ h : Chart.IsTan (prodPts a tg'), tcoord hx _ h = L a := fun a => by
    obtain ⟨ha, ea⟩ := prodPts_tan hx a tg' htgt
    refine ⟨ha, ea.trans ?_⟩
    rw [hL]
    exact Finset.sum_congr rfl fun k _ => by rw [← htgc k]
  have hLinj : Function.Injective L := by
    intro a b hab
    obtain ⟨ha, ea⟩ := hpt a
    obtain ⟨hb, eb⟩ := hpt b
    have heq : prodPts a tg' = prodPts b tg' := tan_ext hx ha hb (by rw [ea, eb, hab])
    have hwo : (prodPts a tg').left ≫ t.G.hom = spMap (algebraMap V (DualNumber V)) := Over.w _
    have hw : toT t (prodPts a tg').left hwo = prodPts a tg' := Over.OverMorphism.ext rfl
    obtain ⟨a0, _, huniq⟩ := hb2 _ (tanAt_of t _ hwo (by rw [hw]; exact ha))
    exact (huniq a (combAt_of_prodPts t tg htgo a _ hwo hw)).trans
      (huniq b (combAt_of_prodPts t tg htgo b _ hwo (hw.trans heq))).symm
  have hLsurj : Function.Surjective L := by
    intro v
    let w := Chart.tvec (x := x) v
    have hwt : Chart.IsTan w := Chart.isTan_tvec hx _
    have hwo : w.left ≫ t.G.hom = spMap (algebraMap V (DualNumber V)) := Over.w _
    have hw : toT t w.left hwo = w := Over.OverMorphism.ext rfl
    obtain ⟨a, ha, -⟩ := hb2 _ (tanAt_of t _ hwo (by rw [hw]; exact hwt))
    have e : w = prodPts a tg' := hw.symm.trans (prodPts_of_combAt t tg htgo a _ hwo ha)
    obtain ⟨h, eh⟩ := hpt a
    exact ⟨a, eh.symm.trans ((Chart.tcoord_congr hx e hwt h).symm.trans (Chart.tcoord_tvec hx v))⟩
  let T := LinearEquiv.ofBijective L ⟨hLinj, hLsurj⟩
  refine isUnivJ_of_dirs (Chart.isUnivChart_sub hx T) xT hc.trunc hc.zero fun j => ?_
  rw [← Category.assoc (Chart.spMap _), Chart.spMap_comp, Chart.dualLift_comp_jetSub]
  have e : T.toLinearMap (Pi.single j 1) = Mv j := hLs j
  rw [e]
  exact (hDD j).symm.trans (Chart.tcoord_spec hx _ (hDt j))
end GlobalTheory.PowGerm.UnivJets
