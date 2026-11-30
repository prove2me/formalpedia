-- Prove2me | solution 1 for PositivityTheory.Xgn.GermSystem.Bc.chart_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:57:34.250175+00:00
-- url     : https://prove2.me/submissions/10f7be9c-9755-4821-855a-5d6753d45ab5

import Definitions.hex_f5.hex_30.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ToFirst
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_79.hex_e1.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDJet
import Definitions.hex_05.hex_8a.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatLieBc
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_cc.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartJetTrD
import Definitions.hex_0f.hex_30.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBMapPf
import Definitions.hex_7e.hex_fe.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdLB
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_7d.hex_44.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CompListProd
import Theorems.hex_f3.hex_34.Thm_PositivityTheory_Xgn_GermSystem_Bc_comb_bc
import Theorems.hex_67.hex_86.Thm_PositivityTheory_Xgn_GermSystem_Bc_sq_of
import Theorems.hex_b3.hex_a6.Thm_PositivityTheory_Xgn_GermSystem_Bc_sq_subst
import Theorems.hex_98.hex_1d.Thm_PositivityTheory_Xgn_GermSystem_Bc_jpt_bc
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_a6.hex_60.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_jetCoef_aug
import Theorems.hex_ea.hex_28.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_jetCoef_trunc
import Theorems.hex_1c.hex_81.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_psTrunc_map
import Theorems.hex_9e.hex_46.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_spMap_alg_self
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.GermSystem PositivityTheory.Xgn.GermSystem.Bc
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1 GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.JetTr
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X0 : Scheme.{0}} (t : SAB H X0)
variable {S S₂ : Type} [CommRing S] [CommRing S₂] (f : S →+* S₂) (x : Sp S ⟶ X0)
variable {d : ℕ} (y : ∀ m, jOG x d m 1 ⟶ t.G)
namespace PositivityTheory.Xgn.GermSystem.Bc
theorem _root_.solution {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
    {tg : Fin d → (Sp (DualNumber S) ⟶ t.G.left)} (h : IsChartG t x d F act tg (fun l j => if l = j then 1 else 0) y) :
    IsChartG t (spMap f ≫ x) d (fun i => MvPowerSeries.map f (F i)) (fun a i => MvPowerSeries.map f (act a i))
      (fun l => spMap (GlobalTheory.CompanionTheory.Ar.dualMap f) ≫ tg l) (fun l j => if l = j then 1 else 0) (yBC t f x y) where
  zero m := by
    let ρ : overAt (spMap f ≫ x) S₂ ⟶ overAt x S := Over.homMk (spMap f) (by
      change spMap _ ≫ spMap _ ≫ x = spMap _ ≫ spMap f ≫ x
      rw [spMap_alg_self, spMap_alg_self, Category.id_comp, Category.id_comp])
    have e : homAt (spMap f ≫ x) (jetAug : Jet S₂ (Fin 1 × Fin d) m →ₐ[S₂] S₂) ≫ cO f x _ m =
        ρ ≫ homAt x (jetAug : Jet S (Fin 1 × Fin d) m →ₐ[S] S) := by
      apply Over.OverMorphism.ext
      change spMap _ ≫ spMap _ = spMap _ ≫ spMap _
      rw [spMap_cp, spMap_cp, jetCoef_aug]
    rw [yBC, ← Category.assoc, e, Category.assoc, h.zero, MonObj.comp_one]
  trunc m := by
    rw [yBC, yBC, ← Category.assoc, sq_of f x _ _ (jetCoef_trunc f _ m).symm, Category.assoc, h.trunc]
  law m := by
    rw [jpt_bc, jpt_bc, ← MonObj.comp_mul, ← h.law, yBC, ← Category.assoc,
      sq_subst f x m (fun p : Fin 1 × Fin d => psTrunc m (F p.2)) _ (fun i => psTrunc_map f m _), Category.assoc]
  act m a := by
    rw [yBC, Category.assoc, h.act, ← Category.assoc (homAt _ _),
      sq_subst f x m (fun p : Fin 1 × Fin d => psTrunc m (act a p.2)) _ (fun i => psTrunc_map f m _), Category.assoc]
  tan l := by
    have := comb_bc t f x (h.tan l)
    convert this using 2 with j j
    · change spMap _ ≫ spMap _ ≫ (y 1).left = spMap _ ≫ spMap _ ≫ (y 1).left
      rw [← Category.assoc, ← Category.assoc, spMap_cp, spMap_cp]
      congr 2
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro r
        change (MvPolynomial.aeval _) (MvPolynomial.map f (MvPolynomial.C r)) =
          GlobalTheory.CompanionTheory.Ar.dualMap f ((MvPolynomial.aeval _) (MvPolynomial.C r))
        ext <;> simp [GlobalTheory.CompanionTheory.Ar.dualMap, TrivSqZeroExt.algebraMap_eq_inl]
      · intro i
        change (MvPolynomial.aeval _) (MvPolynomial.map f (MvPolynomial.X i)) =
          GlobalTheory.CompanionTheory.Ar.dualMap f ((MvPolynomial.aeval _) (MvPolynomial.X i))
        rw [MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        split_ifs
        · ext <;> simp [GlobalTheory.CompanionTheory.Ar.dualMap]
        · simp
    · split_ifs <;> simp
  basis v := ⟨v, fun j => by simp, fun a ha => funext fun j => by simpa using ha j⟩
end PositivityTheory.Xgn.GermSystem.Bc
