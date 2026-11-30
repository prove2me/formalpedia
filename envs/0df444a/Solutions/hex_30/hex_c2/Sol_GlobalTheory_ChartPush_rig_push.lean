-- Prove2me | solution 1 for GlobalTheory.ChartPush.rig_push
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:31:38.248843+00:00
-- url     : https://prove2.me/submissions/eadc6e3c-6aa9-4c7b-b6e8-207c9a55fef2

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdjointnessSeriesOfFrames
import Definitions.hex_08.hex_55.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermDPf
import Definitions.hex_77.hex_6c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBCNab
import Definitions.hex_05.hex_68.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_PrimUniqPf
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_be.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsNatCastSmulCoeffIsIntegral
import Definitions.hex_e7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HarmonicValuesInvariantUniversalEndomorphism
import Theorems.hex_55.hex_d8.Thm_GlobalTheory_ChartPush_rig_val
import Theorems.hex_17.hex_ec.Thm_P2M_GlobalTheory_ChartPush_corr_of_val__0547eb0d86c0
import Theorems.hex_3d.hex_cd.Thm_GlobalTheory_ChartPush_val_eL
import Theorems.hex_5a.hex_df.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermB_val_rigT
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ChartPush
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {X X' : Scheme.{0}} {t : SAB H X}
  {t' : SAB H X'} {ρ : X' ⟶ X} (ν : SABMap t' t ρ)
variable {ν} {w : LB.Iso t'.PP.L (t.PP.L.pull ν.cm.F)}
open GlobalTheory.FrameAdjSeries
variable {S : Type} [CommRing S] {x0 : Sp S ⟶ X} {x0' : Sp S ⟶ X'}
variable {d : ℕ} {F : Fin d → MvPowerSeries (Fin 2 × Fin d) S} {act : 𝓞 E → Fin d → MvPowerSeries (Fin 1 × Fin d) S}
  {κ : Type} [Fintype κ] {tg : κ → (Sp (DualNumber S) ⟶ t'.G.left)} {uvec : κ → Fin d → S}
  {x' : ∀ m, jOG x0' d m 1 ⟶ t'.G} {x : ∀ m, jOG x0 d m 1 ⟶ t.G}
variable {e' : ∀ m, FrTyG t' x0' d x' m} {e : ∀ m, FrTyG t x0 d x m}
variable {wP : PrimTyG t} {wP' : PrimTyG t'}
namespace GlobalTheory.ChartPush
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen) (h0 : x0' ≫ ρ = x0)
    (hr : LB.Gen.Maps (LB.linCombIso w (K := PUnit.{1}) (fun _ => eSec t'.G) (fun _ => 1)) t'.PP.rig
      (ν.cm.rigPull t.PP.L t.PP.rig)) (hP : IsPrimG t wP) (hP' : IsPrimG t' wP')
    (hc : IsChartG t' x0' d F act tg uvec x') (hx : ∀ m, (x' m).left ≫ ν.φ = (x m).left) (he : FrRel w e' e)
    (h : LB.Gen.Corr t'.PP.L _ _ _ _ (LB.pullGen t'.PP.L _ _ (eLG t' x0' d x' act e' wP' 0)
      (homAt x0' (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left) (rigT t'.G t'.PP.L t'.PP.rig (overAt x0' S) 1)) :
    LB.Gen.Corr t.PP.L _ _ _ _ (LB.pullGen t.PP.L _ _ (eLG t x0 d x act e wP 0)
      (homAt x0 (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left) (rigT t.G t.PP.L t.PP.rig (overAt x0 S) 1) := by
  refine corr_of_val₂ t' fun Z r z J J' hJ hJ' => ?_
  have k := (val_pull hJ' _ _ _).symm.trans ((val_corr hJ' h r).trans (GermB.val_rigT _ _ _ _ _ _ _ hJ'))
  have k₀ := val_eL hG hA hw hr hP hP' hc hx he hJ hJ' 0
    (r ≫ (homAt x0' (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left)
  have k₁ := rig_val hJ hJ' hr (r ≫ (overAt x0' S).hom)
  have a : (r ≫ (homAt x0' (jetAug : Jet S (Fin 1 × Fin d) 0 →ₐ[S] S)).left) ≫ (x' 0).left =
      (r ≫ (overAt x0' S).hom) ≫ eSec t'.G := by
    rw [Category.assoc, Category.assoc, ← Over.comp_left, hc.zero]; rfl
  have b : (r ≫ (overAt x0' S).hom) ≫ ρ = r ≫ (overAt x0 S).hom :=
    (Category.assoc _ _ _).trans (congrArg (r ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h0)))
  rw [a, k] at k₀
  rw [b] at k₁
  exact (val_pull hJ _ _ _).trans (k₀.trans (k₁.symm.trans (GermB.val_rigT _ _ _ _ _ _ _ hJ).symm))
end GlobalTheory.ChartPush
