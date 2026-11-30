-- Prove2me | solution 1 for GlobalTheory.ChartPush.val_eL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:04:14.372703+00:00
-- url     : https://prove2.me/submissions/dc94bf63-2658-4268-b53d-8be5fd285511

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
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_ChartPush_prim_val
import Theorems.hex_e5.hex_11.Thm_GlobalTheory_ChartPush_val_pe
import Theorems.hex_e0.hex_66.Thm_GlobalTheory_ChartPush_alg_prim
import Theorems.hex_32.hex_5c.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_homAt_id
import Theorems.hex_5f.hex_1b.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jetMap_mk
import Theorems.hex_8d.hex_d2.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_GermD_jet_hom_ext
import Theorems.hex_21.hex_50.Thm_GlobalTheory_FrameAdjSeries_pt_X
import Theorems.hex_28.hex_66.Thm_GlobalTheory_FrameAdjSeries_pt_act
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
theorem _root_.solution (hG : GlobalFnsSt) (hA : IsAbelianScheme t'.G) (hw : w.IsGen)
    (hr : LB.Gen.Maps (LB.linCombIso w (K := PUnit.{1}) (fun _ => eSec t'.G) (fun _ => 1)) t'.PP.rig
      (ν.cm.rigPull t.PP.L t.PP.rig)) (hP : IsPrimG t wP) (hP' : IsPrimG t' wP')
    (hc : IsChartG t' x0' d F act tg uvec x') (hx : ∀ m, (x' m).left ≫ ν.φ = (x m).left) (he : FrRel w e' e)
    {Z : Scheme.{0}} {z : Z} {J J'} (hJ : Good t.PP.L z J) (hJ' : Good t'.PP.L z J') (m : ℕ)
    (r : Z ⟶ Sp (Jet S (Fin 1 × Fin d) m)) :
    val (eLG t x0 d x act e wP m) r z J = om w z J J' (r ≫ (x' m).left) * val (eLG t' x0' d x' act e' wP' m) r z J' := by
  have j₀ : jptG t' x0' d x' m (0 : Fin 1) = x' m := by
    have : (jetCopy d m (0 : Fin 1) : Jet S (Fin 1 × Fin d) m →ₐ[S] _) = AlgHom.id S _ := GermD.jet_hom_ext fun p => by
      obtain ⟨i, j⟩ := p
      obtain rfl : i = 0 := Subsingleton.elim _ _
      simp [jetCopy, GermD.jetMap_mk]
    rw [jptG, this, GermD.homAt_id, Category.id_comp]
  have k₀ := prim_val hJ hJ' hG hA hw hr hP hP' (x' m) r
  have k₁ := val_pe he hJ hJ' (fun j => MvPolynomial.X ((0 : Fin 1), j)) (fun j => psIn d m ![0] (act H.w0 j)) r
    (a := x' m) (b := x' m ≫ t'.act.act H.w0) ((pt_X m 0).trans j₀)
    ((pt_act hc m ![0] H.w0).trans (congrArg (· ≫ t'.act.act H.w0) j₀))
  rw [Category.assoc, hx] at k₀
  refine (val_mul hJ _ _ _).trans (Eq.trans ?_ (congrArg (om w z J J' (r ≫ (x' m).left) * ·) (val_mul hJ' _ _ _).symm))
  rw [val_pull hJ, val_pull hJ']
  exact alg_prim k₀ k₁
end GlobalTheory.ChartPush
