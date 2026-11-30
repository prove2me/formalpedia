-- Prove2me | solution 1 for GlobalTheory.ChartCompare.dif_bijective_of_param
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:23.717494+00:00
-- url     : https://prove2.me/submissions/146786f2-75be-44e9-a83b-2aa71ec74df9

import Mathlib
import Definitions.hex_46.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsChartIff
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_c7.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_JetChartLaws
import Definitions.hex_b3.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_GlobalBasisAlgebra
import Definitions.hex_c8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUniqueCoord
import Definitions.hex_68.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DifBijectiveOfParam
import Theorems.hex_72.hex_53.Thm_GlobalTheory_ChartCompare_algMap_eq
import Theorems.hex_84.hex_50.Thm_GlobalTheory_ChartCompare_tv_dif
import Theorems.hex_b6.hex_90.Thm_GlobalTheory_FrameTangent_tan_pull
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChartCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.IndefiniteRowSideFullHecke.JetChartLaws GlobalTheory.FrameTangent
open MvPolynomial (X C)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {X0 : Scheme.{0}} {S : Type} [CommRing S] {x0 : Sp S ⟶ X0} {G : Over X0} [GrpObj G] [IsCommMonObj G] {d : ℕ}
  {j : JetPts G x0 d}
namespace GlobalTheory.ChartCompare
theorem _root_.solution (h : IsFormalParam G x0 j) : Function.Bijective (dif x0 (j 1) (h.2.1 1)) := by
  have hmk : ∀ W : TanM x0 G,
      algMap x0 (Ideal.Quotient.mkₐ S (RingHom.ker (Chart.fstD S))) ≫ tv W = 1 := fun W => by
    refine tan_pull x0 _ ?_ _ (tv_zero' W)
    rw [algMap_eq, homAt_comp]
    congr 1
    refine AlgHom.ext fun r => Ideal.Quotient.eq.2 ?_
    simp [RingHom.mem_ker]
  have hfst : ∀ W : TanM x0 G, homAt x0 (Chart.fstD S) ≫ tv W = 1 := fun W => by
    refine tan_pull x0 _ ?_ _ (tv_zero' W)
    rw [homAt_comp]
    congr 1
    exact AlgHom.ext fun r => by simp
  constructor
  · intro c c' hc
    have e := (h.2.2 1 (DualNumber S) _ Chart.kerD_sq _ (hmk (dif x0 (j 1) (h.2.1 1) c'))).unique
      (congrArg tv hc : algMap x0 (jetVec c) ≫ j 1 = _) (rfl : algMap x0 (jetVec c') ≫ j 1 = _)
    funext i
    have := congrArg TrivSqZeroExt.snd (AlgHom.congr_fun e (z 1 i))
    rwa [jetVec_z_one, jetVec_z_one, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_inr] at this
  · intro W
    obtain ⟨f, hf, -⟩ := h.2.2 1 (DualNumber S) _ Chart.kerD_sq _ (hmk W)
    have e : (Chart.fstD S).comp f = jetAug :=
      (h.2.2 1 S ⊥ (Ideal.bot_pow (by omega)) 1 (MonObj.comp_one _)).unique
        (by rw [algMap_eq, ← hcomp, ← algMap_eq x0 f, hf, hfst]) (h.2.1 1)
    refine ⟨fun i => (f (z 1 i)).snd, tv_injective ?_⟩
    refine (tv_dif x0 _ _ _).trans ?_
    rw [← hf, algMap_eq]
    congr 2
    refine jext fun i => ?_
    rw [jetVec_z_one]
    exact TrivSqZeroExt.ext ((AlgHom.congr_fun e (z 1 i)).trans (jetAug_z 1 i)).symm rfl
end GlobalTheory.ChartCompare
