-- Prove2me | solution 1 for GlobalTheory.ClosedDvd.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T18:41:09.749483+00:00
-- url     : https://prove2.me/submissions/7a33920a-5eb7-4203-918f-d8666186833a

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionScaledSectionCoordinates
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_ClosedDvd_not_isUnit_cst
import Theorems.hex_26.hex_d6.Thm_GlobalTheory_ClosedDvd_exists_fst_eq_of_le
import Theorems.hex_26.hex_f4.Thm_GlobalTheory_ClosedDvd_germ_mem_of_thick
import Theorems.hex_14.hex_2d.Thm_GlobalTheory_ClosedDvd_mem_span_of_forall_pow
import Theorems.hex_2f.hex_da.Thm_GlobalTheory_ClosedDvd_dvd_on_thick
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_9f.hex_37.Thm_GlobalTheory_DvrModel_isLocallyNoetherian
import Theorems.hex_90.hex_a5.Thm_GlobalTheory_FibreLinInd_top_le_iff
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_47.hex_ac.Thm_GlobalTheory_OneBasis_ModelBasis_mem_maximalIdeal
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_05.hex_92.Thm_GlobalTheory_SS_Ord_not_isUnit_cst
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_77.Thm_GlobalTheory_TopOfFamily_isLocallyNoetherian
import Theorems.hex_40.hex_58.Thm_GlobalTheory_TorsionZero_top_le_iff
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_bb.hex_49.Thm_GlobalTheory_UnivPol_isLocallyNoetherian
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_e7.hex_82.Thm_GlobalTheory_ZH_CrdCalc_top_le_iff
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ClosedDvd
namespace GlobalTheory.ClosedDvd
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsNoetherianRing R →
    ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
    (U : UnifPre (maximalIdeal R) D A G) (k : ℕ) (σ : H0 U.LG.L k) (f f' : ∀ α, D.toPre.SecB k α) (r : R),
    (∀ α, SecIsMul D.toPre.P.A.hom r (f' α) (f α)) → (∀ e, U.ExpandsAt e k σ f') →
    ∀ (j : Fin 1 → U.LG.L.ι) (x : G.left), x ∈ (LB.LinComb U.LG.L (K := Fin 1) (fun _ => 𝟙 G.left) (fun _ => (k : ℤ))).U j →
    G.hom x = closedPoint R → cst G.hom x r ∣ gs (𝟙 G.left) x _ (σ.f j) := by
  intro R _ _ _ hN D A G _ _ U k σ f f' r hf hE j x hx hxc
  have := U.smooth
  haveI : IsNoetherianRing R := hN
  haveI : IsLocallyNoetherian G.left := LocallyOfFiniteType.isLocallyNoetherian G.hom
  obtain ⟨jL, rfl⟩ : ∃ jL, j = fun _ => jL := ⟨j 0, funext fun i => congrArg j (Subsingleton.elim i 0)⟩
  have hprime : (G.hom x).asIdeal = maximalIdeal R := by rw [hxc]; rfl
  rw [← Ideal.mem_span_singleton]
  refine mem_span_of_forall_pow _ _ ((maximalIdeal R).map (cstHom G.hom x)) ?_ fun e => ?_
  · intro ht
    have hle : (maximalIdeal R).map (cstHom G.hom x) ≤ maximalIdeal (G.left.presheaf.stalk x) :=
      Ideal.map_le_iff_le_comap.2 fun a ha => (mem_maximalIdeal _).2
        (not_isUnit_cst G.hom x (hprime ▸ ha))
    exact (Ideal.IsPrime.ne_top inferInstance) (top_le_iff.1 (ht ▸ hle))
  · obtain ⟨y, rfl⟩ := exists_fst_eq_of_le G.hom (maximalIdeal R ^ (e + 1)) x
      (hprime ▸ Ideal.pow_le_self (Nat.succ_ne_zero e))
    have hd := dvd_on_thick U e k σ f f' r hf (hE e) y jL (Set.mem_iInter.1 hx 0)
    have hm := germ_mem_of_thick G.hom (maximalIdeal R ^ (e + 1)) (σ.f fun _ => jL) y hx hd
    rwa [Ideal.map_pow] at hm
end GlobalTheory.ClosedDvd
