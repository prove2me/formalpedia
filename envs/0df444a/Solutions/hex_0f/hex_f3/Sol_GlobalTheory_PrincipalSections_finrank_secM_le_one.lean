-- Prove2me | solution 1 for GlobalTheory.PrincipalSections.finrank_secM_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T07:59:17.44863+00:00
-- url     : https://prove2.me/submissions/9d01b9d6-9764-424e-b272-0e4fa3069422

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_42.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyZeroEquivSections
import Definitions.hex_db.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBPullIsoOfIsOpenImmersion
import Definitions.hex_0a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyFiniteOfAffineCover
import Definitions.hex_68.hex_52.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankCechLBHomologyExtProdStatement
import Definitions.hex_74.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MumfordBundleCechCohomologyFinrankStatement
import Definitions.hex_9c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_FinrankPrincipalPolarisationSectionModuleLeOne
import Theorems.hex_97.hex_ee.Thm_GlobalTheory_PrincipalSections_finrank_secOnR_le_one
import Theorems.hex_f5.hex_ac.Thm_GlobalTheory_AbLaw_SecOn_pullLE_bijective_of_le_opensRange
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_7d.hex_ad.Thm_GlobalTheory_LB_globalEquivSecM_smul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_c0.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_isLB
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KuennethOne.rs_self



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
open GlobalTheory GlobalTheory.PrincipalSections
namespace GlobalTheory.PrincipalSections
theorem _root_.solution : ∀ (K : Type) [Field K] [IsAlgClosed K] (P : PolAV (Spec (CommRingCat.of K))), Module.finrank Γ((baseOver (Spec (CommRingCat.of K))).left, ⊤) (SecM P.A P.L 1 (baseOver (Spec (CommRingCat.of K)))) ≤ 1 := by
  intro K _ _ P
  let T := baseOver (Spec (CommRingCat.of K))
  let f' : (T ⊗ P.A).left ⟶ Spec (CommRingCat.of K) := (fst T P.A).left
  have : IsIso (snd T P.A).left := inferInstanceAs (IsIso (pullback.snd (𝟙 _) P.A.hom))
  have w : (snd T P.A).left ≫ P.A.hom = f' ≫ Spec.map (CommRingCat.ofHom (RingHom.id K)) := by
    rw [CommRingCat.ofHom_id, Spec.map_id]
    exact (pullback.condition (f := 𝟙 _) (g := P.A.hom)).symm
  let e₁ : SecOnR P.A.hom P.L ⊤ ≃ₗ[K] SecOnR f' (P.L.pull (snd T P.A).left) ⊤ :=
    LinearEquiv.ofBijective (SecOnR.pull P.L w ⊤ ⊤ le_top)
      (SecOn.pullLE_bijective_of_le_opensRange P.L (snd T P.A).left
        (Scheme.Hom.opensRange_of_isIso _).ge le_top le_top)
  have hM : (LPow P.A P.L 1 T).IsLB := DVR.linComb_isLB _ P.isLB _ _
  obtain ⟨u, hu⟩ := lbIso_of_chartPull (chartPullOne P.L (snd T P.A).left) hM
  let e₂ : SecOnR f' (P.L.pull (snd T P.A).left) ⊤ ≃ₗ[K] SecOnR f' (LPow P.A P.L 1 T) ⊤ :=
    SecOnR.linEquiv f' (SecOn.congr (pull_isLB P.isLB _) hM u hu ⊤)
  refine le_of_eq_of_le ?_ ((e₁ ≪≫ₗ e₂).finrank_eq.symm.trans_le (finrank_secOnR_le_one K P))
  refine congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (R := K) (R' := Γ(T.left, ⊤))
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
    ((SecOnR.of f' _ ⊤).symm.toAddEquiv.trans (GlobalTheory.LB.globalEquivSecM P.A P.L 1 T))
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
    fun r s => ?_).symm
  refine Eq.trans ?_ (GlobalTheory.LB.globalEquivSecM_smul P.A P.L 1 T _ ((SecOnR.of f' _ ⊤).symm s))
  exact congrArg (fun c : Γ((T ⊗ P.A).left, ⊤) =>
    GlobalTheory.LB.globalEquivSecM P.A P.L 1 T (c • (SecOnR.of f' _ ⊤).symm s))
    (rs_self le_top _)
end GlobalTheory.PrincipalSections
