-- Prove2me | Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T22:52:06.289474+00:00
-- url     : https://prove2.me/theorems/9ac52a11-8e33-5ab0-acc4-5f84a645aa02
-- title:
--   Is Finite Length Of Is Artinian Ring Annihilator
-- statement:
--   Definitions and structural lemmas for Is Finite Length Of Is Artinian Ring Annihilator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsFiniteLengthOfIsArtinianRingAnnihilator.lean

import Mathlib
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_aa.hex_50.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsFiniteSubsetNonzeroLocus
import Definitions.hex_dc.hex_26.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_LengthRestrictScalarsEqSumInertiaDegOfSubset
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSmulEqMapOfIsCompactOfIsQuasiSeparated
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_67.hex_4e.Thm_GlobalTheory_QCoh_finite_sections_pullback
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_ef.hex_80.Thm_GlobalTheory_QCoh_isIso_iff_forall_affine
import Theorems.hex_c6.hex_59.Thm_GlobalTheory_QCoh_isLocalizedModule_resBasicOpen
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_6e.hex_df.Thm_GlobalTheory_QCoh_support_inter_eq_zeroLocus
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_84.hex_5d.Thm_GlobalTheory_exists_isGen_of_nonzeroLocus_eq_top
import Theorems.hex_09.hex_cd.Thm_GlobalTheory_exists_sec_finite_subset_of_isQuasiAffine
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_96.hex_7b.Thm_P2M_GlobalTheory_surjective_and_ker_unit_subscheme__42ef69d5183d
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.QCoh
universe u v
namespace GlobalTheory
section Topology
variable {T : Type*} [TopologicalSpace T] [QuasiSober T] [NoetherianSpace T]
end Topology
section Vanishing
variable {X : Scheme.{u}} {F : X.Modules}
end Vanishing
section Ample
variable {X : Scheme.{0}} {L : LB X}
end Ample
section Annihilator
theorem map_annihilator_of_isLocalizedModule {A B M N : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (T : Submonoid A) [IsLocalization T B] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup N] [Module A N] [Module B N] [IsScalarTower A B N]
    (f : M →ₗ[A] N) [IsLocalizedModule T f] :
    (Module.annihilator A M).map (algebraMap A B) = Module.annihilator B N := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 fun a ha => Module.mem_annihilator.2 fun n => ?_)
    fun b hb => ?_
  · obtain ⟨⟨m, t⟩, rfl⟩ := IsLocalizedModule.mk'_surjective T f n
    rw [algebraMap_smul, Function.uncurry_apply_pair, ← IsLocalizedModule.mk'_smul,
      Module.mem_annihilator.1 ha, IsLocalizedModule.mk'_zero]
  · obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective T b
    obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := M)
    have h (i : Fin n) : ∃ u : T, u • a • g i = 0 := (IsLocalizedModule.eq_zero_iff T f).1 <| by
      rw [map_smul, ← algebraMap_smul B, ← IsLocalization.mk'_spec' B a t, mul_smul,
        Module.mem_annihilator.1 hb, smul_zero]
    choose u hu using h
    refine (IsLocalization.mk'_mem_map_algebraMap_iff T B _ _ _).2 ⟨_, (∏ i, u i).2, ?_⟩
    rw [← Submodule.annihilator_top, ← hg, Submodule.mem_annihilator_span]
    rintro ⟨_, i, rfl⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ i)
    rw [hc, mul_comm (u i), Submonoid.coe_mul, mul_smul, mul_smul]
    exact (congrArg _ (hu i)).trans (smul_zero _)
section General
variable {X : Scheme.{u}} (F : X.Modules) [IsFiniteQC F]
def QCoh.annihilatorSheaf : X.IdealSheafData where
  ideal U := Module.annihilator Γ(X, U) Γ(F, U)
  map_ideal_basicOpen U f :=
    have := U.2.isLocalization_basicOpen f
    have := isLocalizedModule_resBasicOpen F U.2 f
    map_annihilator_of_isLocalizedModule (B := Γ(X, X.basicOpen f)) (N := Γ(F, X.basicOpen f))
      (.powers f) (resBasicOpen F f)
@[simp] theorem QCoh.annihilatorSheaf_ideal (U : X.affineOpens) :
    (annihilatorSheaf F).ideal U = Module.annihilator Γ(X, U) Γ(F, U) := rfl
theorem QCoh.coe_support_annihilatorSheaf :
    ((annihilatorSheaf F).support : Set X) = support F := by
  ext x
  obtain ⟨U, hU, hx⟩ := exists_affine_mem x
  rw [SetLike.mem_coe, Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨U, hU⟩) hx]
  exact ⟨fun h => ((support_inter_eq_zeroLocus F hU).ge ⟨h, hx⟩).1,
    fun h => ((support_inter_eq_zeroLocus F hU).le ⟨h, hx⟩).1⟩
theorem QCoh.range_annihilatorSheaf_subschemeι :
    Set.range (annihilatorSheaf F).subschemeι = support F :=
  (annihilatorSheaf F).range_subschemeι.trans (coe_support_annihilatorSheaf F)
theorem QCoh.topologicalKrullDim_annihilatorSheaf_subscheme :
    topologicalKrullDim (annihilatorSheaf F).subscheme = suppDim F := by
  rw [suppDim, ← range_annihilatorSheaf_subschemeι]
  exact (annihilatorSheaf F).subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
    |>.topologicalKrullDim_eq
end General
variable {X : Scheme.{0}} (F : X.Modules) [IsFiniteQC F]
instance QCoh.isIso_unit_annihilatorSheaf :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction
      (annihilatorSheaf F).subschemeι).unit.app F) := by
  refine (isIso_iff_forall_affine (M := F) (N := (Scheme.Modules.pushforward _).obj
    ((Scheme.Modules.pullback (annihilatorSheaf F).subschemeι).obj F)) _).2 fun U hU => ?_
  obtain ⟨h₁, h₂⟩ := surjective_and_ker_unit_subschemeι (annihilatorSheaf F) F ⟨U, hU⟩
  refine ⟨(LinearMap.ker_eq_bot (f := appLinear _ U)).1 (h₂.trans ?_), h₁⟩
  exact Submodule.le_annihilator_iff.1 Submodule.annihilator_top.ge
instance QCoh.isFiniteQC_pullback {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules) [IsFiniteQC F] :
    IsFiniteQC ((Scheme.Modules.pullback f).obj F) :=
  .of_forall_exists_affine fun y => by
    obtain ⟨U, V, hU, hV, hy, -, e⟩ := exists_affine_pair f y (W := ⊤) trivial
    have := finite_sections F hV
    exact ⟨U, hU, hy, finite_sections_pullback f F hU hV e⟩
abbrev QCoh.onAnnihilator : (annihilatorSheaf F).subscheme.Modules :=
  (Scheme.Modules.pullback (annihilatorSheaf F).subschemeι).obj F
def QCoh.isoPushforwardOnAnnihilator :
    F ≅ (Scheme.Modules.pushforward (annihilatorSheaf F).subschemeι).obj (onAnnihilator F) :=
  asIso ((Scheme.Modules.pullbackPushforwardAdjunction (annihilatorSheaf F).subschemeι).unit.app F)
end Annihilator
section DimZero
section General
variable {X : Scheme.{u}} {F : X.Modules}
variable (R : Type v) [CommRing R] [Algebra R Γ(X, ⊤)]
abbrev residueFieldAlgebraOver (x : X) : Algebra R (X.residueField x) :=
  ((X.Γevaluation x).hom.comp (algebraMap R Γ(X, ⊤))).toAlgebra
variable [IsLocallyNoetherian X] [IsFiniteQC F]
theorem QCoh.isLocallyArtinian_annihilatorSheaf (h : suppDim F ≤ 0) :
    IsLocallyArtinian (annihilatorSheaf F).subscheme :=
  have := LocallyOfFiniteType.isLocallyNoetherian (annihilatorSheaf F).subschemeι
  .of_topologicalKrullDim_le_zero ((topologicalKrullDim_annihilatorSheaf_subscheme F).trans_le h)
theorem QCoh.isArtinianScheme_annihilatorSheaf [CompactSpace X] (h : suppDim F ≤ 0) :
    IsArtinianScheme (annihilatorSheaf F).subscheme :=
  { toIsLocallyArtinian := isLocallyArtinian_annihilatorSheaf h
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (annihilatorSheaf F).subschemeι }
theorem QCoh.finite_support_of_suppDim_le_zero [CompactSpace X] (h : suppDim F ≤ 0) :
    (support F).Finite := by
  have := isArtinianScheme_annihilatorSheaf h
  rw [← range_annihilatorSheaf_subschemeι]
  exact Set.finite_range _
end General
variable {X : Scheme.{0}} {F : X.Modules} [AlgebraicGeometry.IsNoetherian X] [IsFiniteQC F]
theorem exists_isGen_of_finite {Z : Scheme.{0}} [Finite Z] [IsAffine Z] {M : LB Z} (hM : M.IsLB) :
    ∃ t : M.Gen, t.IsGen := by
  obtain ⟨s, hs, -, -⟩ := exists_sec_finite_subset_of_isQuasiAffine hM Set.finite_univ (U := ⊤)
    (Set.subset_univ _)
  exact exists_isGen_of_nonzeroLocus_eq_top s (top_le_iff.1 hs)
theorem nonempty_twist_iso_of_suppDim_le_zero (h : suppDim F ≤ 0) {M : LB X} (hM : M.IsLB) :
    Nonempty (twist F M ≅ F) := by
  have := isArtinianScheme_annihilatorSheaf h
  have hM' := LB.isLB_pull hM (annihilatorSheaf F).subschemeι
  obtain ⟨t, ht⟩ := exists_isGen_of_finite hM'
  exact ⟨(twistFunctor M).mapIso (isoPushforwardOnAnnihilator F) ≪≫
    (Twist.projIso M _ (onAnnihilator F)).symm ≪≫
    (Scheme.Modules.pushforward _).mapIso (Twist.genIso _ hM' t ht).symm ≪≫
    (isoPushforwardOnAnnihilator F).symm⟩
end DimZero
section Field
variable {X : Scheme.{0}} {k : Type} [Field k] (f : X ⟶ Sp k)
variable [LocallyOfFiniteType f] [CompactSpace X] {F : X.Modules} [IsFiniteQC F]
end Field
section Twists
variable {X : Scheme.{0}} [AlgebraicGeometry.IsNoetherian X] (k : Type v) [Field k]
  [Algebra k Γ(X, ⊤)] {F : X.Modules} [IsFiniteQC F] (h : suppDim F ≤ 0)
include h
end Twists
example (I : Ideal ℤ) [I.IsMaximal] (M : LB (Sp ℤ)) (hM : M.IsLB) :
    Nonempty (twist (tildeIntQuotient I) M ≅ tildeIntQuotient I) := by
  have : Module.Finite (CommRingCat.of ℤ) (ModuleCat.of ℤ (ℤ ⧸ I)) :=
    inferInstanceAs (Module.Finite ℤ (ℤ ⧸ I))
  have : IsFiniteQC (tildeIntQuotient I) := (isFiniteQC_tilde_iff _).2 this
  refine nonempty_twist_iso_of_suppDim_le_zero (le_of_eq ?_) hM
  rw [suppDim_tilde]
  refine (Module.supportDim_quotient_eq_ringKrullDim I).trans ?_
  letI := Ideal.Quotient.field I
  exact ringKrullDim_eq_zero_of_field _
end GlobalTheory


