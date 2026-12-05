-- Prove2me | solution 1 for GlobalTheory.LFun.exists_isHeckeOpFull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:56.169332+00:00
-- url     : https://prove2.me/submissions/820ece08-c989-49a6-909d-170cfa020e9b

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_49.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EqPlaceIdemOfIsPrimeIdem
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_30.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralTensorAdelesEqAdelicCompletionOne
import Definitions.hex_7c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsHeckeOpFullDualLab
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_cd.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSatVecUOfDiag
import Definitions.hex_af.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsEigenSysOfHeckeLin
import Theorems.hex_08.hex_b4.Thm_GlobalTheory_LFun_rep_image
import Theorems.hex_34.hex_8a.Thm_GlobalTheory_LFun_divAt_of_diagonal
import Theorems.hex_e0.hex_38.Thm_GlobalTheory_LFun_offS_iff
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_93.Thm_Formalism_FrobeniusOrbits_OrbitSg_emb_injective
import Theorems.hex_5f.hex_dc.Thm_Formalism_IndefR_Mult_heckeLin_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_4e.hex_4e.Thm_GlobalTheory_AdelicU_Supp_emb_mem_KsphC
import Theorems.hex_69.hex_e9.Thm_GlobalTheory_AdelicU_Supp_suppF_iff_of_isPrimeIdem
import Theorems.hex_a7.hex_65.Thm_GlobalTheory_AdelicU_emb_injective
import Theorems.hex_ba.hex_0c.Thm_GlobalTheory_AdelicU_isCompact_stabLoc
import Theorems.hex_6c.hex_c5.Thm_GlobalTheory_AdelicU_isOpen_stabLoc
import Theorems.hex_a8.hex_02.Thm_GlobalTheory_HeckeDual_exists_rep
import Theorems.hex_20.hex_bb.Thm_GlobalTheory_HeckeDual_isLattice_frameLat
import Theorems.hex_af.hex_fb.Thm_GlobalTheory_LFun_heckeVec_dosetInd
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.PRep GlobalTheory.AdelicU
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta Formalism.IndefR.Mult Formalism.MainNotions.StandardLattice
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} {v : HeightOneSpectrum (𝓞 D.host.F)} {w : HeightOneSpectrum (𝓞 D.host.E)}
variable {J : Set (GA D V)} {χ : GA D V → ℂ} {S : Finset (HeightOneSpectrum (𝓞 D.host.F))}
namespace GlobalTheory.LFun
theorem _root_.solution (hJ : SphOff J χ S) (hv : v ∉ S) (h : w.under (𝓞 D.host.F) = v)
    {a : GL (Fin V.rank) (w.adicCompletion D.host.E)} (ha : IsFrameAt w (frameLat V) a)
    {g : GLoc D.sp.cm.sig V.gram v} {d : Fin V.rank → ℤ} (hd : Antitone d)
    {u : Fin V.rank → w.adicCompletion D.host.E} (hu : ∀ i, Valued.v (u i) = WithZero.exp (-d i))
    (hg : (a⁻¹ * locMat D.sp.cm.sig V.gram h g * a).1 = Matrix.diagonal u) :
    ∃ R, Hecke₂ V J χ S w (List.ofFn d) R ∧ ∀ φ : GA D V → ℂ,
      φ ∈ fixed ((rightReg ℂ _ ℂ).comp (emb D.sp.cm.sig V.gram v)) (stabLoc D.sp.cm.sig V.gram (frameLat V) v) →
      heckeLin V R φ = heckeVec ((rightReg ℂ _ ℂ).comp (emb D.sp.cm.sig V.gram v))
        (stabLoc D.sp.cm.sig V.gram (frameLat V) v) (dosetInd ℂ (stabLoc D.sp.cm.sig V.gram (frameLat V) v) g) φ := by
  classical
  have hS : OffS D S w := offS_iff.2 (h ▸ hv)
  obtain ⟨e, f, hef, h1, h2⟩ := hJ w hS
  obtain ⟨ϖ, p1, p2⟩ : ∃ ϖ ∈ w.asIdeal, ϖ ∉ w.asIdeal ^ 2 :=
    SetLike.exists_of_lt (Ideal.pow_lt_self w.asIdeal w.ne_bot w.isPrime.ne_top 2 le_rfl)
  have := GlobalTheory.HeckeDual.isLattice_frameLat V
  obtain ⟨R, r1, r2⟩ := GlobalTheory.HeckeDual.exists_rep _ (isOpen_stabLoc D.sp.cm.sig V.gram (frameLat V) v)
    (isCompact_stabLoc D.sp.cm.sig V.gram (frameLat V) v) g
  have hs := Supp.suppF_iff_of_isPrimeIdem V hef h
  have hK : ∀ x, x ∈ {k | k ∈ J ∧ SuppF V f k} ↔
      ∃ k ∈ stabLoc D.sp.cm.sig V.gram (frameLat V) v, emb D.sp.cm.sig V.gram v k = x := fun x => by
    constructor
    · rintro ⟨m1, m2⟩
      obtain ⟨k, rfl⟩ := (hs x).1 m2
      exact ⟨k, (Supp.emb_mem_KsphC V k).1 ((h1 _ m2).1 m1), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      have := (hs _).2 ⟨k, rfl⟩
      exact ⟨(h1 _ this).2 ((Supp.emb_mem_KsphC V k).2 hk), this⟩
  obtain ⟨s1, s2⟩ := rep_image (emb D.sp.cm.sig V.gram v) (emb_injective _ _ v) hK r1 r2
  refine ⟨R.image (emb D.sp.cm.sig V.gram v), ⟨e, f, ϖ, emb D.sp.cm.sig V.gram v g, hS, hef, p1, p2,
    List.pairwise_ofFn.2 fun i j hij => hd hij.le, h1, h2, (hs _).2 ⟨g, rfl⟩,
    divAt_of_diagonal h hef p1 p2 ha hu (by rw [proj_emb_self, hg]), fun γ hγ => ?_, fun γ hγ => ⟨?_, s1 γ hγ⟩, s2⟩,
    fun φ hφ => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hγ
    exact (hs _).2 ⟨y, rfl⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hγ
    exact mem_finPts.2 (projInf_emb _ _ v y)
  · rw [heckeVec_dosetInd hφ (R := R) (fun γ hγ => DoubleCoset.mem_doubleCoset.2 (r1 γ hγ))
      fun x hx => r2 x (DoubleCoset.mem_doubleCoset.1 hx)]
    funext x
    rw [heckeLin_apply, Finset.sum_image (emb_injective _ _ v).injOn, Finset.sum_apply]
    rfl
end GlobalTheory.LFun
