-- Prove2me | solution 1 for GlobalTheory.TwistPull.real_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:37:08.523106+00:00
-- url     : https://prove2.me/submissions/a5c6d74b-2f3b-49e8-add1-56c1dcc475b7

import Mathlib
import Definitions.hex_e7.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsIsScalar
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Definitions.hex_aa.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdeles
import Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ToUnitsCompToCircle
import Definitions.hex_95.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsResOfTameAt
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_1b.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HeckeCharUnramifiedOutsideOfLPowerGaloisCharStatement
import Definitions.hex_bc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ArtinPullbackIsGoodTwistOfAnticyclotomicTame
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_fe.hex_0a.Thm_Formalism_L2_Host_HChar_resInf_apply
import Theorems.hex_d4.hex_ce.Thm_Formalism_L2_Pj_conj_conj
import Theorems.hex_96.hex_cd.Thm_Formalism_LFunctionChainParameters_LHost_host_unram
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_34.hex_4b.Thm_GlobalTheory_BaseIdeleTriv_finite_idele_base_trivial
import Theorems.hex_36.hex_1d.Thm_GlobalTheory_FrobDense_eq_one_of_away
import Theorems.hex_8a.hex_34.Thm_GlobalTheory_GalChar_conj_conj
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_ad.hex_90.Thm_GlobalTheory_Mem_Chr_HChar_resInf_apply
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_Mem_EtaExt_conj_conj
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_ab.hex_b5.Thm_GlobalTheory_QNorm_IsQuad_conj_conj
import Theorems.hex_16.hex_d1.Thm_GlobalTheory_QNorm_IsQuad_finrank_eq_two
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_1f.hex_71.Thm_GlobalTheory_SeriesTie_Faithful_injective
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_f5.hex_52.Thm_GlobalTheory_ToricDistribution_host_unram
import Theorems.hex_f4.hex_d7.Thm_GlobalTheory_ToricDistribution_locInf_of_pow
import Theorems.hex_70.hex_22.Thm_GlobalTheory_ToricDistribution_resFin_of_anti
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie
open Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open GlobalTheory GlobalTheory.TwistPull
namespace GlobalTheory.TwistPull
theorem _root_.solution : ∀ (D : D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N) (art : Neutral.B1.Ideles D.host.E →* GlobalTheory.HeckeGal.Gab D.host.E N.Om), GlobalTheory.HeckeGal.IsGlobalArtin art → ∀ (r : G D.host.E N.Om →* ℂˣ) (m : ℕ), m ≠ 0 → (∀ σ, r σ ^ m = 1) → AntiHom X.cc r → ∀ (c : (AE D)ˣ →* Circle) (χ : Formalism.L2.Host.HChar D.host.E), ChrEq c χ → GlobalTheory.ToricDistribution.Corr art r χ → ∀ y : (AF D.host.F)ˣ, c (Formalism.L2.Theta.idF D y) = 1 := by
  intro D N X art ha r m hm hp hanti c χ hc hcorr y
  have : IsCMField D.host.E := D.host.isCMField_hostE
  have hpw := hcorr.pow hp
  obtain ⟨j, hj⟩ := X.cc_cm.1
  have hT : χ.TrivOn D.host.F := by
    refine ⟨GlobalTheory.ToricDistribution.resFin_of_anti (IsCMField.complexConj D.host.E)
      (Algebra.IsQuadraticExtension.finrank_eq_two _ _) (IsCMField.complexConj_ne_one _) GlobalTheory.ToricDistribution.host_unram
      (cc := X.cc) (fun x => j.injective ?_) (fun x => j.injective ?_) ha hcorr hanti, fun w k => ?_⟩
    · rw [hj]
      exact (IsCMField.complexEmbedding_complexConj D.host.E (j.comp (algebraMap D.host.E N.Om)) x).symm
    · rw [hj, hj, Complex.conj_conj]
    · rw [Formalism.L2.Host.HChar.resInf_apply]
      exact Finset.prod_eq_one fun w' _ => GlobalTheory.ToricDistribution.locInf_of_pow hm hpw w' _
  let ψ : Neutral.B1.Ideles D.host.F →* Circle := c.comp (Formalism.L2.Theta.idF D)
  have hcI : Continuous (algebraMap (AF D.host.F) (AE D)) := by
    haveI : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
    exact (continuous_id.smul continuous_const).congr fun a => (Algebra.algebraMap_eq_smul_one a).symm
  have hcont : Continuous ψ := hc.1.1.comp (Continuous.units_map _ hcI)
  have e : ∀ k : D.host.F, algebraMap (AF D.host.F) (AE D) (algebraMap D.host.F (AF D.host.F) k) =
      incA D (algebraMap D.host.F D.host.E k) := by
    intro k
    change (algebraMap D.host.F (AF D.host.F) k) ⊗ₜ[D.host.F] (1 : D.host.E) = (1 : AF D.host.F) ⊗ₜ (algebraMap _ _ k)
    exact Algebra.TensorProduct.tmul_one_eq_one_tmul k
  have hdiag : ∀ k, ψ (Neutral.B1.diagUnits D.host.F k) = 1 := fun k => by
    have : Formalism.L2.Theta.idF D (Neutral.B1.diagUnits D.host.F k) =
        Units.map (incA D).toMonoidHom (Units.map (algebraMap D.host.F D.host.E).toMonoidHom k) := Units.ext (e k)
    change c (Formalism.L2.Theta.idF D _) = 1
    rw [this]
    exact hc.1.2 _
  have hloc : ∀ v ∉ (∅ : Finset (HeightOneSpectrum (𝓞 D.host.F))), ∀ x,
      ψ (Neutral.B1.localIdele D.host.F v x) = 1 := fun v _ x => by
    refine GlobalTheory.BaseIdeleTriv.finite_idele_base_trivial D c χ hc hT _ ?_
    change (Algebra.TensorProduct.map (fstA D.host.F) (AlgHom.id D.host.F D.host.E)).toRingHom
      (((Neutral.B1.localIdele D.host.F v x : Neutral.B1.Ideles D.host.F) : AF D.host.F) ⊗ₜ[D.host.F] (1 : D.host.E)) = 1
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.map_tmul]
    have h1 : fstA D.host.F ((Neutral.B1.localIdele D.host.F v x : Neutral.B1.Ideles D.host.F) : AF D.host.F) = 1 := rfl
    rw [h1]
    rfl
  exact DFunLike.congr_fun (GlobalTheory.FrobDense.eq_one_of_away ψ hcont hdiag ∅ hloc) y
end GlobalTheory.TwistPull
