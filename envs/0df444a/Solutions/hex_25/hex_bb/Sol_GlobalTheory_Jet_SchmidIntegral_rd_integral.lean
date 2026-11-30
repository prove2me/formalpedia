-- Prove2me | solution 1 for GlobalTheory.Jet.SchmidIntegral.rd_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:20:14.168131+00:00
-- url     : https://prove2.me/submissions/6185285c-5b02-46db-b096-0a6e04ee8768

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ff.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDerivPhiConj
import Definitions.hex_ca.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivExpEntry
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Definitions.hex_84.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightEventuallyZero
import Theorems.hex_33.hex_87.Thm_GlobalTheory_Jet_SchmidIntegral_continuous_inv_toMK
import Theorems.hex_6a.hex_a1.Thm_GlobalTheory_Jet_SchmidIntegral_continuousOn_dInt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_27.hex_a3.Thm_Formalism_REAL_expUJ
import Theorems.hex_33.hex_fa.Thm_Formalism_REAL_mem_KG
import Theorems.hex_cc.hex_34.Thm_Formalism_REAL_oneParam
import Theorems.hex_ac.hex_d3.Thm_GlobalTheory_Dec_PsiEig_continuous_toMK
import Theorems.hex_50.hex_6b.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_curveR
import Theorems.hex_2e.hex_27.Thm_GlobalTheory_Dec_PsiEig_hasDerivAt_integral_compact
import Theorems.hex_8a.hex_3a.Thm_GlobalTheory_PhiConjDeriv_analyticAt_Phi
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.Jet.SchmidIntegral
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private lemma toMK_mem_Kset {ε : Fin n → Bool} (k : KG ε) : toMK k ∈ Kset ε :=
  (Formalism.REAL.mem_KG ε k).mp k.2
private lemma continuous_toMK_inv_mul_mul_toMK' (ε : Fin n → Bool) (Y : Mt) :
    Continuous (fun k : KG ε => (toMK k)⁻¹ * Y * toMK k) :=
  ((continuous_inv_toMK ε).matrix_mul continuous_const).matrix_mul (GlobalTheory.Dec.PsiEig.continuous_toMK ε)
private lemma leadMinor_map_star (M : Mt) (m : ℕ) (hm : m ≤ n) :
    Formalism.MainNotions.S.leadMinor (M.map star) m hm = star (Formalism.MainNotions.S.leadMinor M m hm) := by
  simp only [Formalism.MainNotions.S.leadMinor]
  have e : (M.map star).submatrix (Fin.castLE hm) (Fin.castLE hm) =
      ((M.submatrix (Fin.castLE hm) (Fin.castLE hm))ᴴ)ᵀ := by
    ext a b
    simp [Matrix.conjTranspose_apply]
  rw [e, Matrix.det_transpose, Matrix.det_conjTranspose]
private lemma map_star_mem_Omega {M : Mt} (h : M ∈ Omega n) : M.map star ∈ Omega n := by
  simp only [GlobalTheory.Dec.Omega, Set.mem_setOf_eq] at h ⊢
  intro i
  rw [leadMinor_map_star]
  exact star_ne_zero.mpr (h i)
private lemma mul_mem_UJset_flag_measures {ε : Fin n → Bool} {a b : Mt} (ha : inUJ ε a) (hb : inUJ ε b) :
    a * b ∈ UJset ε := by
  have ha' : aᴴ * Jm ε * a = Jm ε := ha
  have hb' : bᴴ * Jm ε * b = Jm ε := hb
  show (a * b)ᴴ * Jm ε * (a * b) = Jm ε
  have e : (a * b)ᴴ * Jm ε * (a * b) = bᴴ * (aᴴ * Jm ε * a) * b := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [e, ha', hb']
end GlobalTheory.Jet.SchmidIntegral
end
end

set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.SchmidIntegral
variable {n : ℕ}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.Jet.SchmidIntegral
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {l : Fin n → Fin n → Mt → ℂ}
    (hl : ∀ c d, ContinuousOn (l c d) (Omega n))
    (hd : ∀ k ∈ Kset ε, ∀ g ∈ UJset ε, k⁻¹ * g * k ∈ Omega n → ∀ X : Mt, inG ε X →
      HasDerivAt (fun t : ℝ => Phi lam ((k⁻¹ * (g * NormedSpace.exp ((t : ℂ) • X)) * k).map star))
        (∑ c, ∑ d, (k⁻¹ * X * k) c d * l c d (k⁻¹ * g * k)) 0)
    {w : KG ε → ℂ} (hw : Continuous w) {z X : Mt} (hz : inUJ ε z) (hX : inG ε X)
    (h : ∀ᶠ y in nhds z, y ∈ U1 ε) :
    Rd X (fun z => ∫ k : KG ε, Phi lam (((toMK k)⁻¹ * z * toMK k).map star) * w k ∂(muK ε)) z =
      ∫ k, dInt l X z k * w k ∂(muK ε) := by
  have hcurve : Continuous (fun s : ℝ => z * NormedSpace.exp ((s : ℂ) • X)) :=
    continuous_iff_continuousAt.mpr fun t => (GlobalTheory.Dec.PsiEig.hasDerivAt_curveR z X t).continuousAt
  have hS0 : ∀ᶠ s : ℝ in nhds 0, z * NormedSpace.exp ((s : ℂ) • X) ∈ U1 ε := by
    have ht : Filter.Tendsto (fun s : ℝ => z * NormedSpace.exp ((s : ℂ) • X)) (nhds 0) (nhds z) := by
      simpa using hcurve.tendsto 0
    exact ht.eventually h
  have hF : ∀ t ∈ {s : ℝ | z * NormedSpace.exp ((s : ℂ) • X) ∈ U1 ε}, Continuous (fun k : KG ε =>
      Phi lam (((toMK k)⁻¹ * (z * NormedSpace.exp ((t : ℂ) • X)) * toMK k).map star) * w k) := by
    intro t ht
    have hmem : ∀ k : KG ε,
        ((toMK k)⁻¹ * (z * NormedSpace.exp ((t : ℂ) • X)) * toMK k).map star ∈ Omega n :=
      fun k => map_star_mem_Omega (ht _ (toMK_mem_Kset k))
    have hcm : Continuous (fun k : KG ε =>
        ((toMK k)⁻¹ * (z * NormedSpace.exp ((t : ℂ) • X)) * toMK k).map star) :=
      (continuous_toMK_inv_mul_mul_toMK' ε _).matrix_map continuous_star
    refine Continuous.mul ?_ hw
    exact continuous_iff_continuousAt.mpr fun k =>
      ContinuousAt.comp (g := Phi lam) (GlobalTheory.PhiConjDeriv.analyticAt_Phi lam (hmem k)).continuousAt
        hcm.continuousAt
  have hF' : ContinuousOn (fun x : ℝ × KG ε => dInt l X (z * NormedSpace.exp ((x.1 : ℂ) • X)) x.2 * w x.2)
      ({s : ℝ | z * NormedSpace.exp ((s : ℂ) • X) ∈ U1 ε} ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun x : ℝ × KG ε => dInt l X (z * NormedSpace.exp ((x.1 : ℂ) • X)) x.2)
        ({s : ℝ | z * NormedSpace.exp ((s : ℂ) • X) ∈ U1 ε} ×ˢ Set.univ) :=
      (continuousOn_dInt hl X).comp
        (f := fun x : ℝ × KG ε => (z * NormedSpace.exp ((x.1 : ℂ) • X), x.2))
        ((hcurve.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun x hx => Set.mk_mem_prod (hx.1 : z * NormedSpace.exp ((x.1 : ℂ) • X) ∈ U1 ε) (Set.mem_univ _)
    exact h1.mul (hw.comp continuous_snd).continuousOn
  have hD : ∀ k : KG ε, ∀ t ∈ {s : ℝ | z * NormedSpace.exp ((s : ℂ) • X) ∈ U1 ε},
      HasDerivAt (fun s : ℝ =>
        Phi lam (((toMK k)⁻¹ * (z * NormedSpace.exp ((s : ℂ) • X)) * toMK k).map star) * w k)
        (dInt l X (z * NormedSpace.exp ((t : ℂ) • X)) k * w k) t := by
    intro k t ht
    have hk := toMK_mem_Kset k
    have hgU : z * NormedSpace.exp ((t : ℂ) • X) ∈ UJset ε :=
      mul_mem_UJset_flag_measures hz (Formalism.REAL.expUJ n ε X hX t)
    have hgO : (toMK k)⁻¹ * (z * NormedSpace.exp ((t : ℂ) • X)) * toMK k ∈ Omega n := ht _ hk
    have H := hd (toMK k) hk _ hgU hgO X hX
    have H2 := (HasDerivAt.comp_sub_const (f := fun u : ℝ => Phi lam (((toMK k)⁻¹ *
      (z * NormedSpace.exp ((t : ℂ) • X) * NormedSpace.exp ((u : ℂ) • X)) * toMK k).map star)) t t
      (by rw [sub_self]; exact H)).mul_const (w k)
    have hfun : (fun s : ℝ =>
        Phi lam (((toMK k)⁻¹ * (z * NormedSpace.exp ((s : ℂ) • X)) * toMK k).map star) * w k) =
        fun s : ℝ => Phi lam (((toMK k)⁻¹ * (z * NormedSpace.exp ((t : ℂ) • X) *
          NormedSpace.exp (((s - t : ℝ) : ℂ) • X)) * toMK k).map star) * w k := by
      funext s
      have e : t + (s - t) = s := by ring
      rw [Matrix.mul_assoc z, ← Formalism.REAL.oneParam n X t (s - t), e]
    rw [hfun]
    exact H2
  have key := GlobalTheory.Dec.PsiEig.hasDerivAt_integral_compact (muK ε) hS0 hF hF' hD
  have e0 : z * NormedSpace.exp (((0 : ℝ) : ℂ) • X) = z := by simp
  simp only [e0] at key
  exact key.deriv
end GlobalTheory.Jet.SchmidIntegral
