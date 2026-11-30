-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt.lift_of_killing_polynomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:44:48.284267+00:00
-- url     : https://prove2.me/submissions/bbec8275-3981-49a9-8c0a-c6105686d477

import Definitions.hex_24.hex_31.Def_Formalism_SharpRestriction_LevelLetterCocycles_Step1KillXList
import Definitions.hex_b5.hex_cc.Def_Formalism_SharpRestriction_LevelLetterCocycles_PadicValNatFactorialSucc
import Definitions.hex_ef.hex_d3.Def_Formalism_SharpRestriction_LevelLetterCocycles_MultVNonneg
import Definitions.hex_27.hex_7d.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantLetterIdempotentSmul
import Theorems.hex_23.hex_62.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_invariantLetter_sub
import Theorems.hex_de.hex_98.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_uniformizer_smul_inverse_smul
import Theorems.hex_69.hex_76.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_smul_comm_O_EE
import Theorems.hex_dd.hex_20.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_q_pow_smul_inverse_pow_smul
import Theorems.hex_f8.hex_12.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_mem_of_natCast_pow_smul_mem
import Theorems.hex_a7.hex_c9.Thm_Formalism_CL_CSharpG_key
import Theorems.hex_8e.hex_24.Thm_Formalism_CL_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f7.hex_c4.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_delta_fixes_inverse
import Theorems.hex_ae.hex_a2.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_derivation_on_wach_module_apply
import Theorems.hex_60.hex_0b.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_invariantLetter_derivation
import Theorems.hex_67.hex_2c.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_invariantLetter_fixed_smul
import Theorems.hex_1e.hex_07.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_invariantLetter_gamma_sub
import Theorems.hex_2c.hex_59.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_invariantLetter_polynomial_derivation
import Theorems.hex_01.hex_d6.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_inverse_smul_uniformizer_smul
import Theorems.hex_b2.hex_83.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_qLattice_add
import Theorems.hex_54.hex_ce.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_qLattice_mono
import Theorems.hex_90.hex_70.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_qLattice_polynomial_derivation
import Theorems.hex_6d.hex_d4.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_ExtensionLemmaAlt_uniformizer_smul_derivation
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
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
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.RamifiedCoefficientChains TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
open Polynomial
variable (W : LocWach PD LL O v n) (T : LocLat G Qp LL O)
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
theorem _root_.solution [NeZero n] (hR : Formalism.MainNotions.LiftingTheory.lifta_Ring W) (hDS : DerivationPreservesQLattice W)
    (hB : Sh.BasTool W) (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hT : IsCrys PD T.ρ) (c : ZMod n) (a N s₁ : ℕ)
    (R : Polynomial O) (hR0 : R.coeff 0 = ((PD.p : ℕ) : O) ^ s₁)
    (hkill : ∀ y₀, QLattice W T c a y₀ → Polynomial.aeval (derivationOnWachModule W T) (X * R) y₀ ∈ W.N T)
    (zc μ ν : W.DD T) (hzc : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c zc) (hμ : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c μ)
    (hν : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c ν)
    (h3 : Formalism.MainNotions.CrystallineLiftingInputs.InPN W T 1 (((PD.p : ℕ) : O) ^ N • zc + (W.γ T μ - μ)))
    (h6 : ((PD.p : ℕ) : O) ^ N • ν - Formalism.MainNotions.LiftingTheory.qp W ^ a • μ ∈ W.N T) :
    Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (liftingSection W T R a ν zc) ∧
    Formalism.MainNotions.CrystallineLiftingInputs.InPN W T 1 (((PD.p : ℕ) : O) ^ s₁ • zc +
      (W.γ T (liftingSection W T R a ν zc) - liftingSection W T R a ν zc)) ∧
    QLattice W T c a (((PD.p : ℕ) : O) ^ N • liftingSection W T R a ν zc - ((PD.p : ℕ) : O) ^ s₁ • μ) ∧
    Formalism.MainNotions.CrystallineLiftingInputs.InPN W T 1
      (W.γ T (((PD.p : ℕ) : O) ^ N • liftingSection W T R a ν zc - ((PD.p : ℕ) : O) ^ s₁ • μ) -
        (((PD.p : ℕ) : O) ^ N • liftingSection W T R a ν zc - ((PD.p : ℕ) : O) ^ s₁ • μ)) := by
  have hU := hR.πU
  have hπΔ := hR.πΔ
  have hqU := hR.qU
  have hqΔ := Formalism.MainNotions.LiftingTheory.lifta_qΔ W hπΔ
  set d := derivationOnWachModule W T with hd
  set pp : O := ((PD.p : ℕ) : O) with hpp
  have ciFix : ∀ δ ∈ W.DelF, W.γE δ (uniformizerInverse W) = uniformizerInverse W :=
    fun δ hδ => delta_fixes_inverse W _ hπΔ hU δ hδ
  have qiFix : ∀ δ ∈ W.DelF, W.γE δ (Ring.inverse (algebraMap (LetA O n) W.EE (Formalism.MainNotions.LiftingTheory.qp W)) ^ a) =
      Ring.inverse (algebraMap (LetA O n) W.EE (Formalism.MainNotions.LiftingTheory.qp W)) ^ a := by
    intro δ hδ
    rw [map_pow, delta_fixes_inverse W _ hqΔ hqU δ hδ]
  set R1 := Polynomial.divX R with hR1
  have hsplit : R = R1 * X + C (pp ^ s₁) := by
    rw [← hR0, mul_comm]
    exact (Polynomial.X_mul_divX_add R).symm
  set m₀ := Ring.inverse (algebraMap (LetA O n) W.EE (Formalism.MainNotions.LiftingTheory.qp W)) ^ a • ν with hm₀def
  set dz := uniformizerInverse W • zc with hdzdef
  have hm₀ : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c m₀ := invariantLetter_fixed_smul W T _ qiFix hν
  have hdz : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c dz := invariantLetter_fixed_smul W T _ ciFix hzc
  obtain ⟨y, hyN, hyΔ, hye⟩ := h3
  have he₁ : uniformizerInverse W • (pp ^ N • zc + (W.γ T μ - μ)) = y := by
    rw [hye, pow_one, inverse_smul_uniformizer_smul W T hU]
  have hy_eq : y = pp ^ N • dz + d μ := by
    rw [← he₁, smul_add, hd, derivation_on_wach_module_apply, hdzdef, smul_comm_O_EE]
  have hyDL : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c y := by
    rw [← he₁]
    exact invariantLetter_fixed_smul W T _ ciFix (dl_add W T (dl_smul W T _ hzc) (invariantLetter_gamma_sub W T hμ))
  have hyQ : QLattice W T c 0 y := ⟨hyDL, by simpa using hyN⟩
  set u₀ := pp ^ N • m₀ - μ with hu₀def
  have hu₀ : QLattice W T c a u₀ := by
    refine ⟨invariantLetter_sub W T (dl_smul W T _ hm₀) hμ, ?_⟩
    rw [hu₀def, smul_sub, smul_comm (Formalism.MainNotions.LiftingTheory.qp W ^ a) (pp ^ N) m₀, hm₀def, q_pow_smul_inverse_pow_smul W T hqU]
    exact h6
  have hms : liftingSection W T R a ν zc = Polynomial.aeval d R m₀ + Polynomial.aeval d R1 dz := rfl
  have key : Polynomial.aeval d R μ = pp ^ s₁ • μ + Polynomial.aeval d R1 (d μ) := by
    conv_lhs => rw [hsplit]
    rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, LinearMap.add_apply,
      Module.End.mul_apply, Module.algebraMap_end_apply, add_comm]
  set u := pp ^ N • liftingSection W T R a ν zc - pp ^ s₁ • μ with hudef
  have e1 : Polynomial.aeval d R u₀ = pp ^ N • Polynomial.aeval d R m₀ - Polynomial.aeval d R μ := by
    rw [hu₀def, (Polynomial.aeval d R).map_sub, (Polynomial.aeval d R).map_smul]
  have e2 : Polynomial.aeval d R1 y = pp ^ N • Polynomial.aeval d R1 dz + Polynomial.aeval d R1 (d μ) := by
    rw [hy_eq, (Polynomial.aeval d R1).map_add, (Polynomial.aeval d R1).map_smul]
  have hu_eq : u = Polynomial.aeval d R u₀ + Polynomial.aeval d R1 y := by
    rw [hudef, hms, e1, e2, key, smul_add]
    abel
  have hXP : ∀ (Q : Polynomial O) (x : W.DD T),
      d (Polynomial.aeval d Q x) = Polynomial.aeval d (X * Q) x := by
    intro Q x
    rw [map_mul, Polynomial.aeval_X, Module.End.mul_apply]
  have hDLms : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (liftingSection W T R a ν zc) := by
    rw [hms]
    exact dl_add W T (invariantLetter_polynomial_derivation W T hπΔ hU R hm₀) (invariantLetter_polynomial_derivation W T hπΔ hU R1 hdz)
  have hQu : QLattice W T c a u := by
    rw [hu_eq]
    exact qLattice_add W T (qLattice_polynomial_derivation W T hDS hA hT c a R hu₀)
      (qLattice_mono W T (Nat.zero_le a) (qLattice_polynomial_derivation W T hDS hA hT c 0 R1 hyQ))
  have hdu : d u = Polynomial.aeval d (X * R) u₀ + Polynomial.aeval d (X * R1) y := by
    rw [hu_eq, map_add, hXP, hXP]
  have hduN : d u ∈ W.N T := by
    rw [hdu]
    refine (W.N T).add_mem (hkill u₀ hu₀) ?_
    have h := (qLattice_polynomial_derivation W T hDS hA hT c 0 (X * R1) hyQ).2
    rw [pow_zero, one_smul] at h
    exact h
  have hduDL : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c (d u) := invariantLetter_derivation W T hπΔ hU hQu.1

  set w := pp ^ s₁ • dz + d (liftingSection W T R a ν zc) with hwdef
  have hexpr : pp ^ s₁ • zc + (W.γ T (liftingSection W T R a ν zc) - liftingSection W T R a ν zc) = W.π₀ • w := by
    rw [hwdef, smul_add, smul_comm W.π₀ (pp ^ s₁) dz, hdzdef, uniformizer_smul_inverse_smul W T hU, hd,
      uniformizer_smul_derivation W T hU]
  have hpw : pp ^ N • w = pp ^ s₁ • y + d u := by
    have h1 : pp ^ N • dz = y - d μ := by rw [hy_eq]; abel
    have h2 : pp ^ N • liftingSection W T R a ν zc = u + pp ^ s₁ • μ := by rw [hudef]; abel
    rw [hwdef, smul_add, smul_comm (pp ^ N) (pp ^ s₁) dz, h1, ← d.map_smul (pp ^ N), h2,
      d.map_add, d.map_smul, smul_sub]
    abel
  have hwDL : Formalism.MainNotions.CrystallineLiftingInputs.DL W T c w :=
    dl_add W T (dl_smul W T _ hdz) (invariantLetter_derivation W T hπΔ hU hDLms)
  have hwN : w ∈ W.N T := by
    refine mem_of_natCast_pow_smul_mem W T hB hA hT c N hwDL ?_
    rw [hpw]
    exact (W.N T).add_mem ((W.N T).smul_of_tower_mem _ hyN) hduN
  refine ⟨hDLms, ⟨w, hwN, hwDL.2, by rw [pow_one, hexpr]⟩, hQu, ⟨d u, hduN, hduDL.2, ?_⟩⟩
  rw [pow_one, hd, uniformizer_smul_derivation W T hU]
end Formalism.MainNotions.RamifiedCoefficientChains.S9.ExtensionLemmaAlt
