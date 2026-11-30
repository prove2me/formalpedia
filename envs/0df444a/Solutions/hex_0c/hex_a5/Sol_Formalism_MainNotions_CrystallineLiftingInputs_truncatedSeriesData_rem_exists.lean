-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData.rem_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:47:16.305453+00:00
-- url     : https://prove2.me/submissions/df08e09d-1ff9-4712-bd44-79f680f19c84

import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_71.hex_85.Def_Formalism_SharpRestriction_LevelLetterCocycles_CompleteOfPow
import Definitions.hex_70.hex_3d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegerSpanGenerators
import Definitions.hex_3e.hex_62.Def_Formalism_SharpRestriction_LevelLetterCocycles_HermFlagUnipotentAnisotropicVectorSubMem
import Theorems.hex_ff.hex_8d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_wdiv
import Theorems.hex_86.hex_e6.Thm_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData_wuniq
import Theorems.hex_34.hex_4c.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_truncatedSeriesData__A_unif_2d8a73cb3255
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ae.hex_b5.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_constantCoeff_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_e0.hex_21.Thm_P2M_Formalism_MainNotions_UnusedSlot80_PhiPowers__A_pow_mem_A__f49f42c0b392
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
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
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br Formalism.MainNotions.UnusedSlot80.Relay2 PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR}
    {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL] [CommRing O] [Algebra O LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} (W : LocWach PD LL O v n)
namespace Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
theorem _root_.solution [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (hlm : ((PD.p : ℕ) : O) ∈ IsLocalRing.maximalIdeal O) (h9r : Formalism.MainNotions.LiftingTheory.P9π₀ W) {j M X σ y : ℕ}
    (hMX : 1 ≤ M + X)
    (hmem : ∃ α ∈ W.AΔ, ∃ β ∈ W.AΔ, ((PD.p : ℕ) : LetA O n) ^ σ * ((W.φA ^ j) W.π₀) ^ y =
      ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * α + Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X * β) :
    ∃ r s : LetA O n, Formalism.MainNotions.CrystallineLiftingInputs.IsRem W j M X y r ∧
      ((PD.p : ℕ) : LetA O n) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * s = ((PD.p : ℕ) : LetA O n) ^ σ * r := by
  have hs : PowerSeries.HasSubst W.π₀₁ := PowerSeries.HasSubst.of_constantCoeff_zero' (Formalism.MainNotions.LiftingTheory.uniformizer_constantCoeff_zero W h9r 0)
  set ι : PowerSeries O →ₐ[O] PowerSeries O := PowerSeries.substAlgHom (R := O) hs
  have hι : ∀ F, PowerSeries.subst (W.π₀ 0) F = ι F := fun F => by
    rw [PowerSeries.coe_substAlgHom]; rfl
  have hιi : ∀ i F, PowerSeries.subst (W.π₀ i) F = ι F := fun i F => hι F
  have hιX : ι PowerSeries.X = W.π₀₁ := by
    rw [← hι]; exact PowerSeries.subst_X hs
  have hπΔ : W.π₀ ∈ W.AΔ := h9r.1
  set a : LetA O n := ((W.φA ^ j) W.π₀) ^ y
  have haΔ : a ∈ W.AΔ := W.AΔ.pow_mem (Formalism.MainNotions.UnusedSlot80.PhiPowers.φA_pow_mem_AΔ W hπΔ j) _
  obtain ⟨Fs, hFs, -⟩ := h9r.2.1 a haΔ
  set F := Fs 0
  have haF : ∀ i, a i = ι F := by
    intro i
    have e1 : a i = a 0 := by
      show (((W.φA ^ j) W.π₀) ^ y) i = (((W.φA ^ j) W.π₀) ^ y) 0
      rw [Pi.pow_apply, Pi.pow_apply, φA_unif W j i]
    rw [e1, hFs 0, hι]
  obtain ⟨α, hαA, β, hβA, hαβ⟩ := hmem
  obtain ⟨Fα, hFα, -⟩ := h9r.2.1 α hαA
  obtain ⟨Fβ, hFβ, -⟩ := h9r.2.1 β hβA
  have hFα' : ∀ i, α i = ι (Fα i) := fun i => by rw [hFα, hιi]
  have hFβ' : ∀ i, β i = ι (Fβ i) := fun i => by rw [hFβ, hιi]
  have hι' : ∀ F, ι F = PowerSeries.subst W.π₀₁ F := fun F => by rw [PowerSeries.coe_substAlgHom]
  have hG : ∀ i, (Formalism.MainNotions.CrystallineLiftingInputs.fMX W M X) i = ι (Gd PD.p M X) := by
    intro i
    simp only [Formalism.MainNotions.CrystallineLiftingInputs.fMX, Formalism.MainNotions.LiftingTheory.qp, Gd, Pi.mul_apply, Pi.pow_apply, Pi.add_apply,
      Pi.natCast_apply, map_mul, map_pow, map_add, map_natCast, hιX]
    rfl

  have he : ((PD.p : ℕ) : LetA O n) ^ σ * a ∈ W.AΔ := W.AΔ.mul_mem (W.AΔ.pow_mem (W.AΔ.natCast_mem _) _) haΔ
  obtain ⟨f0, -, huniq⟩ := h9r.2.1 _ he
  have h1 : ∀ i, (((PD.p : ℕ) : LetA O n) ^ σ * a) i =
      PowerSeries.subst (W.π₀ i) (((PD.p : ℕ) : PowerSeries O) ^ σ * F) := by
    intro i
    rw [hιi, map_mul, map_pow, map_natCast, ← haF i]
    rfl
  have h2 : ∀ i, (((PD.p : ℕ) : LetA O n) ^ σ * a) i = PowerSeries.subst (W.π₀ i)
      (((PD.p : ℕ) : PowerSeries O) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * Fα i + Gd PD.p M X * Fβ i) := by
    intro i
    rw [hιi, map_add, map_mul, map_mul, map_pow, map_natCast, ← hFα' i, ← hFβ' i, ← hG i, hαβ]
    rfl
  have heq : ∀ i, ((PD.p : ℕ) : PowerSeries O) ^ σ * F =
      ((PD.p : ℕ) : PowerSeries O) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * Fα i + Gd PD.p M X * Fβ i := by
    intro i
    have e1 := huniq _ h1
    have e2 := huniq _ h2
    exact congrFun (e1.trans e2.symm) i

  obtain ⟨Q, R, hQR, hRd⟩ := wdiv hlm M X F
  choose Qα ρ hQρ hρd using fun i => wdiv hlm M X (Fα i)
  have hP : ∀ i, ((PD.p : ℕ) : O) ^ σ • R = ((PD.p : ℕ) : O) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y • ρ i := by
    intro i
    rw [← sub_eq_zero]
    refine wuniq hlm M X _ ?_ (((PD.p : ℕ) : PowerSeries O) ^ Formalism.MainNotions.CrystallineLiftingInputs.eY PD.p y * Qα i + Fβ i -
      ((PD.p : ℕ) : PowerSeries O) ^ σ * Q) ?_
    · exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _)
        (max_lt (lt_of_le_of_lt (Polynomial.degree_smul_le _ _) hRd)
          (lt_of_le_of_lt (Polynomial.degree_smul_le _ _) (hρd i)))
    · rw [Polynomial.coe_sub, Polynomial.coe_smul, Polynomial.coe_smul]
      have eR : (R : PowerSeries O) = F - Gd PD.p M X * Q := by rw [hQR]; ring
      have eρ : (ρ i : PowerSeries O) = Fα i - Gd PD.p M X * Qα i := by rw [hQρ i]; ring
      rw [eR, eρ]
      simp only [Algebra.smul_def, map_pow, map_natCast]
      linear_combination heq i

  have hnat : R.natDegree < M + X := by
    by_cases h0 : R = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · exact (Polynomial.natDegree_lt_iff_degree_lt h0).2 hRd
  have hRι : ∀ i, (∑ k ∈ Finset.range (M + X), algebraMap O (LetA O n) (R.coeff k) * W.π₀ ^ k) i = ι R := by
    intro i
    rw [hι', PowerSeries.subst_coe hs, Polynomial.aeval_eq_sum_range' hnat, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.mul_apply, Pi.pow_apply, Pi.algebraMap_apply, Algebra.smul_def]
    rfl
  refine ⟨∑ k ∈ Finset.range (M + X), algebraMap O (LetA O n) (R.coeff k) * W.π₀ ^ k,
    fun i => ι (ρ i), ⟨⟨R.coeff, rfl⟩, fun _ => ι Q, ?_⟩, ?_⟩
  · funext i
    rw [Pi.sub_apply, Pi.mul_apply, hRι, hG i, ← map_mul]
    show a i - ι R = _
    rw [haF i, ← map_sub, hQR]
    congr 1
    ring
  · funext i
    rw [Pi.mul_apply, Pi.mul_apply, hRι, Pi.pow_apply, Pi.pow_apply, Pi.natCast_apply,
      ← map_natCast ι, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
    congr 1
    have := congrArg (fun P : Polynomial O => (P : PowerSeries O)) (hP i)
    simp only [Polynomial.coe_smul, PowerSeries.smul_eq_C_mul, map_pow, map_natCast] at this
    exact this.symm
end Formalism.MainNotions.CrystallineLiftingInputs.truncatedSeriesData
