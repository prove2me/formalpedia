-- Prove2me | solution 1 for Formalism.MainNotions.CrystallineLiftingInputs.Tools.clause5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:41:03.690984+00:00
-- url     : https://prove2.me/submissions/58c6a56d-b5aa-4f4b-818f-b348331f9d74

import Mathlib
import Definitions.hex_b9.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingInputs
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_38.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelClauseOfOpenTool
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_c8.hex_3e.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusIterateUniformizerUnitProducts
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_cf.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkFilLetter
import Definitions.hex_eb.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HodgeFontaineExactness_OneNotMemFilOne
import Definitions.hex_fa.hex_a2.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalClauseOfFrobeniusHyps
import Theorems.hex_f7.hex_71.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_qpow___mem_039f414a7857
import Theorems.hex_2b.hex_d4.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_inPN_iff
import Theorems.hex_d6.hex_a5.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_lO_smul
import Theorems.hex_e1.hex_83.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools___lA_569395228caf
import Theorems.hex_ad.hex_2c.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_UPi__A_40375ccdf501
import Theorems.hex_f2.hex_91.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools__pow_A__54f7df194e15
import Theorems.hex_9f.hex_7a.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools__A_A__030d57457e01
import Theorems.hex_36.hex_17.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools___pow_apply_eca66853b993
import Theorems.hex_26.hex_31.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN_add
import Theorems.hex_9a.hex_9d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN_smul
import Theorems.hex_66.hex_50.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN_sum
import Theorems.hex_aa.hex_62.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools_InMN__sub_259ee8124448
import Theorems.hex_41.hex_89.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools____lA_fdf669dfd9f5
import Theorems.hex_8d.hex_05.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_lin_id
import Theorems.hex_96.hex_4a.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_natCast_pow_smul_sub_sum_eq
import Theorems.hex_01.hex_5d.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_p_power_smul_sub_sum
import Theorems.hex_6b.hex_42.Thm_P2M_Formalism_MainNotions_CrystallineLiftingInputs_Tools__A_A__6b2782e40f26
import Theorems.hex_ee.hex_6e.Thm_Formalism_MainNotions_CrystallineLiftingInputs_Tools_key_id
import Theorems.hex_48.hex_f2.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_e2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_61.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_pow
import Theorems.hex_9d.hex_39.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_prod
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_qpow
import Theorems.hex_21.hex_b0.Thm_Formalism_MainNotions_UnusedSlot80_SatW_isUnit_EE_of_UPi
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_78.hex_e3.Thm_Formalism_MainNotions_UnusedSlot80_SatW_sat_basis
import Theorems.hex_64.hex_a1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_smul_cancel
import Theorems.hex_c8.hex_2a.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_sub
import Theorems.hex_81.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_DV_d_toDV
import Theorems.hex_c5.hex_b1.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_coc_of
import Theorems.hex_e0.hex_ca.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_inj
import Theorems.hex_1c.hex_3d.Thm_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM_sub
import Theorems.hex_98.hex_b5.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_add
import Theorems.hex_70.hex_b2.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_mul
import Theorems.hex_84.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_Inv1_pow
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_13.hex_7c.Thm_Formalism_WachCohomologyFacts_PExt_extMap_apply
import Theorems.hex_0e.hex_87.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi____8407c50ce5f6
import Theorems.hex_8a.hex_97.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_mem_A__of_p_pow_667f548a2de6
import Theorems.hex_4e.hex_55.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM__K_f98d7a627b28
import Theorems.hex_42.hex_10.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_inPM___b61be1fe8fdf
import Theorems.hex_23.hex_98.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
import Theorems.hex_5f.hex_a6.Thm_P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
import Theorems.hex_73.hex_32.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_mem_Z1D__480100e2035b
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
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_sub
attribute [local simp] Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice.DV.d_toDV
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell
attribute [local simp] Formalism.WachCohomologyFacts.PExt.extMap_apply
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___417418e50408
attribute [local simp] P2M_Formalism_MainNotions_UnusedSlot80_WachFrobeniusLattice_latD___f83d68b98850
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
open Formalism Formalism.MainNotions Formalism.MainNotions.CrystallineLiftingInputs Formalism.MainNotions.CrystallineLiftingInputs.Tools
open Module Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
open Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW Formalism.MainNotions.UnusedSlot80.WachFrobeniusLattice Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.CrystallineLiftingInputs.Tools
theorem _root_.solution [IsDomain O] (hA : Formalism.MainNotions.LiftingTheory.CaseA W) (hR : RingA W)
    (hO : ∀ c : O, ((PD.p : ℕ) : O) * c = 0 → c = 0)
    {T : LocLat G Qp LL O} (hT : IsCrys PD T.ρ) (hmod : Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters W T W.π₀)
    {H M η : ℕ} {hi : ZMod n → ℕ} (hHM : H < (PD.p - 1) * M) (h11 : 11 ≤ PD.p)
    (h5T : Formalism.MainNotions.DeltaInvariantLattices.p5 W T (fun _ => H) hi) {c : ZMod n}
    (hqη : ∀ x ∈ W.N T, (letE c : LetA O n) • x = x → Formalism.MainNotions.LiftingTheory.qp W ^ η • W.φD T x ∈ W.N T)
    (c1 : ∀ x ∈ W.NΔ T, ∃ y ∈ W.NΔ T, W.φD T (W.π₀ ^ M • x) = (W.π₀ ^ M * Formalism.MainNotions.WachCoordinates.qP W) • y)
    (c2 : ∀ w : W.DD T, InPM T M w → ∃! z : W.DD T, InPM T M z ∧ W.φD T z - z = w)
    (h2aK : Formalism.MainNotions.DeltaInvariantLattices.p2aK W T) (hInv : GrInj W) {σ : ℕ} {w z : W.DD T}
    (hw : InI W T c w) (htr : IsTrunc W T c 1 M η σ w z) :
    (∃ x : W.wachCocyclesDelta T, (x : W.DD T × W.DD T).1 = z ∧ InPN W T M (x : W.DD T × W.DD T).2) ∧
      (InPN W T 1 w → ∀ x : W.wachCocyclesDelta T, (x : W.DD T × W.DD T).1 = z →
        InPN W T M (x : W.DD T × W.DD T).2 → W.clK T x = 0) := by
  obtain ⟨hDL, ⟨kk, k, hk⟩, -⟩ := hw
  obtain ⟨cc, r, s, ⟨hc0, hcc, hser⟩, hrs, hz⟩ := htr
  have hg : W.gamK = W.gam := W.gamK_eq_one hA.2.1 hA.2.2
  obtain ⟨h3, h6⟩ := ring_clauses W hR
  set L : LetA O n := ((PD.p : ℕ) : LetA O n) with hL
  set K := max M η + 1 with hK
  obtain ⟨j, hj⟩ := hser K
  have hl1 : (0 : ℝ) ≤ (PD.p : ℝ) - 1 := by
    have : (11 : ℝ) ≤ PD.p := by exact_mod_cast h11
    linarith
  have heK : ∀ y ∈ Finset.range K, eY PD.p y ≤ eY PD.p K := by
    intro y hy
    apply Nat.ceil_mono
    apply div_le_div_of_nonneg_right _ hl1
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast (Finset.mem_range.1 hy).le
  have hz' : z = ((PD.p : ℕ) : O) ^ σ • W.φD T w - ∑ y ∈ Finset.range K, s y • W.φD T (cc y) := by
    rw [hz]; simp only [pow_one]
  have hrs' : ∀ y, L ^ eY PD.p y * s y = L ^ σ * r y := fun y => (hrs y).2
  have hrem : ∀ y, ∃ g, W.φA W.π₀ ^ y - r y = W.π₀ ^ M * Formalism.MainNotions.LiftingTheory.qp W ^ η * g := fun y => by
    obtain ⟨-, g, hg'⟩ := (hrs y).1
    exact ⟨g, by simpa [pow_one, fMX] using hg'⟩
  have ht : ∀ y, InMN T M ((W.φA W.π₀ ^ y - r y) • W.φD T (cc y)) := by
    intro y
    obtain ⟨g, hg'⟩ := hrem y
    refine ⟨g • (Formalism.MainNotions.LiftingTheory.qp W ^ η • W.φD T (cc y)),
      Submodule.smul_mem _ _ (hqη _ (hcc y).2 (hcc y).1.1), ?_⟩
    rw [hg', smul_smul, smul_smul]
    congr 1
    ring
  have htop : ∀ ν ∈ W.N T, InMN T M ((W.φA W.π₀) ^ K • W.φD T ν) := by
    intro ν hν
    obtain ⟨u, hu⟩ := h6
    obtain ⟨a, ha⟩ : ∃ a, K = M + a := ⟨K - M, by omega⟩
    have hMK : (PD.p - 1) * M ≤ (PD.p - 1) * K := Nat.mul_le_mul_left _ (by omega)
    obtain ⟨b', hb'⟩ : ∃ b', (PD.p - 1) * K = H + b' := ⟨(PD.p - 1) * K - H, by omega⟩
    refine ⟨((u : LetA O n) ^ K * W.π₀ ^ a * Formalism.MainNotions.LiftingTheory.qp W ^ b') •
      (Formalism.MainNotions.LiftingTheory.qp W ^ H • W.φD T ν), Submodule.smul_mem _ _ (qpow_φ_mem hA.2.1 hR h5T hν), ?_⟩
    rw [hu, smul_smul, smul_smul]
    congr 1
    rw [mul_pow, mul_pow, ← pow_mul, hb', show W.π₀ ^ K = W.π₀ ^ M * W.π₀ ^ a by rw [ha, pow_add]]
    simp only [Formalism.MainNotions.LiftingTheory.qp, pow_add]
    ring
  have hqpΔ : Formalism.MainNotions.LiftingTheory.qp W ∈ W.AΔ := W.AΔ.add_mem hR.1 (W.AΔ.natCast_mem _)
  have hrΔ : ∀ y, r y ∈ W.AΔ := by
    intro y
    obtain ⟨⟨a, ha⟩, -⟩ := (hrs y).1
    rw [ha]
    exact Subalgebra.sum_mem _ fun i _ => W.AΔ.mul_mem (W.AΔ.algebraMap_mem _) (W.AΔ.pow_mem hR.1 _)
  have hsΔ : ∀ y, s y ∈ W.AΔ := fun y => mem_AΔ_of_p_pow W hO (eY PD.p y) (by
    rw [hrs' y]; exact W.AΔ.mul_mem (W.AΔ.pow_mem (W.AΔ.natCast_mem _) _) (hrΔ y))
  have hzΔ : ∀ δ ∈ W.DelF, W.γD T δ z = z := by
    intro δ hδ
    rw [hz', map_sub, map_sum, map_smul]
    congr 1
    · rw [← W.φγ_comm, hDL.2 δ hδ]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [γD_smulA, hsΔ y δ hδ, ← W.φγ_comm, (hcc y).1.2 δ hδ]
  have huΔ : ∀ δ ∈ W.DelF, W.γD T δ (W.γ T z - z) = W.γ T z - z := by
    intro δ hδ
    rw [map_sub, hzΔ δ hδ]
    congr 1
    show W.γD T δ (W.γD T W.gam z) = W.γD T W.gam z
    rw [← W.γD_mul, mul_comm, W.γD_mul, hzΔ δ hδ]
  set Λ := (∏ i ∈ Finset.range kk, Formalism.MainNotions.LiftingTheory.pk W i) ^ k with hΛ
  set f2 := Formalism.MainNotions.LiftingTheory.qp W ^ H * W.φA Λ with hf2
  have hUf2 : UPi PD.p f2 := by
    refine UPi.mul (UPi.pow ?_ H) ?_
    · have h0 := UPi_qpow W h3 h6 0
      rw [pow_zero, AlgHom.one_apply] at h0
      exact h0
    · rw [hΛ, map_pow, map_prod]
      refine UPi.pow (UPi.prod _ _ fun i _ => ?_) k
      simp only [Formalism.MainNotions.LiftingTheory.pk, Formalism.MainNotions.LiftingTheory.qp, φ_pow_apply]
      exact UPi_qpow W h3 h6 (i + 1)
  have hΛΔ : Λ ∈ W.AΔ := W.AΔ.pow_mem (Subalgebra.prod_mem _ fun i _ => φpow_AΔ hqpΔ i) k
  have hf2Δ : f2 ∈ W.AΔ := W.AΔ.mul_mem (W.AΔ.pow_mem hqpΔ H) (φA_AΔ hΛΔ)
  have hf2z : f2 • z ∈ W.N T := by
    rw [hz', smul_sub, Finset.smul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun y _ => ?_)
    · rw [smul_comm f2 (((PD.p : ℕ) : O) ^ σ)]
      refine Submodule.smul_of_tower_mem _ _ ?_
      rw [hf2, mul_smul, ← φD_smulA]
      exact qpow_φ_mem hA.2.1 hR h5T hk
    · rw [smul_comm f2 (s y)]
      refine Submodule.smul_mem _ _ ?_
      rw [hf2, mul_smul, smul_comm (Formalism.MainNotions.LiftingTheory.qp W ^ H)]
      exact Submodule.smul_mem _ _ (qpow_φ_mem hA.2.1 hR h5T (hcc y).2)
  obtain ⟨⟨rb, bb, hbb, huniq, hbΔ⟩, -⟩ := hmod
  have hUM : UPi PD.p (W.π₀ ^ M) := (UPi_π₀ W h3).pow M
  have concl : ∀ (x : W.DD T) (f' : LetA O n) (J : ℕ), UPi PD.p f' → f' • x ∈ W.NΔ T →
      (∀ δ ∈ W.DelF, W.γD T δ x = x) → InMN T M (L ^ J • x) → InPM T M x := by
    rintro x f' J hf' hfx hxΔ ⟨Yt, hYt, hYe⟩
    have hYtΔ : ∀ δ ∈ W.DelF, W.γD T δ Yt = Yt := by
      intro δ hδ
      apply smul_cancel W T (isUnit_EE_of_UPi W hUM)
      have e1 := congrArg (W.γD T δ) hYe
      rw [γ_lA, hxΔ δ hδ, γD_smulA, (W.AΔ.pow_mem hR.1 M) δ hδ] at e1
      exact e1.symm.trans hYe
    obtain ⟨z', hz'N, hz'e⟩ := sat_basis W hO T bb hbb huniq hbΔ hUM hf' x hfx J Yt ⟨hYt, hYtΔ⟩ hYe
    exact ⟨z', hz'N, hz'e⟩

  have hmainZ : ∀ J, (∀ y ∈ Finset.range K, eY PD.p y ≤ J) → ∀ ν ∈ W.N T,
      W.φD T (L ^ J • w - ∑ y ∈ Finset.range K, L ^ (J - eY PD.p y) • (W.π₀ ^ y • cc y)) =
        (W.φA W.π₀) ^ K • W.φD T ν → InMN T M (L ^ J • z) := by
    intro J hJ ν hν hφ
    rw [hz', key_id σ J K (eY PD.p) hJ w cc r s hrs', hφ]
    exact ((htop ν hν).smul _).add (InMN.sum _ _ fun y _ => (ht y).smul _)
  have hmainU : ∀ J, (∀ y ∈ Finset.range K, eY PD.p y ≤ J) → ∀ ν ∈ W.N T,
      W.φD T (W.γ T (L ^ J • w - ∑ y ∈ Finset.range K, L ^ (J - eY PD.p y) • (W.π₀ ^ y • cc y)) -
        (L ^ J • w - ∑ y ∈ Finset.range K, L ^ (J - eY PD.p y) • (W.π₀ ^ y • cc y))) =
        (W.φA W.π₀) ^ K • W.φD T ν → InMN T M (L ^ J • (W.γ T z - z)) := by
    intro J hJ ν hν hφ
    have e1 : L ^ J • (W.γ T z - z) = W.γ T (L ^ J • z) - L ^ J • z := by rw [γ'_lA, smul_sub]
    have hγφ : ∀ x : W.DD T, W.γ T (W.φD T x) = W.φD T (W.γ T x) := fun x => (W.φγ_comm T W.gam x).symm
    have eA : ∀ x : W.DD T, W.γ T (L ^ σ • W.φD T x) - L ^ σ • W.φD T x = L ^ σ • W.φD T (W.γ T x - x) :=
      fun x => by rw [γ'_lA, hγφ, ← smul_sub, ← map_sub]
    have eS : ∀ (f : ℕ → W.DD T), W.γ T (∑ y ∈ Finset.range K, f y) - ∑ y ∈ Finset.range K, f y =
        ∑ y ∈ Finset.range K, (W.γ T (f y) - f y) := fun f => by
      rw [map_sum, Finset.sum_sub_distrib]
    have e2 : ∀ a b : W.DD T, W.γ T (a + b) - (a + b) = (W.γ T a - a) + (W.γ T b - b) := fun a b => by
      rw [map_add]; abel
    rw [e1, hz', key_id σ J K (eY PD.p) hJ w cc r s hrs', e2, eA, eS, hφ]
    exact ((htop ν hν).smul _).add (InMN.sum _ _ fun y _ => ((ht y).smul _).γsub hR)
  refine ⟨?_, ?_⟩
  · obtain ⟨ν, hν, -, hνe⟩ := hj
    have hJ : ∀ y ∈ Finset.range K, eY PD.p y ≤ j + eY PD.p K :=
      fun y hy => (heK y hy).trans (Nat.le_add_left _ _)
    have hs : ∀ y ∈ Finset.range K, j + (eY PD.p K - eY PD.p y) = j + eY PD.p K - eY PD.p y :=
      fun y hy => by have := heK y hy; omega
    have hγh : W.γ T (L ^ (j + eY PD.p K) • w -
          ∑ y ∈ Finset.range K, L ^ (j + eY PD.p K - eY PD.p y) • (W.π₀ ^ y • cc y)) -
        (L ^ (j + eY PD.p K) • w -
          ∑ y ∈ Finset.range K, L ^ (j + eY PD.p K - eY PD.p y) • (W.π₀ ^ y • cc y)) =
        ((PD.p : ℕ) : O) ^ j • (((PD.p : ℕ) : O) ^ eY PD.p K • (W.γ T w - w) -
          ∑ y ∈ Finset.range K, ((PD.p : ℕ) : O) ^ (eY PD.p K - eY PD.p y) •
            (W.γ T (W.π₀ ^ y • cc y) - W.π₀ ^ y • cc y)) := by
      rw [lin_id (W.γ T) γ'_lA, natCast_pow_smul_sub_sum_eq, p_power_smul_sub_sum]
      congr 1
      exact Finset.sum_congr rfl fun y hy => by rw [hs y hy]
    have hφ : W.φD T (W.γ T (L ^ (j + eY PD.p K) • w -
          ∑ y ∈ Finset.range K, L ^ (j + eY PD.p K - eY PD.p y) • (W.π₀ ^ y • cc y)) -
        (L ^ (j + eY PD.p K) • w -
          ∑ y ∈ Finset.range K, L ^ (j + eY PD.p K - eY PD.p y) • (W.π₀ ^ y • cc y))) =
        (W.φA W.π₀) ^ K • W.φD T ν := by
      rw [hγh, hνe, φD_smulA, map_pow]
    have hU := hmainU _ hJ ν hν hφ
    have hfu : (f2 * W.γA W.gam f2) • (W.γ T z - z) ∈ W.NΔ T := by
      refine ⟨?_, fun δ hδ => ?_⟩
      · rw [smul_sub]
        refine Submodule.sub_mem _ ?_ ?_
        · rw [mul_smul]
          refine Submodule.smul_mem _ _ ?_
          have : W.γA W.gam f2 • W.γ T z = W.γ T (f2 • z) := (γD_smulA W T W.gam f2 z).symm
          rw [this]
          exact W.N_Γ T _ _ hf2z
        · rw [mul_comm, mul_smul]
          exact Submodule.smul_mem _ _ hf2z
      · rw [γD_smulA, (W.AΔ.mul_mem hf2Δ (γA_AΔ hf2Δ W.gam)) δ hδ, huΔ δ hδ]
    have hu := concl (W.γ T z - z) _ _ (hUf2.mul (UPi_γA W.gam hUf2)) hfu huΔ hU
    obtain ⟨mm, ⟨hm, hφm⟩, -⟩ := c2 _ hu
    refine ⟨⟨(z, mm), (mem_Z1DΔ z mm).2 ⟨?_, hzΔ, inPM_Δ hR hm⟩⟩, rfl, inPN_iff.2 hm⟩
    rw [hg, hφm]
    rfl
  · rintro ⟨w', hw', hw'Δ, hw'e⟩ x hx1 hx2
    set hh := L ^ j • (L ^ eY PD.p K • w - ∑ y ∈ Finset.range K,
      L ^ (eY PD.p K - eY PD.p y) • (W.π₀ ^ y • cc y)) with hhdef
    have hγhh : W.γ T hh - hh = ((PD.p : ℕ) : O) ^ j • (((PD.p : ℕ) : O) ^ eY PD.p K • (W.γ T w - w) -
          ∑ y ∈ Finset.range K, ((PD.p : ℕ) : O) ^ (eY PD.p K - eY PD.p y) •
            (W.γ T (W.π₀ ^ y • cc y) - W.π₀ ^ y • cc y)) := by
      rw [hhdef, γ'_lA, ← smul_sub, lin_id (W.γ T) γ'_lA, natCast_pow_smul_sub_sum_eq]
    have hB : ∀ y, W.π₀ ^ y • cc y = W.π₀ • (W.π₀ ^ (y - 1) • cc y) := by
      intro y
      rcases y with _ | y
      · simp [hc0]
      · rw [smul_smul, ← pow_succ']
        simp
    have hh1 : InPN W T 1 hh := by
      refine ⟨L ^ j • (L ^ eY PD.p K • w' - ∑ y ∈ Finset.range K,
        L ^ (eY PD.p K - eY PD.p y) • (W.π₀ ^ (y - 1) • cc y)), ?_, ?_, ?_⟩
      · refine Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.smul_mem _ _ hw')
          (Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hcc y).2)))
      · intro δ hδ
        rw [γ_lA, map_sub, γ_lA, hw'Δ δ hδ, map_sum]
        congr 2
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [γ_lA, γD_smulA, (W.AΔ.pow_mem hR.1 _) δ hδ, (hcc y).1.2 δ hδ]
      · rw [hhdef, hw'e, pow_one, smul_comm W.π₀ (L ^ j)]
        congr 1
        rw [smul_sub, smul_comm W.π₀ (L ^ eY PD.p K), Finset.smul_sum]
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [smul_comm W.π₀, ← hB y]
    obtain ⟨E, ν, hν, -, hνe⟩ := hInv hA T hT K hh hh1 (by rw [hγhh]; exact hj)
    set J := E + (j + eY PD.p K) with hJdef
    have hJ : ∀ y ∈ Finset.range K, eY PD.p y ≤ J := fun y hy => (heK y hy).trans (by omega)
    have he : L ^ J • w - ∑ y ∈ Finset.range K, L ^ (J - eY PD.p y) • (W.π₀ ^ y • cc y) =
        ((PD.p : ℕ) : O) ^ E • hh := by
      rw [hhdef, lO_smul, p_power_smul_sub_sum, p_power_smul_sub_sum]
      have hs : ∀ y ∈ Finset.range K, E + (j + (eY PD.p K - eY PD.p y)) = J - eY PD.p y := fun y hy => by
        have := heK y hy; omega
      congr 1
      exact (Finset.sum_congr rfl fun y hy => by rw [hs y hy]).symm
    have hZ := hmainZ J hJ ν hν (by rw [he, hνe, φD_smulA, map_pow])
    have hf2zΔ : f2 • z ∈ W.NΔ T :=
      ⟨hf2z, fun δ hδ => by rw [γD_smulA, hf2Δ δ hδ, hzΔ δ hδ]⟩
    have hzM := concl z f2 J hUf2 hf2zΔ hzΔ hZ
    obtain ⟨mm, ⟨hm, hφm⟩, -⟩ := c2 z hzM
    have hx2' : (x : W.DD T × W.DD T).2 = W.γD T W.gamK mm - mm := by
      refine inPM_inj hR c1 c2 (inPN_iff.1 hx2) (inPM_sub (inPM_γK hR hg hm) hm) ?_
      rw [← coc_of x, hx1, ← hφm, map_sub, map_sub, W.φγ_comm]
      abel
    exact ((h2aK hA.2.1 hA.2.2).2 x).2 ⟨mm, inPM_Δ hR hm, Prod.ext (hx1.trans hφm.symm) hx2'⟩
end Formalism.MainNotions.CrystallineLiftingInputs.Tools
