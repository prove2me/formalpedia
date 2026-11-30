-- Prove2me | solution 1 for GlobalTheory.NL.WDiv.lev_dense_van
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:41.094054+00:00
-- url     : https://prove2.me/submissions/fa76f035-dca4-40ca-9898-d5cbaa254722

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_44.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ProdPrimePowDvd
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_e4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachWeierstrassTestAndDensity
import Theorems.hex_0e.hex_d6.Thm_P2M_GlobalTheory_NL_WDiv_ev_C__d5d747014620
import Theorems.hex_bd.hex_f3.Thm_GlobalTheory_NL_WDiv_dense
import Theorems.hex_00.hex_2e.Thm_GlobalTheory_NL_WDiv_lev_eq
import Theorems.hex_42.hex_f9.Thm_GlobalTheory_NL_WDiv_ev_X
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_dd.hex_d6.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_C
import Theorems.hex_2a.hex_94.Thm_GlobalTheory_BoundedPowerSeriesDisc_evalBounded_X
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
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_C
attribute [local simp] GlobalTheory.BoundedPowerSeriesDisc.evalBounded_X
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.WDiv
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    (W : LocWach PD LL O v n)
variable [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [IsFractionRing O LL]
omit [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
namespace GlobalTheory.NL.WDiv
theorem _root_.solution {j : ℕ}
    (hint : ∀ ζ : LL, IsPrimitiveRoot ζ (PD.p ^ j) → ∃ μ : O, algebraMap O LL μ = ζ)
    (i : ZMod n) (ζ : LL) (h : IsPrimitiveRoot ζ (PD.p ^ j))
    (f : PowerSeries LL) (m : ℕ) : ∃ (a : LetA O n) (c : LL), c ≠ 0 ∧
      PowerSeries.X ^ m ∣ c • W.lev i ζ a - f ∧
      ∀ i' ζ', IsPrimitiveRoot ζ' (PD.p ^ j) → (i', ζ') ≠ (i, ζ) → a ∈ van W i' ζ' m := by
  classical
  have hpos : 0 < PD.p ^ j := pow_pos PD.hp.pos _
  have hi := IsFractionRing.injective O LL
  obtain ⟨μ, rfl⟩ := hint ζ h
  obtain ⟨w, hw, hev⟩ := ev_X W i μ hpos h
  set P : PowerSeries O := ∏ ν ∈ (primitiveRoots (PD.p ^ j) O).erase μ,
    (PowerSeries.X - PowerSeries.C (ν - 1)) ^ m with hP
  have hu : IsUnit (ev W i (algebraMap O LL μ) P) := by
    rw [hP, map_prod]
    refine IsUnit.prod_iff.2 fun ν hν => ?_
    rw [map_pow, map_sub, hev, ev_C']
    refine IsUnit.pow _ ?_
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : algebraMap O LL μ ≠ algebraMap O LL ν := fun e => (Finset.ne_of_mem_erase hν) (hi e).symm
    simpa [sub_eq_zero] using this
  obtain ⟨u, hu'⟩ := hu.exists_right_inv
  obtain ⟨a, c, hc, hd⟩ := dense _ _ hw hev m (u * f)
  refine ⟨Pi.single i (a * P), c, hc, ?_, fun i' ζ' h' hne => ?_⟩
  · rw [lev_eq, Pi.single_eq_same, map_mul]
    convert hd.mul_left (ev W i (algebraMap O LL μ) P) using 1
    rw [mul_sub, ← mul_assoc, hu', one_mul, mul_smul_comm, mul_comm]
  · refine Ideal.mem_comap.2 (Ideal.mem_span_singleton.2 ?_)
    rw [lev_eq]
    by_cases hii : i' = i
    · subst hii
      obtain ⟨ν, rfl⟩ := hint ζ' h'
      obtain ⟨w', -, hev'⟩ := ev_X W i' ν hpos h'
      rw [Pi.single_eq_same, map_mul]
      refine Dvd.dvd.mul_left ?_ _
      have hν : ν ∈ (primitiveRoots (PD.p ^ j) O).erase μ :=
        Finset.mem_erase.2 ⟨fun e => hne (by rw [e]),
          (mem_primitiveRoots hpos).2 (h'.of_map_of_injective hi)⟩
      refine Dvd.dvd.trans ?_ (map_dvd _ (Finset.dvd_prod_of_mem
        (fun ν => (PowerSeries.X - PowerSeries.C (ν - 1)) ^ m) hν))
      rw [map_pow, map_sub, hev', ev_C', add_sub_cancel_left]
      exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _
    · rw [Pi.single_eq_of_ne hii, map_zero]
      exact dvd_zero _
end GlobalTheory.NL.WDiv
