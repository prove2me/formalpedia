-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.coefficient_le_decay_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:56:41.205811+00:00
-- url     : https://prove2.me/submissions/9c823354-edd8-4d6b-8f85-b9adad2ca80e

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_8d.hex_a6.Thm_Formalism_MainNotions_BridgeLemma_cartan_distance_nonneg
import Theorems.hex_ab.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_decay_bound_notation_eq
import Theorems.hex_d1.hex_80.Thm_Formalism_MainNotions_BridgeLemma_decay_exponent_monotone
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
attribute [local simp] Formalism.H.dualEquiv_apply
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



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n : ℕ} {ε : Fin n → Bool} {lam : Fin n → ℝ}
    (hlam : Formalism.QuantumDeterminants.IsHCParam lam) {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hDS : IsDS ε lam σ) {E : H →L[ℂ] H}
    (hE : IsOrthProjOnto E (lowKSub ε lam σ)) {w : H} (hw : IsLowUnit ε lam σ w) {h : ℝ}
    (hgap : Formalism.QuantumDeterminants.GapAtLeast ε lam h)
    (hthr : 120 * (n : ℝ) * ((min (pOf ε) (qOf ε) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h) (g : Formalism.REAL.UJ ε) :
    ‖coefOn σ w w g‖ ≤ Real.exp (-(Formalism.HermitianLatticeCounting.S7.decExp h (min (pOf ε) (qOf ε)) (cartanDistance ε g))) := by
  have hh : 0 ≤ h := le_trans (by positivity) hthr
  by_cases hne : {t | ∃ k Y : Matrix (Fin n) (Fin n) ℂ, k ∈ Formalism.REAL.Kset ε ∧ Formalism.REAL.inP ε Y ∧
      umat g = k * NormedSpace.exp Y ∧ t = Real.sqrt (Formalism.REAL.hs Y)}.Nonempty
  · obtain ⟨t, k, Y, hk, hY, hg, rfl⟩ := hne
    have hEw : E w = w := by
      have hwr : w ∈ LinearMap.range (E : H →ₗ[ℂ] H) := by rw [hE.2.2]; exact hw.2
      obtain ⟨u, hu⟩ := hwr
      have hu' : E u = w := hu
      rw [← hu']
      exact congrArg (fun T : H →L[ℂ] H => T u) hE.1
    have h1 : coefOn σ w w g = ⟪w, (E.comp ((σ (k * NormedSpace.exp Y)).comp E)) w⟫_ℂ := by
      unfold coefOn
      rw [hg]
      simp only [ContinuousLinearMap.comp_apply]
      rw [← hE.2.1, hEw]
    have h2 : ‖coefOn σ w w g‖ ≤ decBound (min (pOf ε) (qOf ε)) h Y := by
      rw [h1]
      refine le_trans (norm_inner_le_norm _ _) ?_
      refine le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)) ?_
      rw [hw.1, one_mul, mul_one]
      exact hdec n ε lam hlam H σ hDS E hE h hgap hthr k Y hk hY
    rw [decay_bound_notation_eq] at h2
    refine le_trans h2 (Real.exp_le_exp.2 (neg_le_neg ?_))
    refine decay_exponent_monotone hh _ (cartan_distance_nonneg ε g) ?_
    refine csInf_le ⟨0, ?_⟩ ⟨k, Y, hk, hY, hg, rfl⟩
    rintro t ⟨_, Y', -, -, -, rfl⟩
    exact Real.sqrt_nonneg _
  · have h0 : cartanDistance ε g = 0 := by
      unfold cartanDistance
      rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sInf_empty]
    have h1 : Formalism.HermitianLatticeCounting.S7.decExp h (min (pOf ε) (qOf ε)) 0 = 0 := by
      unfold Formalism.HermitianLatticeCounting.S7.decExp
      simp
    rw [h0, h1, neg_zero, Real.exp_zero]
    unfold coefOn
    refine le_trans (norm_inner_le_norm _ _) ?_
    rw [hDS.2.2.1.2.1 _ g.2 w, hw.1, one_mul]
end Formalism.MainNotions.BridgeLemma
