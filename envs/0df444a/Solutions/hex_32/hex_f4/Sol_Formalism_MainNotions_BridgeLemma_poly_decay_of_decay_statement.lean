-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.poly_decay_of_decay_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:27:57.855575+00:00
-- url     : https://prove2.me/submissions/b5bf19ee-bdd6-4fa2-9ec7-cb7632071597

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_af.hex_b2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_TraceConjMulEqHilbertSchmidt
import Theorems.hex_16.hex_fb.Thm_Formalism_MainNotions_BridgeLemma_hermitian_of_mem_p
import Theorems.hex_ad.hex_d7.Thm_Formalism_MainNotions_BridgeLemma_orth_proj_fix
import Theorems.hex_1c.hex_b9.Thm_Formalism_MainNotions_BridgeLemma_hilbert_schmidt_polar_bound
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_14.hex_59.Thm_Formalism_HermitianLatticeCounting_Final_S7_coeffLeOp
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self
import Theorems.hex_d9.hex_fe.Thm_Formalism_REAL_polar_decomposition_holds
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
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexOrder
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h1 : DiscreteSeriesDecayBound D) :
    ∀ (n : ℕ) (ε : Fin n → Bool) (lam : Fin n → ℝ), Formalism.QuantumDeterminants.IsHCParam lam →
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)), IsDS ε lam σ →
      ∀ E : H →L[ℂ] H, IsOrthProjOnto E (lowKSub ε lam σ) →
      ∀ h : ℝ, Formalism.QuantumDeterminants.GapAtLeast ε lam h →
        120 * (n : ℝ) * ((min (pOf ε) (qOf ε) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ h → 1 ≤ min (pOf ε) (qOf ε) →
      ∀ w : H, IsLowUnit ε lam σ w → ∀ g ∈ UJset ε,
        ‖⟪w, σ g w⟫_ℂ‖ ≤
          Real.sqrt n ^ (h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ)))) *
            Real.exp (h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))) /
              Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))) *
            Real.sqrt (Formalism.REAL.hs g) ^ (-(h / (8 * Real.sqrt (2 * ((min (pOf ε) (qOf ε) : ℕ) : ℝ))))) := by
  intro n ε lam hlam H _ _ _ σ hσ E hE h hgap hth hq w hw g hg
  obtain ⟨k, X, hk, hX, rfl⟩ := (Formalism.REAL.polar_decomposition_holds n ε).1 g hg
  have hh : 0 ≤ h := le_trans (by positivity) hth
  set q0 : ℝ := ((min (pOf ε) (qOf ε) : ℕ) : ℝ) with hq0
  have hq0' : (1 : ℝ) ≤ q0 := by rw [hq0]; exact_mod_cast hq
  set s : ℝ := Real.sqrt (2 * q0) with hs
  have hspos : 0 < s := Real.sqrt_pos.2 (by linarith)
  set a : ℝ := h / (8 * s) with ha
  have ha0 : 0 ≤ a := by positivity
  set t : ℝ := Real.sqrt (Formalism.REAL.hs X) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hsX : Formalism.REAL.hs X = t ^ 2 := by
    rw [ht, Real.sq_sqrt]; unfold Formalism.REAL.hs; positivity

  have c1 := Formalism.HermitianLatticeCounting.Final.S7.coeffLeOp H E (σ (k * NormedSpace.exp X)) w hE.2.1 (orth_proj_fix hE hw.2) hw.1
  have c2 := h1 n ε lam hlam H σ hσ E hE h hgap hth k X hk hX
  have c3 : ‖⟪w, σ (k * NormedSpace.exp X) w⟫_ℂ‖ ≤ decBound (min (pOf ε) (qOf ε)) h X := le_trans c1 c2
  refine le_trans c3 ?_

  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    have : pOf ε = 0 := by unfold pOf; simp
    omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have g1 := hilbert_schmidt_polar_bound k X hk.1 (hermitian_of_mem_p ε X hX).1
  have g2 : Real.sqrt (Formalism.REAL.hs (k * NormedSpace.exp X)) ≤ Real.sqrt n * Real.exp t := by
    rw [← Real.sqrt_sq (Real.exp_pos t).le, ← Real.sqrt_mul hnR.le]
    exact Real.sqrt_le_sqrt g1
  have g3 : 0 < Real.sqrt (Formalism.REAL.hs (k * NormedSpace.exp X)) := by
    apply Real.sqrt_pos.2
    have hnn : 0 ≤ Formalism.REAL.hs (k * NormedSpace.exp X) := by unfold Formalism.REAL.hs; positivity
    rcases hnn.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hz : k * NormedSpace.exp X = 0 := by
        ext i j
        unfold Formalism.REAL.hs at heq
        have e1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by positivity))).1
          heq.symm i (Finset.mem_univ _)
        have e2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 e1 j (Finset.mem_univ _)
        simpa using e2
      have hJ : Formalism.REAL.Jm ε = 0 := by
        have : Formalism.REAL.inUJ ε (k * NormedSpace.exp X) := hg
        unfold Formalism.REAL.inUJ at this
        rw [hz] at this
        simpa using this.symm
      have h11 := Formalism.REAL.Jm_mul_self ε
      rw [hJ, Matrix.mul_zero] at h11
      have := congrFun (congrFun h11 ⟨0, hn⟩) ⟨0, hn⟩
      simp at this
  have g4 : (Real.sqrt n * Real.exp t) ^ (-a) ≤ Real.sqrt (Formalism.REAL.hs (k * NormedSpace.exp X)) ^ (-a) :=
    Real.rpow_le_rpow_of_nonpos g3 g2 (by linarith)
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnR
  have g5 : Real.sqrt n ^ a * Real.exp (a / s) * (Real.sqrt n * Real.exp t) ^ (-a) = Real.exp (a / s - a * t) := by
    rw [Real.mul_rpow hsn.le (Real.exp_pos t).le, Real.rpow_neg hsn.le, ← Real.exp_mul, Real.exp_sub,
      show t * -a = -(a * t) by ring, Real.exp_neg]
    have : Real.sqrt n ^ a ≠ 0 := (Real.rpow_pos_of_pos hsn a).ne'
    field_simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left g4 (by positivity))
  rw [g5]
  unfold decBound
  apply Real.exp_le_exp.2
  rw [hsX, Real.sqrt_sq ht0, ← hq0, ← hs]
  have hc : 0 ≤ h / 8 := by positivity
  have ea : a = h / 8 / s := by rw [ha]; field_simp
  have m1 : a * t - a / s ≤ h / 8 * (t / s) := by
    have : h / 8 * (t / s) = a * t := by rw [ea]; field_simp
    rw [this]
    have : 0 ≤ a / s := by positivity
    linarith
  have m2 : a * t - a / s ≤ h / 8 * t ^ 2 := by
    have e1 : a * t - a / s = h / 8 * (t / s - 1 / s ^ 2) := by rw [ea]; field_simp
    rw [e1]
    apply mul_le_mul_of_nonneg_left _ hc
    have : 0 ≤ (t - 1 / (2 * s)) ^ 2 + 3 / (4 * s ^ 2) := by positivity
    have e2 : (t - 1 / (2 * s)) ^ 2 + 3 / (4 * s ^ 2) = t ^ 2 - t / s + 1 / s ^ 2 := by field_simp; ring
    linarith
  have m3 : a * t - a / s ≤ h / 8 * min (t ^ 2) (t / s) := by
    rcases min_cases (t ^ 2) (t / s) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    · exact m2
    · exact m1
  linarith
end Formalism.MainNotions.BridgeLemma
