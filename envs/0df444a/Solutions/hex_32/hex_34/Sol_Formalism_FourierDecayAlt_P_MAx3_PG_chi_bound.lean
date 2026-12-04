-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.PG.chi_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:04:00.140399+00:00
-- url     : https://prove2.me/submissions/e5779515-9725-49fc-8218-41306a56aad7

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_b7.hex_f8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_pos
import Theorems.hex_78.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_normal_form_two_bounded
import Theorems.hex_61.hex_81.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_Dabs_sq
import Theorems.hex_06.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_list_sq_le
import Theorems.hex_3c.hex_ba.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_list_sum_nonneg
import Theorems.hex_6c.hex_ae.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_flat_le
import Theorems.hex_3a.hex_e6.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_chi_expand
import Theorems.hex_d0.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_sum
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_86.hex_aa.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Good_sum
import Theorems.hex_3b.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_sum
import Theorems.hex_18.hex_4b.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_sum
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_5d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_sum
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_ba.hex_74.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sum
import Theorems.hex_b6.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sum
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_89.Thm_Formalism_FourierDecayAlt_P_cutoff_bound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.PG
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx3.G
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.PG
theorem _root_.solution (j : M.Ty P → SmQ P.r P.TT) (c : LE.Cut) (ε : ℝ) (hε : 0 < ε) {N : ℕ} {x : A P (DQ P)}
    (hx : x ∈ NormalFormTwo L (I4.SB L) N N) :
    ∃ (C : ℝ) (T : List (List (A P (DQ P)) × M.Ty P)), 0 ≤ C ∧ (∀ t ∈ T, t.1.length = N ∧ ∀ h ∈ t.1, h ∈ plusHats L) ∧
      ∀ π q, Wq P q ^ N * ‖evQ P (actA P x (chiJ P j c ε) π) q‖ ^ 2 ≤
        C * (T.map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖ ^ 2).sum := by
  obtain ⟨K, cc, hcc, hexp⟩ := chi_expand hTTp hL hLaw j c ε hx
  have hB : ∀ p, I4.NFB L j N N (cc p) := fun p => I4.normal_form_two_bounded hTTp hL hLaw j (hcc p)
  choose Cp Tp hCp hTp hbp using hB
  have hχ : ∀ p : ℕ, ∃ C : ℝ, ∀ ε x : ℝ, 0 < ε → 0 < x →
      |LE.ld p (c.sc ε 1) x| ≤ C ∧ (x < ε / 2 → LE.ld p (c.sc ε 1) x = 0) ∧
        (ε < x → LE.ld p (c.sc ε 1) x = if p = 0 then 1 else 0) :=
    fun p => Formalism.FourierDecayAlt.P.cutoff_bound c 1 p le_rfl
  choose Cχ hCχ using hχ
  set T := (List.range (K + 1)).flatMap Tp with hT
  set C := (2 / ε) ^ N * ((K + 1 : ℕ) : ℝ) * ∑ p ∈ Finset.range (K + 1), (|Cχ p| * Cp p) ^ 2 * (Tp p).length
  have hC : 0 ≤ C := by positivity
  refine ⟨C, T, hC, fun t ht => ?_, fun π q => ?_⟩
  · obtain ⟨p, _, ht⟩ := List.mem_flatMap.1 ht; exact hTp p t ht
  set S := (T.map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖ ^ 2).sum
  have hS : 0 ≤ S := list_sum_nonneg _ _ fun t => sq_nonneg _
  have hG := Gq_pos P q
  by_cases hq : Gq P q < ε / 2
  · have h0 : evQ P (actA P x (chiJ P j c ε) π) q = 0 := by
      rw [hexp]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [show LE.ld p (chi c ε) (Gq P q) = 0 from (hCχ p ε (Gq P q) hε hG).2.1 hq]
      simp
    rw [h0, norm_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact mul_nonneg hC hS
  · push Not at hq
    set X := evQ P (actA P x (chiJ P j c ε) π) q
    set S1 : ℕ → ℝ := fun p => ((Tp p).map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖).sum
    set S2 : ℕ → ℝ := fun p => ((Tp p).map fun t => ‖evQ P (actA P t.1.prod j t.2) q‖ ^ 2).sum
    have hDq := I4.Dabs_pos hTTp.le q

    have hX : ‖X‖ * I4.Dabs q ^ N ≤ ∑ p ∈ Finset.range (K + 1), |Cχ p| * Cp p * S1 p := by
      rw [show X = _ from hexp π q]
      calc ‖∑ p ∈ Finset.range (K + 1), ((LE.ld p (chi c ε) (Gq P q) : ℝ) : ℂ) * evQ P (actA P (cc p) j π) q‖ *
            I4.Dabs q ^ N ≤ (∑ p ∈ Finset.range (K + 1),
              ‖((LE.ld p (chi c ε) (Gq P q) : ℝ) : ℂ) * evQ P (actA P (cc p) j π) q‖) * I4.Dabs q ^ N :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hDq.le _)
        _ = ∑ p ∈ Finset.range (K + 1), |LE.ld p (chi c ε) (Gq P q)| *
              (‖evQ P (actA P (cc p) j π) q‖ * I4.Dabs q ^ N) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ ∑ p ∈ Finset.range (K + 1), |Cχ p| * Cp p * S1 p := Finset.sum_le_sum fun p _ => by
            have h1 := (hCχ p ε (Gq P q) hε hG).1
            have h2 := hbp p π q
            have h3 : |LE.ld p (chi c ε) (Gq P q)| ≤ |Cχ p| := h1.trans (le_abs_self _)
            calc |LE.ld p (chi c ε) (Gq P q)| * (‖evQ P (actA P (cc p) j π) q‖ * I4.Dabs q ^ N)
                ≤ |Cχ p| * (Cp p * S1 p) := mul_le_mul h3 h2 (by positivity) (abs_nonneg _)
              _ = _ := by ring
    have hW : Wq P q ^ N = (I4.Dabs q ^ N) ^ 2 / Gq P q ^ N := by
      rw [← pow_mul, mul_comm N 2, pow_mul, I4.Dabs_sq hTTp.le, mul_pow]
      field_simp
    have hGN : 1 / Gq P q ^ N ≤ (2 / ε) ^ N := by
      rw [one_div, ← inv_pow]
      exact pow_le_pow_left₀ (by positivity) (by rw [inv_le_comm₀ hG (by positivity), inv_div]; linarith) N
    have hsq : (∑ p ∈ Finset.range (K + 1), |Cχ p| * Cp p * S1 p) ^ 2 ≤
        ((K + 1 : ℕ) : ℝ) * ∑ p ∈ Finset.range (K + 1), (|Cχ p| * Cp p) ^ 2 * (Tp p).length * S := by
      have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.range (K + 1)) (f := fun p => |Cχ p| * Cp p * S1 p)
      rw [Finset.card_range] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp => ?_) (by positivity))
      have h2 : S1 p ^ 2 ≤ (Tp p).length * S2 p := list_sq_le _ _
      have h3 : S2 p ≤ S := flat_le (List.range (K + 1)) Tp _ (fun t => sq_nonneg _) p
        (List.mem_range.2 (Finset.mem_range.1 hp))
      calc (|Cχ p| * Cp p * S1 p) ^ 2 = (|Cχ p| * Cp p) ^ 2 * S1 p ^ 2 := by ring
        _ ≤ (|Cχ p| * Cp p) ^ 2 * ((Tp p).length * S) := by
            apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
            exact h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
        _ = _ := by ring
    have hXD : (‖X‖ * I4.Dabs q ^ N) ^ 2 ≤ (∑ p ∈ Finset.range (K + 1), |Cχ p| * Cp p * S1 p) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hX 2
    calc Wq P q ^ N * ‖X‖ ^ 2 = (‖X‖ * I4.Dabs q ^ N) ^ 2 * (1 / Gq P q ^ N) := by rw [hW]; field_simp
      _ ≤ (∑ p ∈ Finset.range (K + 1), |Cχ p| * Cp p * S1 p) ^ 2 * (2 / ε) ^ N :=
          mul_le_mul hXD hGN (by positivity) (by positivity)
      _ ≤ ((K + 1 : ℕ) : ℝ) * (∑ p ∈ Finset.range (K + 1), (|Cχ p| * Cp p) ^ 2 * (Tp p).length * S) * (2 / ε) ^ N :=
          mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = C * S := by
          simp only [C]
          rw [← Finset.sum_mul]; ring
end Formalism.FourierDecayAlt.P.MAx3.PG
