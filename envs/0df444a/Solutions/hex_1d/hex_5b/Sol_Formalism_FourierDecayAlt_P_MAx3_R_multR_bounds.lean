-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.multR_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:10:50.058475+00:00
-- url     : https://prove2.me/submissions/fb4670ce-d18e-49df-bae6-a6f705b6f01c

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
import Theorems.hex_a5.hex_1f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_pow_le_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (ρm Iw : ℝ) (hI : 6 ≤ Iw) : ∀ (v : List (Letter ℂ S)) (e : Ix S),
    (∀ b ∈ v, Iw / 3 ≤ |b.pt.re + ρm + 1|) → (v.length : ℝ) ≤ Iw →
    0 < multR v ρm e ∧ multR v ρm e ≤ Real.exp 3
  | [], e, _, _ => by simp [multR]
  | b :: v, e, h, hlen => by
    have hb := h b List.mem_cons_self
    have hlen' : (v.length : ℝ) ≤ Iw := by simp at hlen; linarith
    have hI0 : 0 < Iw := by linarith
    have hd : 0 < |b.pt.re + ρm + 1| := by linarith
    have hfac : |sgR (e b.intersection_update_fsHerm_neg_one) / (b.pt.re + ρm + 1)| ≤ 3 / Iw := by
      rw [abs_div]
      have : |sgR (e b.intersection_update_fsHerm_neg_one)| = 1 := by unfold sgR; split_ifs <;> simp
      rw [this, div_le_div_iff₀ hd hI0]; linarith
    have h3 : 3 / Iw ≤ 1 / 2 := by rw [div_le_div_iff₀ hI0 (by norm_num)]; linarith
    rw [abs_le] at hfac

    have key : ∀ (u : List (Letter ℂ S)), (∀ c ∈ u, Iw / 3 ≤ |c.pt.re + ρm + 1|) →
        0 < multR u ρm e ∧ multR u ρm e ≤ (1 + 3 / Iw) ^ u.length := by
      intro u
      induction u with
      | nil => intro _; simp [multR]
      | cons c u ih =>
        intro hu
        have hc := hu c List.mem_cons_self
        obtain ⟨i1, i2⟩ := ih fun d hd => hu d (List.mem_cons_of_mem _ hd)
        have hdc : 0 < |c.pt.re + ρm + 1| := by linarith
        have hfc : |sgR (e c.intersection_update_fsHerm_neg_one) / (c.pt.re + ρm + 1)| ≤ 3 / Iw := by
          rw [abs_div]
          have : |sgR (e c.intersection_update_fsHerm_neg_one)| = 1 := by unfold sgR; split_ifs <;> simp
          rw [this, div_le_div_iff₀ hdc hI0]; linarith
        rw [abs_le] at hfc
        simp only [multR, List.map_cons, List.prod_cons, List.length_cons] at i1 i2 ⊢
        constructor
        · exact mul_pos (by linarith [hfc.1]) i1
        · rw [pow_succ']
          exact mul_le_mul (by linarith [hfc.2]) i2 i1.le (by positivity)
    obtain ⟨k1, k2⟩ := key (b :: v) h
    refine ⟨k1, k2.trans ?_⟩
    exact pow_le_exp 3 _ Iw hI0 (by norm_num) hlen
end Formalism.FourierDecayAlt.P.MAx3.R
