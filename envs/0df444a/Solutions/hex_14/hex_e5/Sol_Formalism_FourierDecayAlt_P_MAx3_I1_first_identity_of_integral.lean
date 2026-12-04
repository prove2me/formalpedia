-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I1.first_identity_of_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:46:05.490424+00:00
-- url     : https://prove2.me/submissions/d0d9eeb9-5e67-4063-b8b0-84ea44faa36d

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
import Theorems.hex_69.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_polynomial_rate_constant
import Theorems.hex_47.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_prod_expand
import Theorems.hex_ac.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_coeff_of_grid
import Theorems.hex_1a.hex_89.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_actA_lin
import Theorems.hex_5e.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_mono_real
import Theorems.hex_13.hex_d0.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_eval_ex
import Theorems.hex_b2.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx3_I1_degreeOf_sum_ex
import Theorems.hex_a3.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_const_mul
import Theorems.hex_b0.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_smul
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_94.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_smul
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I1
open Finset Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd MeasureTheory ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.I1
theorem _root_.solution (h : IntHyp) : EnergyPolynomialInPoints := by
  intro P l L j lam α β Lb c Ntot hH ε hε N hN
  have hH' := hH
  obtain ⟨⟨hOK, hl1, hlk, hL, -, -, hαβ, -⟩, -, -, -, -, -, hLb, -, -⟩ := hH'
  have hk : 1 ≤ P.k := le_trans hl1 hlk
  obtain ⟨K, hK⟩ := polynomial_rate_constant P (DQ P) hk l
  obtain ⟨n, hn⟩ : ∃ n, n = P.k + 2 * P.r + 1 := ⟨_, rfl⟩
  rw [← hn] at hK
  have hexp : ∀ Y : Fin N → ℝ, prodC P l Y = ∑ κ : Fin N → Fin (n + 1), mono κ Y • Kp n K κ :=
    fun Y => prod_expand n _ K hK N Y
  set f : (Fin N → Fin (n + 1)) → M.Ty P → Qp P.r P.TT → ℂ := fun κ π q =>
    evQ P (actA P (Kp n K κ) (chiJ P j c ε) π) q * conj (evQ P (chiJ P j c ε π) q) with hf
  have hF : ∀ (Y : Fin N → ℝ) π q, evQ P (actA P (prodC P l Y) (chiJ P j c ε) π) q * conj (evQ P (chiJ P j c ε π) q) =
      ∑ κ, mono κ Y * f κ π q := by
    intro Y π q
    rw [hexp, actA_lin, Finset.sum_mul]
    exact Finset.sum_congr rfl fun κ _ => by rw [mul_assoc]

  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep : 0 < Lb / ((n : ℝ) + 1) := div_pos (by linarith) hn1
  set t : Fin N → Fin (n + 1) → ℝ := fun a m =>
    α + (β - α) / 3 + 2 * ((N - 1 - (a : ℕ) : ℕ) : ℝ) * Lb + (m : ℝ) * (Lb / ((n : ℝ) + 1)) with ht_def
  have ht : ∀ a, Function.Injective (t a) := by
    intro a m m' hmm
    simp only [t] at hmm
    have : ((m : ℕ) : ℝ) = ((m' : ℕ) : ℝ) := by
      have := mul_right_cancel₀ hstep.ne' (add_left_cancel hmm)
      exact_mod_cast this
    exact Fin.ext (by exact_mod_cast this)
  have hbox : ∀ (m : Fin N → Fin (n + 1)) (a : Fin N),
      gp t m a ∈ (sysQ P l L j lam α β Lb c Ntot).box (N - 1 - (a : ℕ)) := by
    intro m a
    simp only [gp, t, LE.Sys.box, sysQ, Set.mem_Icc]
    have h0 : 0 ≤ ((m a : ℕ) : ℝ) * (Lb / ((n : ℝ) + 1)) := mul_nonneg (Nat.cast_nonneg _) hstep.le
    have h1 : ((m a : ℕ) : ℝ) * (Lb / ((n : ℝ) + 1)) ≤ Lb := by
      have hm : ((m a : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (m a).2
      calc ((m a : ℕ) : ℝ) * (Lb / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 1) * (Lb / ((n : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) hstep.le
        _ = Lb := by field_simp
    constructor <;> linarith

  have hint : ∀ κ π, Integrable (f κ π) (mu0 P.r P.TT) := by
    intro κ π
    have hc := coeff_of_grid t ht (fun κ => f κ π) κ
    rw [hc]
    refine integrable_finset_sum' _ fun m _ => ?_
    have hI := h P l L j lam α β Lb c Ntot hH ε hε N hN (gp t m) (hbox m) π
    have e : (∑ κ' : Fin N → Fin (n + 1), mono κ' (gp t m) • f κ' π) =
        fun q => evQ P (actA P (prodC P l (gp t m)) (chiJ P j c ε) π) q * conj (evQ P (chiJ P j c ε π) q) := by
      funext q; rw [hF]; simp [Finset.sum_apply]
    rw [e]
    exact hI.smul (Wt t κ m)

  refine ⟨∑ κ : Fin N → Fin (n + 1), MvPolynomial.monomial (ex κ) (∑ π, ∫ q, f κ π q ∂mu0 P.r P.TT).re,
    fun a => hn ▸ degreeOf_sum_ex _ a, fun sg Y _ => ?_⟩
  show cutoffEnergyForm P l j c ε (List.ofFn fun a => (sg a, Y a)) = _
  have hprod : ((List.ofFn fun a => (sg a, Y a)).reverse.map fun x =>
      C0 (startM P (DQ P) l).QQ (sites P (DQ P)) (x.2 : ℂ)).prod = prodC P l Y := by
    simp [prodC, List.map_reverse, List.map_ofFn, Function.comp_def]
  unfold cutoffEnergyForm ipA ip0
  rw [hprod, map_sum]
  simp_rw [eval_ex]
  have hI : ∀ π, ∫ q, ((actA P (prodC P l Y) (chiJ P j c ε) π : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q *
      conj (((chiJ P j c ε π : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q) ∂mu0 P.r P.TT =
      ∑ κ, mono κ Y * ∫ q, f κ π q ∂mu0 P.r P.TT := by
    intro π
    have : (fun q => ((actA P (prodC P l Y) (chiJ P j c ε) π : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q *
        conj (((chiJ P j c ε π : SmQ P.r P.TT) : Qp P.r P.TT → ℂ) q)) = fun q => ∑ κ, mono κ Y * f κ π q :=
      funext fun q => hF Y π q
    rw [this, integral_finset_sum _ (fun κ _ => (hint κ π).const_mul _)]
    exact Finset.sum_congr rfl fun κ _ => integral_const_mul _ _
  simp_rw [hI]
  rw [Finset.sum_comm, Complex.re_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← Finset.mul_sum, mono_real, Complex.re_ofReal_mul, mul_comm]
end Formalism.FourierDecayAlt.P.MAx3.I1
