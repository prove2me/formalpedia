-- Prove2me | solution 1 for GlobalTheory.NormSum.Term.term_bound
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:16:21.22712+00:00
-- url     : https://prove2.me/submissions/0cff4425-a698-496f-804a-ef970dfc5127

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Theorems.hex_30.hex_cb.Thm_GlobalTheory_NormSum_Term_Bd_coe
import Theorems.hex_38.hex_69.Thm_GlobalTheory_NormSum_Term_Bd_mul
import Theorems.hex_83.hex_dc.Thm_GlobalTheory_NormSum_Term_Bd_sum
import Theorems.hex_01.hex_0b.Thm_GlobalTheory_NormSum_Term_bd_applyAt0
import Theorems.hex_10.hex_30.Thm_GlobalTheory_NormSum_Term_bd_coord
import Theorems.hex_ec.hex_05.Thm_GlobalTheory_NormSum_Term_contDiff_U_pullB
import Theorems.hex_66.hex_da.Thm_GlobalTheory_NormSum_Term_differentiable_evenTheta
import Theorems.hex_fd.hex_42.Thm_GlobalTheory_NormSum_Term_iteratedFDeriv_comb
import Theorems.hex_6c.hex_ce.Thm_GlobalTheory_NormSum_Term_map_minorZ
import Theorems.hex_8e.hex_49.Thm_GlobalTheory_NormSum_Term_minorZ_homogeneous
import Theorems.hex_c6.hex_07.Thm_GlobalTheory_NormSum_Term_norm_natCast_inv
import Theorems.hex_73.hex_05.Thm_GlobalTheory_NormSum_Term_rpow_collect
import Theorems.hex_c9.hex_56.Thm_GlobalTheory_T_jets_torsion_translates_cm_theta_product
import Theorems.hex_f1.hex_f9.Thm_GlobalTheory_T_kernelAtPrime_eq_sum_torsionTranslates
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Term
theorem solution : ∀ (D : D7), Inp D → ∀ (S : Finset ℕ) (dl : ℕ → ℝ), Letters D S dl → ∀ (δ t0 : ℂ) (Q : ℕ), Crv D ⊤ δ → GL3Theta.IsTwoTorsionPointUnkilled D (lamOf D ⊤ δ) t0 → GoodLevel D Q → ∀ (P : Pair D ⊤ δ t0 Q) (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (g : GA D P.a) (g' k' : GA D P.d), k' ∈ intG D P.d → TrivAt D p (g : GL (Fin P.a) (AE D)) → TrivAt D p ((g' * k' : GA D P.d) : GL (Fin P.d) (AE D)) → ∀ T, P.term g g' T ∈ Qbar ∧ ‖lamC lam (P.term g g' T)‖ ≤ (p : ℝ) ^ (((P.a * ∑ τ, P.n τ : ℕ) : ℝ) * (dl p + (if p = D.host.d then 1 / 4 else 0) + (padicValNat p Q : ℝ)) + ((P.a * P.d : ℕ) : ℝ) * (padicValNat p Q : ℝ)) := by
  intro D hI S dl hL δ t0 Q hC ht hQ P p _ lam g g' k' hk hg hg' T
  obtain ⟨b, k, M, r, s, hb, hloc, hM, hMp, hs, hr, hF⟩ :=
    GlobalTheory.T.kernelAtPrime_eq_sum_torsionTranslates D hI δ t0 Q hC ht hQ.1 P p lam g g' k' hk hg hg'
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hQn := norm_natCast_inv p hQ.1.ne'
  have hN : ‖((M * Q : ℕ) : ℂ_[p])‖⁻¹ = (p : ℝ) ^ (padicValNat p Q : ℝ) := by
    rw [norm_natCast_inv p (Nat.mul_pos hM hQ.1).ne', padicValNat.mul hM.ne' hQ.1.ne',
      padicValNat.eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.1 hMp.symm), zero_add]
  have hsp : p ∣ M * Q → SplitIn D p := fun h =>
    hQ.2 p hp (hMp.symm.dvd_of_dvd_mul_left h)
  have he0 : 0 ≤ (if p = D.host.d then (p : ℝ) ^ (((P.a * ∑ τ, P.n τ : ℕ) : ℝ) / 4) else 1) := by
    split_ifs <;> positivity
  rw [← rpow_collect hp0, Pair.term, ← map_minorZ, hF]
  refine bd_applyAt0 (lam := lam) D (by positivity) _ _ (minorZ_homogeneous D T) fun f => ?_
  refine bd_coord D (by positivity) (by positivity) (tor0 D ⊤ δ) (fun _ _ => rfl)
    (YYl D (stdL D P.a) (stdL D P.d)) (hL.2.2.2.2 p lam P.a P.d) _ (fun y hy => ?_) f
  rw [iteratedFDeriv_comb _ (fun i => (r i : ℂ))
    (fun i => U D (tor0 D ⊤ δ) (s i) (pullB D (tor0 D ⊤ δ) b (GL3Theta.th0 (lamOf D ⊤ δ) t0))) fun i =>
    contDiff_U_pullB D _ b _ (differentiable_evenTheta D ⊤ δ t0 hC) (s i) _]
  refine Bd.sum (by positivity) _ _ fun i _ => ?_
  have h1 := hr i
  rw [hQn] at h1
  refine (Bd.coe h1).mul ?_
  have := GlobalTheory.T.jets_torsion_translates_cm_theta_product D hI p lam ⊤ δ hC (by simp) t0 ht P.a P.d _ b hb hloc (s i) (M * Q)
    (Nat.mul_pos hM hQ.1) (hs i) hsp _ y hy
  rw [hN] at this
  exact this
