-- Prove2me | solution 1 for FourierRankQLB.theorem_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:02:54.307574+00:00
-- url     : https://prove2.me/submissions/cb2fe47d-7fbf-4ab4-a4a9-430e4b9d665a

import Mathlib
import Definitions.hex_c8.hex_b4.Def_FourierRankQLB_hardOracle
import Definitions.hex_f3.hex_53.Def_FourierRankQLB_QueryAlg_outcomeProb
import Definitions.hex_fe.hex_ff.Def_FourierRankQLB_boolSign
import Definitions.hex_04.hex_4c.Def_FourierRankQLB_haarO
import Theorems.hex_8e.hex_a4.Thm_FourierRankQLB_lemma_4_3
import Theorems.hex_6e.hex_06.Thm_FourierRankQLB_lemma_3_4

open MeasureTheory

open FourierRankQLB

namespace FourierRankQLB.Aux44

theorem stateAt_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : QueryCircuit H) (O : Fin C.T → (H ≃ₗᵢ[ℂ] H)) :
    ∀ (k : ℕ) (hk : k < C.T + 1), ‖C.stateAt O k hk‖ = 1
  | 0, _ => by simp [QueryCircuit.stateAt, C.norm_ψ₀]
  | k + 1, hk => by
      simp only [QueryCircuit.stateAt, LinearIsometryEquiv.norm_map]
      exact stateAt_norm C O k _

theorem finalState_norm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (C : QueryCircuit H) (O : Fin C.T → (H ≃ₗᵢ[ℂ] H)) : ‖C.finalState O‖ = 1 :=
  stateAt_norm C O C.T _

theorem eff_empty {X H : Type} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : POVM X H) (x : H) : inner ℂ x (M.eff ∅ x) = 0 := by
  have h := M.hasSum_eff x (fun _ => ∅) (fun _ => MeasurableSet.empty)
    (by intro i j _; simp [Function.onFun])
  simp only [Set.iUnion_empty] at h
  exact (summable_const_iff _).mp h.summable

theorem povm_bool {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (M : POVM Bool H) (x : H) :
    inner ℂ x (M.eff {true} x) + inner ℂ x (M.eff {false} x) = inner ℂ x x := by
  set f : ℕ → Set Bool := fun i => if i = 0 then {true} else if i = 1 then {false} else ∅ with hf
  have hmeas : ∀ i, MeasurableSet (f i) := fun i => MeasurableSet.of_discrete
  have hdisj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    simp only [Function.onFun, hf]
    rcases Nat.lt_or_ge i 2 with hi | hi <;> rcases Nat.lt_or_ge j 2 with hj | hj
    · interval_cases i <;> interval_cases j <;> simp_all
    · have h1 : j ≠ 0 := by omega
      have h2 : j ≠ 1 := by omega
      simp [h1, h2]
    · have h1 : i ≠ 0 := by omega
      have h2 : i ≠ 1 := by omega
      simp [h1, h2]
    · have h1 : i ≠ 0 := by omega
      have h2 : i ≠ 1 := by omega
      simp [h1, h2]
  have hU : (⋃ i, f i) = Set.univ := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    cases b
    · exact ⟨1, by simp [hf]⟩
    · exact ⟨0, by simp [hf]⟩
  have h := M.hasSum_eff x f hmeas hdisj
  rw [hU, M.eff_univ] at h
  have h2 : HasSum (fun i => inner ℂ x (M.eff (f i) x))
      (inner ℂ x (M.eff {true} x) + inner ℂ x (M.eff {false} x)) := by
    have : HasSum (fun i => inner ℂ x (M.eff (f i) x))
        (∑ i ∈ ({0, 1} : Finset ℕ), inner ℂ x (M.eff (f i) x)) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp only [hf, if_neg hi.1, if_neg hi.2]
        exact eff_empty M x)
    simpa [hf] using this
  rw [h2.unique h]
  simp

theorem Ar_mono {n r r' : ℕ} (h : r ≤ r') : Ar n r ≤ Ar n r' := by
  unfold Ar
  apply Submodule.topologicalClosure_mono
  apply Submodule.span_mono
  rintro f ⟨Ξ, hΞ, hf⟩
  exact ⟨Ξ, hΞ.trans h, hf⟩

theorem det_cases {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 ∨ (Q : Matrix (Fin d) (Fin d) ℝ).det = -1 := by
  have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * Matrix.transpose (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
  have := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact mul_self_eq_one_iff.mp this

end FourierRankQLB.Aux44

open FourierRankQLB.Aux44 in
theorem solution {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s) (G : Finset (Ambient n)) {W : Type}
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
    (A : QueryAlg (QReg (Measure.count : Measure G) W) Bool)
    (hsucc : 1 / 2 < ∫ Q : Od (dn n), A.outcomeProb (fun _ =>
        hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q)
      {b | boolSign b = (Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ).det} ∂haarO (dn n)) :
    (dn n : ℝ) / 2 ≤ A.T := by
  by_contra hlt
  push_neg at hlt
  have hd2 : 2 ≤ dn n := by unfold dn; omega
  have hT : 2 * A.T ≤ dn n - 1 := by
    have h1 : ((2 * A.T : ℕ) : ℝ) < (dn n : ℝ) := by push_cast; linarith
    have h2 : 2 * A.T < dn n := by exact_mod_cast h1
    omega
  -- the two effects
  set Et := A.meas.eff {true} with hEt_def
  have hEt : Et.IsPositive := A.meas.isPositive_eff _ MeasurableSet.of_discrete
  have hEf : (A.meas.eff {false}).IsPositive := A.meas.isPositive_eff _ MeasurableSet.of_discrete
  have hsum := povm_bool A.meas
  have h1Et : (1 - Et).IsPositive := by
    refine ⟨?_, fun x => ?_⟩
    · intro x y
      simp only [ContinuousLinearMap.coe_sub, ContinuousLinearMap.coe_one, LinearMap.sub_apply,
        LinearMap.id_apply, inner_sub_left, inner_sub_right]
      rw [hEt.1 x y]
      rfl
    · have key : RCLike.re (inner ℂ x x) - RCLike.re (inner ℂ (Et x) x) =
          RCLike.re (inner ℂ (A.meas.eff {false} x) x) := by
        have h1 := congrArg RCLike.re (hsum x)
        rw [map_add, inner_re_symm x (Et x), inner_re_symm x (A.meas.eff {false} x)] at h1
        linarith
      have h2 : 0 ≤ RCLike.re (inner ℂ (A.meas.eff {false} x) x) := hEf.2 x
      show 0 ≤ RCLike.re (inner ℂ ((1 - Et) x) x)
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, inner_sub_left, map_sub, key]
      exact h2
  obtain ⟨-, h43⟩ := FourierRankQLB.lemma_4_3 hn hs G W
  obtain ⟨-, hf⟩ := h43 A.toQueryCircuit
  obtain ⟨f, hfA, hfeq⟩ := hf Et hEt h1Et
  have hfA' : f ∈ Ar (dn n) (dn n - 1) := Ar_mono hT hfA
  have h34 := FourierRankQLB.lemma_3_4 (n := dn n) (by omega)
  have hint0 := h34.2.2 f hfA'
  have hdet0 := h34.1 0 (by rw [Matrix.rank_zero]; omega)
  -- notation
  set δ : Od (dn n) → ℝ := fun Q => (Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ).det with hδ
  set ψ := fun Q : Od (dn n) => A.toQueryCircuit.finalState
    (fun _ => hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q)
    with hψ
  set p : Od (dn n) → ℝ := fun Q => (inner ℂ (ψ Q) (Et (ψ Q))).re with hp
  have hψn : ∀ Q, ‖ψ Q‖ = 1 := fun Q => finalState_norm _ _
  -- the integrand
  have hpt : ∀ Q : Od (dn n), A.outcomeProb
      (fun _ => hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q)
      {b | boolSign b = (Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ).det} =
        (1 - δ Q) / 2 + δ Q * p Q := by
    intro Q
    unfold QueryAlg.outcomeProb POVM.prob
    have hδQ : (Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ).det = δ Q := rfl
    rw [hδQ]
    rcases det_cases Q with h | h
    · have hset : {b : Bool | boolSign b = δ Q} = {true} := by
        ext b
        cases b <;> simp [boolSign, ← hδQ, h] <;> norm_num
      rw [hset, ← hδQ, h]
      simp only [hp, hψ, hEt_def]
      ring
    · have hset : {b : Bool | boolSign b = δ Q} = {false} := by
        ext b
        cases b <;> simp [boolSign, ← hδQ, h]
        norm_num
      rw [hset, ← hδQ, h]
      have h1 := congrArg Complex.re (hsum (ψ Q))
      rw [Complex.add_re] at h1
      have h2 : (inner ℂ (ψ Q) (ψ Q)).re = 1 := by
        rw [inner_self_eq_norm_sq_to_K, hψn Q]
        simp
      simp only [hp, hψ, hEt_def] at h1 h2 ⊢
      linarith
  -- integrability
  have hδcont : Continuous δ := continuous_subtype_val.matrix_det
  have hδb : ∀ Q, ‖δ Q‖ ≤ 1 := by
    intro Q
    rcases det_cases Q with h | h <;> simp [hδ, h]
  have hcs : ∀ g : Od (dn n) → ℝ, HasCompactSupport g := fun g =>
    IsCompact.of_isClosed_subset isCompact_univ (isClosed_tsupport g) (Set.subset_univ _)
  have hint1 : Integrable (fun Q => (1 - δ Q) / 2) (haarO (dn n)) :=
    ((continuous_const.sub hδcont).div_const 2).integrable_of_hasCompactSupport (hcs _)
  have hfint : Integrable (fun Q => (f : Od (dn n) → ℂ) Q) (haarO (dn n)) := L1.integrable_coeFn f
  have hδf : Integrable (fun Q => ((δ Q : ℝ) : ℂ) * (f : Od (dn n) → ℂ) Q) (haarO (dn n)) :=
    hfint.bdd_mul (Complex.continuous_ofReal.comp hδcont).aestronglyMeasurable
      (Filter.Eventually.of_forall fun Q => by simpa using hδb Q)
  have hae : (fun Q => δ Q * p Q) =ᵐ[haarO (dn n)]
      fun Q => (((δ Q : ℝ) : ℂ) * (f : Od (dn n) → ℂ) Q).re := by
    filter_upwards [hfeq] with Q hQ
    rw [Complex.re_ofReal_mul, hQ]
  have hint2 : Integrable (fun Q => δ Q * p Q) (haarO (dn n)) :=
    hδf.re.congr hae.symm
  -- the value of the success probability
  have hval : ∫ Q : Od (dn n), A.outcomeProb
      (fun _ => hardOracle (Measure.count : Measure G) W Subtype.val measurable_subtype_coe s Q)
      {b | boolSign b = (Q : Matrix (Fin (dn n)) (Fin (dn n)) ℝ).det} ∂haarO (dn n) = 1 / 2 := by
    have e1 : ∫ Q, δ Q ∂haarO (dn n) = 0 := by
      have : ∫ Q, ((δ Q : ℝ) : ℂ) ∂haarO (dn n) = 0 := by
        rw [← hdet0]
        apply integral_congr_ae
        filter_upwards with Q
        simp [chi, hδ]
      rw [integral_complex_ofReal] at this
      exact_mod_cast this
    have e2 : ∫ Q, δ Q * p Q ∂haarO (dn n) = 0 := by
      rw [integral_congr_ae hae]
      have h := integral_re hδf
      simp only [RCLike.re_to_complex] at h
      rw [h, show (∫ Q, ((δ Q : ℝ) : ℂ) * (f : Od (dn n) → ℂ) Q ∂haarO (dn n)) = 0 from hint0]
      simp
    simp only [hpt]
    rw [integral_add hint1 hint2, e2, integral_div, integral_sub (integrable_const _)
      (hδcont.integrable_of_hasCompactSupport (hcs _)), e1]
    simp
  rw [hval] at hsucc
  exact lt_irrefl _ hsucc
