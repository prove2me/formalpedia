-- Prove2me | solution 1 for DetPermanentApprox.Alg.optimize_correct
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T18:36:52.495965+00:00
-- url     : https://prove2.me/submissions/f08b9254-9488-4228-abf4-fd1521cfd90d

import Mathlib
import Definitions.hex_f4.hex_ea.Def_DetPermanentApprox_Alg_Optimize
import Theorems.hex_a9.hex_89.Thm_DetPermanentApprox_Main_lemma_3_3
import Theorems.hex_00.hex_ab.Thm_DetPermanentApprox_Main_theorem_3_1_analytic
import Theorems.hex_42.hex_9a.Thm_DetPermanentApprox_Main_lemma_2_3
import Theorems.hex_e2.hex_b5.Thm_DetPermanentApprox_Main_theorem_2_1
import Theorems.hex_19.hex_41.Thm_DetPermanentApprox_Main_lemma_4_2
import Theorems.hex_e8.hex_ff.Thm_DetPermanentApprox_Main_eq_2_7_degree_bound

/-! Correctness of phase B (`DetPermanentApprox.Alg.optimize_correct`), self-contained bundle. -/
-- ===== Sol_OPT_exp =====

open scoped BigOperators Nat

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

lemma pow_div_fact_le_half (u : ℝ) (hu : 0 ≤ u) (m : ℕ) (hm : 0 < m) (h6 : 6 * u ≤ m) :
    u ^ m / m ! ≤ (1 / 2 : ℝ) ^ m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : (m : ℝ) ^ m / m ! ≤ Real.exp m := Real.pow_div_factorial_le_exp (m : ℝ) hmpos.le m
  have hf : (0 : ℝ) < m ! := by exact_mod_cast Nat.factorial_pos m
  have h2 : u ^ m / m ! = (u / m) ^ m * ((m : ℝ) ^ m / m !) := by
    rw [div_pow]; field_simp
  rw [h2]
  have hum : 0 ≤ u / m := div_nonneg hu hmpos.le
  calc (u / m) ^ m * ((m : ℝ) ^ m / m !) ≤ (u / m) ^ m * Real.exp m :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hum _)
    _ = (u / m * Real.exp 1) ^ m := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_one]
    _ ≤ (1 / 2) ^ m := by
        apply pow_le_pow_left₀ (by positivity)
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have : u / m ≤ 1 / 6 := by rw [div_le_iff₀ hmpos]; linarith
        nlinarith [Real.exp_pos 1]

lemma exp_sub_partial_le (u : ℝ) (hu : 0 ≤ u) (m : ℕ) (hm : 0 < m) (h6 : 6 * u ≤ m) :
    Real.exp u - ∑ j ∈ Finset.range m, u ^ j / j ! ≤ 2 * (1 / 2 : ℝ) ^ m := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hx : ‖(u : ℂ)‖ / (m.succ : ℝ) ≤ 1 / 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu, div_le_iff₀ (by positivity)]
    push_cast; linarith
  have hb := Complex.exp_bound' hx
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu] at hb
  have hc : Complex.exp (u : ℂ) - ∑ j ∈ Finset.range m, (u : ℂ) ^ j / (j ! : ℂ) =
      ((Real.exp u - ∑ j ∈ Finset.range m, u ^ j / j ! : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hc, Complex.norm_real, Real.norm_eq_abs] at hb
  have := pow_div_fact_le_half u hu m hm h6
  calc Real.exp u - ∑ j ∈ Finset.range m, u ^ j / j ! ≤ |Real.exp u - ∑ j ∈ Finset.range m, u ^ j / j !| :=
        le_abs_self _
    _ ≤ u ^ m / m ! * 2 := hb
    _ ≤ 2 * (1 / 2) ^ m := by linarith

lemma eta_real (s : ℕ) : (eta s : ℝ) = 2 / 2 ^ (s + 5) := by
  unfold eta alpha; push_cast; rw [pow_add]; field_simp; norm_num

lemma expUpper_cast (n s : ℕ) (u : ℚ) :
    (expUpper n s u : ℝ) =
      (∑ j ∈ Finset.range (expDegree n s + 1), (u : ℝ) ^ j / j !) * (1 + (eta s : ℝ)) := by
  rw [eta_real]; unfold expUpper; push_cast; rfl

lemma expUpper_le (n s : ℕ) (u : ℚ) (hu : 0 ≤ u) :
    (expUpper n s u : ℝ) ≤ (1 + (eta s : ℝ)) * Real.exp u := by
  rw [expUpper_cast, mul_comm]
  have he : 0 ≤ (eta s : ℝ) := by rw [eta_real]; positivity
  exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by exact_mod_cast hu) _) (by linarith)

lemma exp_le_expUpper (n s : ℕ) (u : ℚ) (hu : 0 ≤ u)
    (hM : (u : ℝ) ≤ n * (⌈degreeCutoff s⌉₊ + 1)) :
    Real.exp u ≤ (expUpper n s u : ℝ) := by
  rw [expUpper_cast]
  set N := expDegree n s
  have hu' : (0 : ℝ) ≤ u := by exact_mod_cast hu
  have hN : (N : ℝ) = 6 * (n * (⌈degreeCutoff s⌉₊ + 1)) + (s + 5) := by
    simp [N, expDegree]
  have h6 : 6 * (u : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by push_cast; rw [hN]; linarith
  have ht := exp_sub_partial_le u hu' (N + 1) (Nat.succ_pos _) h6
  set ε : ℝ := (1 / 2) ^ (s + 5)
  have hε : 2 * (1 / 2 : ℝ) ^ (N + 1) ≤ ε := by
    have hNs : s + 5 ≤ N := by simp [N, expDegree]
    calc 2 * (1 / 2 : ℝ) ^ (N + 1) = (1 / 2) ^ N := by rw [pow_succ]; ring
      _ ≤ ε := pow_le_pow_of_le_one (by norm_num) (by norm_num) hNs
  have hε2 : (eta s : ℝ) = 2 * ε := by rw [eta_real]; simp only [ε]; rw [div_pow, one_pow]; ring
  have hεle : ε ≤ 1 / 2 := by
    calc ε ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hεnn : 0 ≤ ε := by positivity
  have hexp1 : 1 ≤ Real.exp u := Real.one_le_exp hu'
  set S := ∑ j ∈ Finset.range (N + 1), (u : ℝ) ^ j / (j ! : ℝ)
  have hS : Real.exp u - ε ≤ S := by linarith
  rw [hε2]
  nlinarith [mul_nonneg hεnn (sub_nonneg.2 hεle)]

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_poly =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

set_option linter.unusedSectionVars false
variable {E : Type} [Fintype E] [DecidableEq E]

lemma evaluate_C (a : ℚ) (w : E → ℝ) : evaluate (MvPolynomial.C a : Main.Poly E) w = (a : ℝ) := by
  simp [evaluate]

lemma evaluate_add (p q : Main.Poly E) (w : E → ℝ) :
    evaluate (p + q) w = evaluate p w + evaluate q w := by
  simp [evaluate]

lemma evaluate_mul (p q : Main.Poly E) (w : E → ℝ) :
    evaluate (p * q) w = evaluate p w * evaluate q w := by
  simp [evaluate]

lemma evaluate_X (i : E) (w : E → ℝ) : evaluate (MvPolynomial.X i : Main.Poly E) w = w i := by
  simp [evaluate]

lemma evaluate_sum {ι : Type} (s : Finset ι) (p : ι → Main.Poly E) (w : E → ℝ) :
    evaluate (∑ i ∈ s, p i) w = ∑ i ∈ s, evaluate (p i) w := by
  simp [evaluate, MvPolynomial.eval₂_sum]

lemma evaluate_zero (w : E → ℝ) : evaluate (0 : Main.Poly E) w = 0 := by simp [evaluate]

lemma evaluate_cast (P : Main.Poly E) (w : E → ℚ) :
    ((evalQ P w : ℚ) : ℝ) = evaluate P (fun e => (w e : ℝ)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalQ, evaluate]
  | add p q hp hq => simp only [evalQ, map_add, Rat.cast_add] at *; rw [hp, hq, evaluate_add]
  | mul_X p i hp => simp only [evalQ, map_mul, Rat.cast_mul, MvPolynomial.eval_X] at *; rw [hp, evaluate_mul, evaluate_X]

lemma hasDerivAt_evaluate (P : Main.Poly E) (c : ℝ → E → ℝ) (c' : E → ℝ) (x : ℝ)
    (hc : ∀ e, HasDerivAt (fun t => c t e) (c' e) x) :
    HasDerivAt (fun t => evaluate P (c t))
      (∑ e, evaluate (MvPolynomial.pderiv e P) (c x) * c' e) x := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [evaluate_C, MvPolynomial.pderiv_C, evaluate_zero, zero_mul, Finset.sum_const_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    simp only [evaluate_add, map_add, add_mul, Finset.sum_add_distrib]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [evaluate_mul, evaluate_X]
    have h := hp.mul (hc i)
    refine h.congr_deriv ?_
    have key : ∀ e, evaluate (MvPolynomial.pderiv e (p * MvPolynomial.X i)) (c x) =
        evaluate (MvPolynomial.pderiv e p) (c x) * c x i +
          evaluate p (c x) * (if e = i then 1 else 0) := by
      intro e
      rw [Derivation.leibniz, MvPolynomial.pderiv_X]
      by_cases he : e = i
      · subst he
        simp only [Pi.single_eq_same, smul_eq_mul, evaluate_add, evaluate_mul, evaluate_X, if_true]
        rw [show (1 : Main.Poly E) = MvPolynomial.C 1 by simp, evaluate_C]; push_cast; ring
      · rw [Pi.single_eq_of_ne (Ne.symm he)]
        simp only [smul_eq_mul, evaluate_add, evaluate_mul, evaluate_X, evaluate_zero, if_neg he]
        ring
    simp only [key, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun e _ => by ring
    · rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp

lemma differentiable_evaluate (P : Main.Poly E) : Differentiable ℝ (fun w : E → ℝ => evaluate P w) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [evaluate_C]; exact differentiable_const _
  | add p q hp hq => simp only [evaluate_add]; exact hp.add hq
  | mul_X p i hp => simp only [evaluate_mul, evaluate_X]; exact hp.mul (differentiable_apply i)

open Classical in
lemma evaluate_vertexDerivative {V : Type} (G : Main.Graph V E) (z : V) (P : Main.Poly E)
    (w : E → ℝ) :
    evaluate (vertexDerivative G z P) w =
      ∑ e, if z ∈ G.ends e then w e * evaluate (MvPolynomial.pderiv e P) w else 0 := by
  unfold vertexDerivative
  rw [evaluate_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : z ∈ G.ends e
  · have h' : Incident G z e := h
    rw [if_pos h', if_pos h, evaluate_mul, evaluate_X]
  · have h' : ¬ Incident G z e := h
    rw [if_neg h', if_neg h, evaluate_zero]

/-- Sum over the ends of an edge as a sum over all vertices. -/
lemma sum_ends {V : Type} [Fintype V] [DecidableEq V] (G : Main.Graph V E) (a : V → ℝ) (e : E) :
    ∑ v ∈ (G.ends e).toFinset, a v = ∑ v, if v ∈ G.ends e then a v else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext v; simp

/-- Derivative of edge field weights along a line in `θ`. -/
lemma hasDerivAt_fieldWeights {V : Type} [Fintype V] [DecidableEq V] (G : Main.Graph V E)
    (w : E → ℝ) (θ a : V → ℝ) (x : ℝ) (e : E) :
    HasDerivAt (fun t : ℝ => fieldWeights G w (θ + t • a) e)
      (fieldWeights G w (θ + x • a) e * ∑ v ∈ (G.ends e).toFinset, a v) x := by
  unfold fieldWeights
  have h1 : HasDerivAt (fun t : ℝ => ∑ v ∈ (G.ends e).toFinset, (θ + t • a) v)
      (∑ v ∈ (G.ends e).toFinset, a v) x := by
    have := HasDerivAt.fun_sum (u := (G.ends e).toFinset) (A := fun v (t : ℝ) => θ v + t * a v)
      (A' := fun v => a v) (x := x) (fun v _ => by
        simpa using ((hasDerivAt_id x).mul_const (a v)).const_add (θ v))
    simpa using this
  have h2 := (h1.exp).const_mul (w e)
  exact h2.congr_deriv (by ring)

open Classical in
/-- Chain rule for `θ ↦ P(w(θ))` along a line: the derivative is `Σ_z a_z (D_z P)(w)`. -/
lemma hasDerivAt_poly_line {V : Type} [Fintype V] [DecidableEq V] (G : Main.Graph V E)
    (w : E → ℝ) (P : Main.Poly E) (θ a : V → ℝ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => evaluate P (fieldWeights G w (θ + t • a)))
      (∑ z, a z * evaluate (vertexDerivative G z P) (fieldWeights G w (θ + x • a))) x := by
  have h := hasDerivAt_evaluate P (fun t => fieldWeights G w (θ + t • a)) _ x
    (fun e => hasDerivAt_fieldWeights G w θ a x e)
  refine h.congr_deriv ?_
  symm
  simp only [evaluate_vertexDerivative, sum_ends, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun z _ => ?_
  split_ifs <;> ring

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_dual =====

open scoped BigOperators
set_option linter.unusedSectionVars false

namespace DetPermanentApprox.Main.OPTD


variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

theorem Z_eq_sum (G : Graph V E) (w : E → ℝ) :
    Z G w = ∑ M : Matching G, matchingWeight G w M := by
  classical
  unfold Z MaxEntOCRS.partitionFn MaxEntOCRS.mdWeight matchingWeight
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (by simp) _

theorem matchingWeight_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (M : Matching G) :
    0 < matchingWeight G w M :=
  Finset.prod_pos fun e _ => hw e

theorem matchingWeight_nonneg (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) (M : Matching G) :
    0 ≤ matchingWeight G w M :=
  Finset.prod_nonneg fun e _ => hw e

/-- The empty matching. -/
def emptyMatching (G : Graph V E) : Matching G :=
  ⟨∅, by intro e he; simp at he⟩

theorem one_le_Z (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : 1 ≤ Z G w := by
  rw [Z_eq_sum]
  have h := Finset.single_le_sum (f := fun M => matchingWeight G w M)
    (fun M _ => matchingWeight_nonneg G hw M) (Finset.mem_univ (emptyMatching G))
  simpa [matchingWeight, emptyMatching] using h

theorem Z_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) : 0 < Z G w :=
  lt_of_lt_of_le one_pos (one_le_Z G hw)

/-- `θ_u + θ_v` for the edge `e = uv`. -/
def edgeSum (G : Graph V E) (θ : V → ℝ) (e : E) : ℝ := ∑ v ∈ (G.ends e).toFinset, θ v

theorem fieldWeights_eq (G : Graph V E) (w : E → ℝ) (θ : V → ℝ) :
    fieldWeights G w θ = fun e => w e * Real.exp (edgeSum G θ e) := rfl

theorem sum_incident_eq_covered (G : Graph V E) (M : Matching G) (v : V) :
    (∑ e ∈ M.val, if v ∈ G.ends e then (1 : ℝ) else 0) = covered G M v := by
  classical
  unfold covered Incident
  by_cases h : ∃ e ∈ M.val, v ∈ G.ends e
  · obtain ⟨e, he, hv⟩ := h
    rw [if_pos ⟨e, he, hv⟩, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      nsmul_eq_mul, mul_one]
    have : M.val.filter (fun f => v ∈ G.ends f) = {e} := by
      ext f
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hf, hvf⟩
        by_contra hne
        exact M.2 e he f hf (Ne.symm hne) v hv hvf
      · rintro rfl; exact ⟨he, hv⟩
    rw [this]; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro e he
    rw [if_neg]
    exact fun hv => h ⟨e, he, hv⟩

theorem covered_nonneg (G : Graph V E) (M : Matching G) (v : V) : 0 ≤ covered G M v := by
  unfold covered; split_ifs <;> norm_num

theorem sum_edgeSum_eq (G : Graph V E) (θ : V → ℝ) (M : Matching G) :
    ∑ e ∈ M.val, edgeSum G θ e = ∑ v, θ v * covered G M v := by
  classical
  unfold edgeSum
  have : ∀ e, (∑ v ∈ (G.ends e).toFinset, θ v) = ∑ v, θ v * (if v ∈ G.ends e then 1 else 0) := by
    intro e
    rw [show (G.ends e).toFinset = Finset.univ.filter (fun v => v ∈ G.ends e) by ext; simp,
      Finset.sum_filter]
    simp [mul_ite]
  simp_rw [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum, sum_incident_eq_covered]

theorem matchingWeight_field (G : Graph V E) (w : E → ℝ) (θ : V → ℝ) (M : Matching G) :
    matchingWeight G (fieldWeights G w θ) M =
      matchingWeight G w M * Real.exp (∑ v, θ v * covered G M v) := by
  unfold matchingWeight
  rw [fieldWeights_eq, Finset.prod_mul_distrib, ← Real.exp_sum, sum_edgeSum_eq]


theorem fieldWeights_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ) (e : E) :
    0 < fieldWeights G w θ e := mul_pos (hw e) (Real.exp_pos _)

theorem gibbs_mem_simplex (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 ≤ w e) :
    gibbs G w ∈ OAI.MatchingEntropy.probabilitySimplex (Matching G) := by
  refine ⟨fun M => div_nonneg (matchingWeight_nonneg G hw M) (Z_pos G hw).le, ?_⟩
  unfold gibbs
  rw [← Finset.sum_div, ← Z_eq_sum]
  exact div_self (Z_pos G hw).ne'

theorem gibbs_pos (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (M : Matching G) :
    0 < gibbs G w M :=
  div_pos (matchingWeight_pos G hw M) (Z_pos G fun e => (hw e).le)

theorem log_gibbs_field (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    (M : Matching G) :
    Real.log (gibbs G (fieldWeights G w θ) M) =
      Real.log (matchingWeight G w M) + ∑ v, θ v * covered G M v -
        Real.log (Z G (fieldWeights G w θ)) := by
  unfold gibbs
  rw [Real.log_div (matchingWeight_pos G (fieldWeights_pos G hw θ) M).ne'
      (Z_pos G fun e => (fieldWeights_pos G hw θ e).le).ne',
    matchingWeight_field, Real.log_mul (matchingWeight_pos G hw M).ne' (Real.exp_pos _).ne',
    Real.log_exp]

/-- `∑_M ν(M) log μ_θ(M)` for a law with vertex marginals `t`. -/
theorem sum_mul_log_gibbs (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    {t : ℝ} {ν : Matching G → ℝ} (hν : ν ∈ matchingLaws G t) :
    ∑ M, ν M * Real.log (gibbs G (fieldWeights G w θ) M) =
      ∑ M, ν M * Real.log (matchingWeight G w M) + t * ∑ v, θ v -
        Real.log (Z G (fieldWeights G w θ)) := by
  obtain ⟨⟨_, hsum⟩, hmarg⟩ := hν
  simp_rw [log_gibbs_field G hw θ, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
  congr 2
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← hmarg v, Finset.sum_mul]
  exact Finset.sum_congr rfl fun M _ => by ring

theorem negMulLog_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ -(x * Real.log y) + (y - x) := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hy.le]
  · have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h
    unfold Real.negMulLog
    have : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hx.ne', mul_one] at this
    linarith

/-- Weak duality (2.1): `H(ν) + E_ν log A^M ≤ Φ_{A,t}(θ)` for every law with marginals `t`. -/
theorem freeEnergy_le_dual (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    {t : ℝ} {ν : Matching G → ℝ} (hν : ν ∈ matchingLaws G t) :
    freeEnergy G w ν ≤ dualObjective G w t θ := by
  have hlog := sum_mul_log_gibbs G hw θ hν
  obtain ⟨⟨hnn, hsum⟩, _⟩ := hν
  have hμ := gibbs_mem_simplex G (fun e => (fieldWeights_pos G hw θ e).le)
  have key : OAI.MatchingEntropy.entropy ν ≤
      -∑ M, ν M * Real.log (gibbs G (fieldWeights G w θ) M) := by
    unfold OAI.MatchingEntropy.entropy
    have := Finset.sum_le_sum fun M (_ : M ∈ Finset.univ) =>
      negMulLog_le (ν M) (gibbs G (fieldWeights G w θ) M) (hnn M) (gibbs_pos G (fieldWeights_pos G hw θ) M)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hμ.2, hsum, Finset.sum_neg_distrib] at this
    linarith
  unfold freeEnergy dualObjective
  linarith

/-- Gibbs law at `θ` attains `Φ(θ)` when it has marginals `t`. -/
theorem freeEnergy_gibbs (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    {t : ℝ} (hμ : gibbs G (fieldWeights G w θ) ∈ matchingLaws G t) :
    freeEnergy G w (gibbs G (fieldWeights G w θ)) = dualObjective G w t θ := by
  have hlog := sum_mul_log_gibbs G hw θ hμ
  unfold freeEnergy dualObjective OAI.MatchingEntropy.entropy Real.negMulLog
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [hlog]; ring

theorem matchingWeight_field_shift (G : Graph V E) (w : E → ℝ) (θ : V → ℝ) (v : V) (s : ℝ)
    (M : Matching G) :
    matchingWeight G (fieldWeights G w (θ + s • Pi.single v 1)) M =
      matchingWeight G (fieldWeights G w θ) M * Real.exp (s * covered G M v) := by
  rw [matchingWeight_field, matchingWeight_field, mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hb; simp [hb]
  · simp

/-- (2.4): the derivative of `Φ_{A,t}` in the direction `θ_v` is `P_μθ(v matched) - t`. -/
theorem hasDerivAt_dual_shift (G : Graph V E) {w : E → ℝ} (hw : ∀ e, 0 < w e) (θ : V → ℝ)
    (t : ℝ) (v : V) :
    HasDerivAt (fun s : ℝ => dualObjective G w t (θ + s • Pi.single v 1))
      ((∑ M, gibbs G (fieldWeights G w θ) M * covered G M v) - t) 0 := by
  set a : Matching G → ℝ := fun M => matchingWeight G (fieldWeights G w θ) M
  have hZ : ∀ s : ℝ, Z G (fieldWeights G w (θ + s • Pi.single v 1)) =
      ∑ M, a M * Real.exp (s * covered G M v) := by
    intro s; rw [Z_eq_sum]; exact Finset.sum_congr rfl fun M _ => matchingWeight_field_shift ..
  have hsumθ : ∀ s : ℝ, ∑ x, (θ + s • (Pi.single v 1 : V → ℝ)) x = ∑ x, θ x + s := by
    intro s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single v] <;> simp (config := {contextual := true})
  have hfun : (fun s : ℝ => dualObjective G w t (θ + s • Pi.single v 1)) =
      fun s => Real.log (∑ M, a M * Real.exp (s * covered G M v)) - t * (∑ x, θ x + s) := by
    funext s; unfold dualObjective; rw [hZ, hsumθ]
  rw [hfun]
  have hZ0 : (∑ M, a M * Real.exp ((0:ℝ) * covered G M v)) = Z G (fieldWeights G w θ) := by
    rw [Z_eq_sum]; simp [a]
  have hZpos : 0 < Z G (fieldWeights G w θ) := Z_pos G fun e => (fieldWeights_pos G hw θ e).le
  have hd : HasDerivAt (fun s : ℝ => ∑ M, a M * Real.exp (s * covered G M v))
      (∑ M, a M * covered G M v) 0 := by
    have := HasDerivAt.fun_sum (u := Finset.univ) (A := fun M (s : ℝ) => a M * Real.exp (s * covered G M v))
      (A' := fun M => a M * covered G M v) (x := 0) (fun M _ => by
        have h1 := ((hasDerivAt_id (0:ℝ)).mul_const (covered G M v)).exp.const_mul (a M)
        simpa using h1)
    simpa using this
  have hl := (hd.log (by rw [hZ0]; exact hZpos.ne')).sub
    (((hasDerivAt_id (0:ℝ)).const_add (∑ x, θ x)).const_mul t)
  have hl' : HasDerivAt (fun s : ℝ => Real.log (∑ M, a M * Real.exp (s * covered G M v)) -
      t * (∑ x, θ x + s))
      ((∑ M, a M * covered G M v) / (∑ M, a M * Real.exp ((0:ℝ) * covered G M v)) - t * 1) 0 := hl
  refine hl'.congr_deriv ?_
  rw [hZ0]
  unfold gibbs
  simp only [mul_one]
  rw [Finset.sum_div]
  congr 1
  exact Finset.sum_congr rfl fun M _ => by simp [a]; ring

end DetPermanentApprox.Main.OPTD

-- ===== Sol_OPT_trunc =====

namespace DetPermanentApprox.Main.OPTT

lemma beta_real (K : ℚ) (hK : 1 ≤ K) (j : ℕ) :
    (beta K j : ℝ) = 400 * (K : ℝ) * (8 * K + 1) * (8 * (K : ℝ) / (8 * K + 1)) ^ (j + 1) := by
  have hK' : (0 : ℝ) < 8 * K + 1 := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  unfold beta qratio
  push_cast
  field_simp
  ring

lemma beta_nonneg (K : ℚ) (hK : 1 ≤ K) (j : ℕ) : 0 ≤ (beta K j : ℝ) := by
  rw [beta_real K hK]
  have : (1 : ℝ) ≤ K := by exact_mod_cast hK
  positivity

lemma q_le_exp (K : ℝ) (hK : 1 ≤ K) (j : ℕ) :
    (8 * K / (8 * K + 1)) ^ j ≤ Real.exp (-(j : ℝ) / (8 * K + 1)) := by
  have h8 : (0 : ℝ) < 8 * K + 1 := by linarith
  have hq : 8 * K / (8 * K + 1) = 1 + (-(1 / (8 * K + 1))) := by field_simp; ring
  have h1 : 8 * K / (8 * K + 1) ≤ Real.exp (-(1 / (8 * K + 1))) := by
    rw [hq, add_comm]; exact Real.add_one_le_exp _
  have h0 : 0 ≤ 8 * K / (8 * K + 1) := by positivity
  calc (8 * K / (8 * K + 1)) ^ j ≤ (Real.exp (-(1 / (8 * K + 1)))) ^ j := pow_le_pow_left₀ h0 h1 j
    _ = Real.exp (-(j : ℝ) / (8 * K + 1)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring

/-- The explicit good index. -/
lemma exists_good (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ j : ℕ, 2 * (beta K j : ℝ) * K ≤ η ∧ (j : ℝ) ≤ 146 * K * Real.log (2 * K / η) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  set k : ℝ := (K : ℝ) with hkdef
  set L := Real.log (2 * k / η) with hL
  have h2K : 2 ≤ 2 * k / η := by
    rw [le_div_iff₀ hη]; nlinarith
  have hlog2 : Real.log 2 > 1 / 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLpos : Real.log 2 ≤ L := Real.log_le_log (by norm_num) h2K
  refine ⟨⌈16 * (8 * k + 1) * L⌉₊, ?_, ?_⟩
  · set j := ⌈16 * (8 * k + 1) * L⌉₊
    have hj : 16 * (8 * k + 1) * L ≤ (j : ℝ) := Nat.le_ceil _
    rw [beta_real K hK]
    have h8 : (0 : ℝ) < 8 * k + 1 := by linarith
    have hq := q_le_exp k hK1 (j + 1)
    have hexp : Real.exp (-((j + 1 : ℕ) : ℝ) / (8 * k + 1)) ≤ Real.exp (-(16 * L)) := by
      apply Real.exp_le_exp.mpr
      rw [div_le_iff₀ h8]; push_cast; nlinarith
    have hx : Real.exp (-(16 * L)) = (η / (2 * k)) ^ 16 := by
      rw [show -(16 * L) = (16 : ℕ) * (-L) by push_cast; ring, Real.exp_nat_mul, Real.exp_neg,
        hL, Real.exp_log (by positivity)]
      congr 1; field_simp
    set x := η / (2 * k) with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : x ≤ 1 / 2 := by rw [hxdef, div_le_iff₀ (by positivity)]; nlinarith
    have hkx : k * x = η / 2 := by rw [hxdef]; field_simp
    have hbig : 2 * (400 * k * (8 * k + 1) * (8 * k / (8 * k + 1)) ^ (j + 1)) * k ≤
        800 * k ^ 2 * (8 * k + 1) * x ^ 16 := by
      have : (8 * k / (8 * k + 1)) ^ (j + 1) ≤ x ^ 16 := hq.trans (hexp.trans hx.le)
      have hc : 0 ≤ 800 * k ^ 2 * (8 * k + 1) := by positivity
      nlinarith
    refine hbig.trans ?_
    -- 800 k^2 (8k+1) x^16 ≤ 7200 k^3 x^16 = 7200 (kx)^3 x^13 ≤ 900 η^3 / 2^13 ≤ η
    have hk3 : 800 * k ^ 2 * (8 * k + 1) ≤ 7200 * k ^ 3 := by nlinarith
    have hx13 : x ^ 13 ≤ (1 / 2) ^ 13 := pow_le_pow_left₀ hx0.le hx1 13
    calc 800 * k ^ 2 * (8 * k + 1) * x ^ 16 ≤ 7200 * k ^ 3 * x ^ 16 := by
          have : 0 ≤ x ^ 16 := by positivity
          nlinarith
      _ = 7200 * (k * x) ^ 3 * x ^ 13 := by ring
      _ ≤ 7200 * (η / 2) ^ 3 * (1 / 2) ^ 13 := by
          rw [hkx]; gcongr
      _ ≤ η := by
          have : η ^ 3 ≤ η := by
            have : η ^ 2 ≤ 1 := by nlinarith
            nlinarith
          nlinarith
  · have hj : (⌈16 * (8 * k + 1) * L⌉₊ : ℝ) ≤ 16 * (8 * k + 1) * L + 1 :=
      (Nat.ceil_lt_add_one (by nlinarith)).le
    refine hj.trans ?_
    nlinarith

lemma trunc_spec (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    2 * (beta K (truncationDegree K η) : ℝ) * K ≤ η ∧
    (truncationDegree K η : ℝ) ≤ 146 * K * Real.log (2 * K / η) ∧
    1 ≤ truncationDegree K η := by
  obtain ⟨j, hj, hjb⟩ := exists_good K hK η hη hη1
  have hne : ({j : ℕ | 2 * (beta K j : ℝ) * (K : ℝ) ≤ η} : Set ℕ).Nonempty := ⟨j, hj⟩
  have hmem := Nat.sInf_mem hne
  have hle : truncationDegree K η ≤ j := Nat.sInf_le hj
  refine ⟨hmem, ?_, ?_⟩
  · exact (Nat.cast_le.mpr hle).trans hjb
  · by_contra h0
    push Not at h0
    have h0' : truncationDegree K η = 0 := by omega
    have := hmem
    simp only [Set.mem_ofPred_eq] at this
    unfold truncationDegree at h0'
    rw [h0'] at this
    rw [beta_real K hK] at this
    have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
    have h8 : (0 : ℝ) < 8 * K + 1 := by linarith
    have : 400 * (K : ℝ) * (8 * K + 1) * (8 * K / (8 * K + 1)) ^ (0 + 1) = 3200 * K ^ 2 := by
      rw [zero_add, pow_one, show 400 * (K : ℝ) * (8 * K + 1) * (8 * K / (8 * K + 1)) =
        400 * K * ((8 * K + 1) * (8 * K / (8 * K + 1))) by ring, mul_div_cancel₀ _ h8.ne']
      ring
    nlinarith

end DetPermanentApprox.Main.OPTT

-- ===== Sol_OPT_grad =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

set_option linter.unusedSectionVars false
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

lemma sum_ends_single (G : Main.Graph V E) (z : V) (e : E) :
    ∑ v ∈ (G.ends e).toFinset, (Pi.single z (1 : ℝ) : V → ℝ) v =
      if z ∈ G.ends e then 1 else 0 := by
  rw [Finset.sum_pi_single']
  simp

lemma fieldWeights_shift (G : Main.Graph V E) (w0 : E → ℝ) (θ : V → ℝ) (z : V) (s : ℝ) (e : E) :
    fieldWeights G w0 (θ + s • Pi.single z 1) e =
      fieldWeights G w0 θ e * Real.exp (s * if z ∈ G.ends e then 1 else 0) := by
  unfold fieldWeights
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.mul_sum, sum_ends_single]

lemma differentiableAt_errorFunction (G : Main.Graph V E) (K : ℚ) (m : ℕ) (y : E → ℝ) :
    DifferentiableAt ℝ (errorFunction G K m) y := by
  have hexp : Differentiable ℝ (fun y : E → ℝ => expWeights y) := by
    unfold expWeights; fun_prop
  have hZ : ∀ y : E → ℝ, Z G (expWeights y) = ∑ M : Matching G, ∏ e ∈ M.val, Real.exp (y e) := by
    intro y; rw [OPTD.Z_eq_sum]; rfl
  have hZd : Differentiable ℝ (fun y : E → ℝ => ∑ M : Matching G, ∏ e ∈ M.val, Real.exp (y e)) := by
    fun_prop
  have hfun : errorFunction G K m = fun y => Real.log (∑ M : Matching G, ∏ e ∈ M.val, Real.exp (y e)) -
      evaluate (taylorPolynomial G K m) (expWeights y) := by
    funext y; unfold errorFunction; rw [hZ]
  rw [hfun]
  have hT : DifferentiableAt ℝ (fun y => evaluate (taylorPolynomial G K m) (expWeights y)) y := by
    have := ((differentiable_evaluate (taylorPolynomial G K m)).comp hexp) y
    exact this
  refine DifferentiableAt.sub ?_ hT
  refine (hZd y).log ?_
  rw [← hZ]
  exact (OPTD.Z_pos G (fun e => (Real.exp_pos _).le)).ne'

lemma evaluate_vertexDerivative_surrogate (G : Main.Graph V E) (K : ℚ) (η : ℝ) (z : V)
    (W : E → ℝ) (hE : Fintype.card E ≠ 0) :
    evaluate (vertexDerivative G z (surrogate G K η)) W =
      evaluate (vertexDerivative G z (taylorPolynomial G K (truncationDegree K η))) W +
        (beta K (truncationDegree K η) : ℝ) * ∑ e, (if z ∈ G.ends e then W e else 0) := by
  classical
  have hp : ∀ e, MvPolynomial.pderiv e (surrogate G K η) =
      MvPolynomial.pderiv e (taylorPolynomial G K (truncationDegree K η)) +
        MvPolynomial.C (beta K (truncationDegree K η)) := by
    intro e
    unfold surrogate
    rw [if_neg hE, map_add, Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, map_sum]
    congr 1
    simp only [MvPolynomial.pderiv_X, smul_eq_mul]
    rw [Finset.sum_pi_single']
    simp
  rw [evaluate_vertexDerivative, evaluate_vertexDerivative, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [hp, evaluate_add, evaluate_C]
  split_ifs <;> ring

/-- Gradient bound: `0 ≤ (D_z U)(w) ≤ 1 + η` when all weighted degrees are at most `K`. -/
theorem vertexDerivative_surrogate_bounds (G : Main.Graph V E) (hG : IsSimple G)
    (hN : 2 ≤ Fintype.card V) (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (w0 : E → ℝ) (hw0 : ∀ e, 0 < w0 e) (θ : V → ℝ)
    (hdeg : ∀ v, (∑ e, if v ∈ G.ends e then fieldWeights G w0 θ e else 0) ≤ K) (z : V) :
    0 ≤ evaluate (vertexDerivative G z (surrogate G K η)) (fieldWeights G w0 θ) ∧
    evaluate (vertexDerivative G z (surrogate G K η)) (fieldWeights G w0 θ) ≤ 1 + η := by
  classical
  set W := fieldWeights G w0 θ with hWdef
  have hWpos : ∀ e, 0 < W e := fun e => OPTD.fieldWeights_pos G hw0 θ e
  by_cases hE : Fintype.card E = 0
  · have h0 : surrogate G K η = 0 := by unfold surrogate; rw [if_pos hE]
    rw [h0]
    have : evaluate (vertexDerivative G z (0 : Main.Poly E)) W = 0 := by
      rw [evaluate_vertexDerivative]; simp [evaluate_zero]
    rw [this]; constructor <;> linarith
  set m := truncationDegree K η
  set T := taylorPolynomial G K m
  set β : ℝ := (beta K m : ℝ)
  obtain ⟨hβK, -, -⟩ := OPTT.trunc_spec K hK η hη hη1
  have hβ : 0 ≤ β := OPTT.beta_nonneg K hK m
  set y : E → ℝ := fun e => Real.log (W e)
  have hyW : expWeights y = W := by
    funext e; simp only [expWeights, y]; exact Real.exp_log (hWpos e)
  have hyreg : y ∈ degreeRegion G (K : ℝ) := by
    simp only [degreeRegion, Set.mem_ofPred_eq]
    intro v
    refine le_trans (le_of_eq ?_) (hdeg v)
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : v ∈ G.ends e
    · have h' : Incident G v e := h
      rw [if_pos h', if_pos h, ← hyW]; rfl
    · have h' : ¬ Incident G v e := h
      rw [if_neg h', if_neg h]
  set d : E → ℝ := fun e => if z ∈ G.ends e then 1 else 0
  set deg : ℝ := ∑ e, if z ∈ G.ends e then W e else 0
  have hdegK : deg ≤ K := hdeg z
  have hdeg_eq : deg = ∑ e, d e * W e := by
    refine Finset.sum_congr rfl fun e _ => ?_; simp only [d]; split_ifs <;> ring
  -- the curve
  have hcurve : ∀ s : ℝ, fieldWeights G w0 (θ + s • Pi.single z 1) = expWeights (y + s • d) := by
    intro s; funext e
    rw [fieldWeights_shift]
    simp only [expWeights, Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, d]
    rw [Real.exp_add, Real.exp_log (hWpos e)]
  -- derivative of log Z
  have hL := OPTD.hasDerivAt_dual_shift G hw0 θ 0 z
  set Lz := ∑ M, gibbs G (fieldWeights G w0 θ) M * covered G M z
  have hLz0 : 0 ≤ Lz := by
    have hs := OPTD.gibbs_mem_simplex G (fun e => (hWpos e).le)
    exact Finset.sum_nonneg fun M _ => mul_nonneg (hs.1 M) (OPTD.covered_nonneg G M z)
  have hLz1 : Lz ≤ 1 := by
    have hs := OPTD.gibbs_mem_simplex G (fun e => (hWpos e).le)
    calc Lz ≤ ∑ M, gibbs G (fieldWeights G w0 θ) M := by
          refine Finset.sum_le_sum fun M _ => ?_
          have : covered G M z ≤ 1 := by unfold covered; split_ifs <;> norm_num
          nlinarith [hs.1 M]
      _ = 1 := hs.2
  -- derivative of T along the curve
  have hT := hasDerivAt_poly_line G w0 T θ (Pi.single z 1) 0
  have hTsum : (∑ z', (Pi.single z (1 : ℝ) : V → ℝ) z' *
      evaluate (vertexDerivative G z' T) (fieldWeights G w0 (θ + (0 : ℝ) • Pi.single z 1))) =
      evaluate (vertexDerivative G z T) W := by
    rw [Finset.sum_eq_single z]
    · simp [W]
    · intro b _ hb; simp [hb]
    · simp
  rw [hTsum] at hT
  -- derivative of the error function along the curve
  have herr_eq : ∀ s : ℝ, errorFunction G K m (y + s • d) =
      dualObjective G w0 0 (θ + s • Pi.single z 1) - evaluate T (fieldWeights G w0 (θ + s • Pi.single z 1)) := by
    intro s
    unfold errorFunction dualObjective
    rw [hcurve]; ring
  have hline : HasDerivAt (fun s : ℝ => y + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have hE1 : HasDerivAt (fun s : ℝ => errorFunction G K m (y + s • d))
      (fderiv ℝ (errorFunction G K m) y d) 0 := by
    have := (differentiableAt_errorFunction G K m y).hasFDerivAt
    have h2 := this.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
    exact h2
  have hE2 : HasDerivAt (fun s : ℝ => errorFunction G K m (y + s • d))
      ((Lz - 0) - evaluate (vertexDerivative G z T) W) 0 := by
    have := hL.sub hT
    refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
    exact herr_eq s
  have hfd : fderiv ℝ (errorFunction G K m) y d = Lz - evaluate (vertexDerivative G z T) W := by
    rw [hE1.unique hE2]; ring
  -- fderiv as a sum of partials
  have hdsum : d = ∑ e, d e • (Pi.single e (1 : ℝ) : E → ℝ) := by
    funext e'
    simp [Finset.sum_apply, Pi.single_apply]
  have hfd2 : fderiv ℝ (errorFunction G K m) y d = ∑ e, d e * partialR (errorFunction G K m) y e := by
    conv_lhs => rw [hdsum]
    rw [map_sum]
    simp [partialR, map_smul]
  have h33 := (lemma_3_3 G hG hN K hK m y hyreg).2.2
  have hbound : |∑ e, d e * partialR (errorFunction G K m) y e| ≤ β * deg := by
    rw [hdeg_eq, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ => ?_)
    have hd : 0 ≤ d e ∧ d e ≤ 1 := by simp only [d]; split_ifs <;> norm_num
    rw [abs_mul, abs_of_nonneg hd.1]
    have := h33 e
    rw [show Real.exp (y e) = W e from Real.exp_log (hWpos e)] at this
    calc d e * |partialR (errorFunction G K m) y e| ≤ d e * (β * W e) :=
          mul_le_mul_of_nonneg_left this hd.1
      _ = β * (d e * W e) := by ring
  have hU := evaluate_vertexDerivative_surrogate G K η z W hE
  rw [hU]
  have hdeg0 : 0 ≤ deg := Finset.sum_nonneg fun e _ => by split_ifs <;> [exact (hWpos e).le; exact le_rfl]
  have key : evaluate (vertexDerivative G z T) W = Lz - ∑ e, d e * partialR (errorFunction G K m) y e := by
    rw [← hfd2, hfd]; ring
  rw [key]
  have hab := abs_le.1 hbound
  have hβdeg : β * deg ≤ β * K := mul_le_mul_of_nonneg_left hdegK hβ
  constructor <;> nlinarith

lemma log_fieldWeights_mem (G : Main.Graph V E) (K : ℝ) (w0 : E → ℝ) (hw0 : ∀ e, 0 < w0 e)
    (θ : V → ℝ) (hdeg : ∀ v, (∑ e, if v ∈ G.ends e then fieldWeights G w0 θ e else 0) ≤ K) :
    (fun e => Real.log (fieldWeights G w0 θ e)) ∈ degreeRegion G K := by
  classical
  simp only [degreeRegion, Set.mem_ofPred_eq]
  intro v
  refine le_trans (le_of_eq ?_) (hdeg v)
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : v ∈ G.ends e
  · have h' : Incident G v e := h
    rw [if_pos h', if_pos h, Real.exp_log (OPTD.fieldWeights_pos G hw0 θ e)]
  · have h' : ¬ Incident G v e := h
    rw [if_neg h', if_neg h]

lemma log_fieldWeights_line (G : Main.Graph V E) (w0 : E → ℝ) (hw0 : ∀ e, 0 < w0 e)
    (θs θ1 : V → ℝ) (c : ℝ) :
    (fun e => Real.log (fieldWeights G w0 (θs + c • (θ1 - θs)) e)) =
      AffineMap.lineMap (fun e => Real.log (fieldWeights G w0 θs e))
        (fun e => Real.log (fieldWeights G w0 θ1 e)) c := by
  funext e
  rw [AffineMap.lineMap_apply_module']
  simp only [fieldWeights, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  rw [Real.log_mul (hw0 e).ne' (Real.exp_pos _).ne', Real.log_mul (hw0 e).ne' (Real.exp_pos _).ne',
    Real.log_mul (hw0 e).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp, Real.log_exp]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  ring

/-- First-order convexity of the surrogate objective inside the degree region. -/
theorem convex_gradient_ineq (G : Main.Graph V E) (hG : IsSimple G)
    (hN : 2 ≤ Fintype.card V) (K : ℚ) (hK : 1 ≤ K) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1)
    (w0 : E → ℝ) (hw0 : ∀ e, 0 < w0 e) (θ1 θs : V → ℝ)
    (h1 : ∀ v, (∑ e, if v ∈ G.ends e then fieldWeights G w0 θ1 e else 0) ≤ K)
    (hs : ∀ v, (∑ e, if v ∈ G.ends e then fieldWeights G w0 θs e else 0) ≤ K) (t : ℝ) :
    (evaluate (surrogate G K η) (fieldWeights G w0 θ1) - t * ∑ v, θ1 v) -
      (evaluate (surrogate G K η) (fieldWeights G w0 θs) - t * ∑ v, θs v) ≤
    ∑ z, (θ1 z - θs z) *
      (evaluate (vertexDerivative G z (surrogate G K η)) (fieldWeights G w0 θ1) - t) := by
  obtain ⟨c, -, hc⟩ := theorem_3_1_analytic
  have hconv := (hc G hG hN K hK η hη hη1).2.2.1
  set U := surrogate G K η
  set Ys : E → ℝ := fun e => Real.log (fieldWeights G w0 θs e)
  set Y1 : E → ℝ := fun e => Real.log (fieldWeights G w0 θ1 e)
  have hYs := log_fieldWeights_mem G K w0 hw0 θs hs
  have hY1 := log_fieldWeights_mem G K w0 hw0 θ1 h1
  let g : ℝ →ᵃ[ℝ] (E → ℝ) := AffineMap.lineMap Ys Y1
  have h_maps : Set.MapsTo g (Set.Icc 0 1) (degreeRegion G (K : ℝ)) := by
    simpa only [g, Set.mapsTo_iff_image_subset, ← segment_eq_image_lineMap]
      using hconv.1.segment_subset hYs hY1
  have hψ : ConvexOn ℝ (Set.Icc 0 1) ((fun y => evaluate U (expWeights y)) ∘ g) :=
    (hconv.comp_affineMap g).subset h_maps (convex_Icc 0 1)
  set a : V → ℝ := θ1 - θs
  have hψeq : ∀ x : ℝ, ((fun y => evaluate U (expWeights y)) ∘ g) x =
      evaluate U (fieldWeights G w0 (θs + x • a)) := by
    intro x
    simp only [Function.comp, g]
    rw [← log_fieldWeights_line G w0 hw0 θs θ1 x]
    congr 1
    funext e
    exact Real.exp_log (OPTD.fieldWeights_pos G hw0 _ e)
  have hψfun : ((fun y => evaluate U (expWeights y)) ∘ g) =
      fun x : ℝ => evaluate U (fieldWeights G w0 (θs + x • a)) := funext hψeq
  rw [hψfun] at hψ
  have hd := hasDerivAt_poly_line G w0 U θs a 1
  have h1a : θs + (1 : ℝ) • a = θ1 := by simp [a]
  rw [h1a] at hd
  have hsl := hψ.slope_le_of_hasDerivAt (x := 0) (y := 1) (by simp) (by simp) one_pos hd
  rw [slope_def_field] at hsl
  simp only [zero_smul, add_zero, one_smul, sub_zero, div_one] at hsl
  rw [show θs + a = θ1 by simp [a]] at hsl
  have hsum : ∑ z, (θ1 z - θs z) * (evaluate (vertexDerivative G z U) (fieldWeights G w0 θ1) - t) =
      ∑ z, a z * evaluate (vertexDerivative G z U) (fieldWeights G w0 θ1) -
        t * (∑ v, θ1 v - ∑ v, θs v) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [a, Pi.sub_apply]; ring
  rw [hsum]
  linarith

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_mat =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

variable {n : ℕ}

lemma supportGraph_simple (A : Matrix (Fin n) (Fin n) ℝ) : IsSimple (supportGraph A) := by
  intro e f h
  simp only [supportGraph] at h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, _⟩
  · exact Subtype.ext (Prod.ext (Sum.inl_injective h1) (Sum.inr_injective h2))
  · exact absurd h1 (by simp)

lemma card_vertex : Fintype.card (Vertex n) = 2 * n := by
  simp [Vertex]; ring

lemma supportWeights_pos (A : Matrix (Fin n) (Fin n) ℝ) (e : Support A) : 0 < supportWeights A e :=
  e.2

lemma mem_ends_iff (A : Matrix (Fin n) (Fin n) ℝ) (e : Support A) (v : Vertex n) :
    v ∈ (supportGraph A).ends e ↔ v = Sum.inl e.val.1 ∨ v = Sum.inr e.val.2 := by
  simp [supportGraph, Sym2.mem_iff]

lemma sum_ends_eq (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (e : Support A) :
    ∑ u ∈ ((supportGraph A).ends e).toFinset, θ u = θ (Sum.inl e.val.1) + θ (Sum.inr e.val.2) := by
  have : ((supportGraph A).ends e).toFinset = {Sum.inl e.val.1, Sum.inr e.val.2} := by
    ext u; simp [mem_ends_iff]
  rw [this, Finset.sum_pair (by simp)]

lemma fieldWeights_apply (A : Matrix (Fin n) (Fin n) ℝ) (θ : Vertex n → ℝ) (e : Support A) :
    fieldWeights (supportGraph A) (supportWeights A) θ e =
      A e.val.1 e.val.2 * Real.exp (θ (Sum.inl e.val.1) + θ (Sum.inr e.val.2)) := by
  unfold fieldWeights; rw [sum_ends_eq]; rfl

/-- Sums over support edges as sums over all index pairs. -/
lemma sum_support (A : Matrix (Fin n) (Fin n) ℝ) (F : Fin n × Fin n → ℝ) :
    ∑ e : Support A, F e.val = ∑ p : Fin n × Fin n, if 0 < A p.1 p.2 then F p else 0 := by
  classical
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (by simp) F).symm

lemma pairWeight_eq (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (v z : Vertex n) :
    pairWeight C x v z = pairWeight C (fun _ => 1) v z * x v * x z := by
  rcases v with i | j <;> rcases z with k | l <;> simp [pairWeight] <;> ring

lemma sum_pairWeight (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (v : Vertex n) :
    ∑ z, pairWeight C x v z = degreeQ C x v := by
  rcases v with i | j <;> simp [Fintype.sum_sum_type, pairWeight, degreeQ]

/-- Weighted degree in terms of matrix entries. -/
lemma degree_real (C : Matrix (Fin n) (Fin n) ℚ) (hC : ∀ i j, 0 ≤ C i j) (θ : Vertex n → ℝ)
    (v : Vertex n) :
    (∑ e : Support (realMatrix C), if v ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ e else 0) =
      ∑ z, (pairWeight C (fun _ => 1) v z : ℝ) * Real.exp (θ v + θ z) := by
  classical
  simp only [fieldWeights_apply, mem_ends_iff]
  rw [sum_support (realMatrix C) (fun p => if v = Sum.inl p.1 ∨ v = Sum.inr p.2 then
    realMatrix C p.1 p.2 * Real.exp (θ (Sum.inl p.1) + θ (Sum.inr p.2)) else 0)]
  rw [Fintype.sum_prod_type]
  have hz : ∀ i j, (if 0 < realMatrix C i j then
      (if v = Sum.inl i ∨ v = Sum.inr j then
        realMatrix C i j * Real.exp (θ (Sum.inl i) + θ (Sum.inr j)) else 0) else 0) =
      (if v = Sum.inl i ∨ v = Sum.inr j then
        realMatrix C i j * Real.exp (θ (Sum.inl i) + θ (Sum.inr j)) else 0) := by
    intro i j
    split_ifs with h1 h2 <;> try rfl
    have : realMatrix C i j = 0 := le_antisymm (not_lt.1 h1) (by simp [realMatrix, hC i j])
    rw [this, zero_mul]
  simp only [hz]
  rcases v with a | b
  · simp only [Fintype.sum_sum_type, pairWeight, reduceCtorEq, false_or, Sum.inl.injEq]
    simp [realMatrix, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp only [Fintype.sum_sum_type, pairWeight, reduceCtorEq, or_false, Sum.inr.injEq]
    rw [Finset.sum_comm]
    simp [realMatrix, Finset.sum_ite_eq, Finset.sum_ite_eq', add_comm]

/-- Multiplicative coordinates. -/
noncomputable def logCoord (x : Vertex n → ℚ) : Vertex n → ℝ := fun v => Real.log (x v : ℝ)

lemma exp_logCoord (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) (v : Vertex n) :
    Real.exp (logCoord x v) = (x v : ℝ) :=
  Real.exp_log (by exact_mod_cast hx v)

lemma degree_x (C : Matrix (Fin n) (Fin n) ℚ) (hC : ∀ i j, 0 ≤ C i j) (x : Vertex n → ℚ)
    (hx : ∀ v, 0 < x v) (v : Vertex n) :
    (∑ e : Support (realMatrix C), if v ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x) e
          else 0) = (degreeQ C x v : ℝ) := by
  rw [degree_real C hC, ← sum_pairWeight, Rat.cast_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Real.exp_add, exp_logCoord x hx, exp_logCoord x hx, pairWeight_eq C x v z]
  push_cast; ring

lemma fieldWeights_x (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) :
    fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x) =
      fun e => (fieldWeightsQ C x e : ℝ) := by
  funext e
  rw [fieldWeights_apply, Real.exp_add, exp_logCoord x hx, exp_logCoord x hx]
  simp [fieldWeightsQ, realMatrix]; ring

lemma prod_x (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) :
    ((∏ z, x z : ℚ) : ℝ) = Real.exp (∑ z, logCoord x z) := by
  rw [Real.exp_sum, Rat.cast_prod]
  exact Finset.prod_congr rfl fun z _ => (exp_logCoord x hx z).symm

/-- Sum of all edge weights equals the sum of row degrees. -/
lemma sum_weights_rows (A : Matrix (Fin n) (Fin n) ℝ) (W : Support A → ℝ) :
    ∑ e, W e = ∑ i : Fin n, ∑ e, (if (Sum.inl i : Vertex n) ∈ (supportGraph A).ends e then W e else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [mem_ends_iff, Sum.inl.injEq, reduceCtorEq, or_false]
  rw [Finset.sum_ite_eq']; simp

/-- `Z ≤ exp(Σ w_e)` for nonnegative weights. -/
lemma Z_le_exp_sum {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Main.Graph V E) (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) : Z G w ≤ Real.exp (∑ e, w e) := by
  classical
  rw [OPTD.Z_eq_sum]
  calc ∑ M : Matching G, matchingWeight G w M
      = ∑ S ∈ Finset.univ.filter (fun S : Finset E => EdmondsMatching65.Polyhedron.IsMatching G S),
          ∏ e ∈ S, w e := by
        unfold matchingWeight
        exact Finset.sum_subtype _ (by simp) (fun S => ∏ e ∈ S, w e) |>.symm
    _ ≤ ∑ S ∈ (Finset.univ : Finset E).powerset, ∏ e ∈ S, w e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (by intro S _; simp) ?_
        intro S _ _; exact Finset.prod_nonneg fun e _ => hw e
    _ = ∏ e, (1 + w e) := (Finset.prod_one_add _).symm
    _ ≤ ∏ e, Real.exp (w e) := by
        refine Finset.prod_le_prod (fun e _ => by linarith [hw e]) fun e _ => ?_
        linarith [Real.add_one_le_exp (w e)]
    _ = Real.exp (∑ e, w e) := (Real.exp_sum _ _).symm

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_round =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

lemma roundDown_bounds (q : ℚ) (P : ℕ) : q - 1 / 2 ^ P < roundDown q P ∧ roundDown q P ≤ q := by
  unfold roundDown
  have h2 : (0 : ℚ) < 2 ^ P := by positivity
  constructor
  · rw [lt_div_iff₀ h2, sub_mul, one_div, inv_mul_cancel₀ h2.ne']
    have := Int.lt_floor_add_one (q * 2 ^ P)
    linarith
  · rw [div_le_iff₀ h2]
    exact Int.floor_le _

lemma clipX_bounds (R : ℕ) (q : ℚ) : 1 / (2 : ℚ) ^ (2 * R) ≤ clipX R q ∧ clipX R q ≤ 2 ^ (2 * R) := by
  unfold clipX
  have h1 : 1 / (2 : ℚ) ^ (2 * R) ≤ 2 ^ (2 * R) := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [one_le_pow₀ (M₀ := ℚ) (a := 2) (by norm_num) (n := 2 * R)]
  constructor
  · exact le_min h1 (le_max_left _ _)
  · exact min_le_left _ _

lemma log_two_pow (R : ℕ) : Real.log ((2 : ℝ) ^ (2 * R)) = 2 * R * Real.log 2 := by
  rw [Real.log_pow]; push_cast; ring

lemma log_inv_two_pow (R : ℕ) : Real.log (1 / (2 : ℝ) ^ (2 * R)) = -(2 * R * Real.log 2) := by
  rw [one_div, Real.log_inv, log_two_pow]

/-- Clipping in multiplicative coordinates is the projection onto `[-B, B]` in logarithmic
coordinates, hence non-expansive towards points of `[-B, B]`. -/
lemma log_clipX (R : ℕ) (q : ℚ) (hq : 0 < q) (θs : ℝ)
    (hθs : |θs| ≤ 2 * R * Real.log 2) :
    |Real.log (clipX R q : ℝ) - θs| ≤ |Real.log (q : ℝ) - θs| ∧
      |Real.log (clipX R q : ℝ)| ≤ 2 * R * Real.log 2 := by
  set B := 2 * (R : ℝ) * Real.log 2 with hBdef
  have hB : 0 ≤ B := by positivity
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hc : ((clipX R q : ℚ) : ℝ) = min ((2 : ℝ) ^ (2 * R)) (max (1 / (2 : ℝ) ^ (2 * R)) (q : ℝ)) := by
    unfold clipX; push_cast; rfl
  have hlo : (0 : ℝ) < 1 / (2 : ℝ) ^ (2 * R) := by positivity
  have hle : 1 / (2 : ℝ) ^ (2 * R) ≤ (2 : ℝ) ^ (2 * R) := by
    have := (clipX_bounds R 0)
    have h1 : ((1 / (2 : ℚ) ^ (2 * R) : ℚ) : ℝ) ≤ ((2 : ℚ) ^ (2 * R) : ℚ) := by
      exact_mod_cast le_trans this.1 this.2
    push_cast at h1; exact h1
  rw [hc]
  have hθ := abs_le.1 hθs
  by_cases h1 : (q : ℝ) ≤ 1 / (2 : ℝ) ^ (2 * R)
  · rw [max_eq_left h1, min_eq_right hle, log_inv_two_pow, ← hBdef]
    have : Real.log q ≤ -B := by rw [hBdef, ← log_inv_two_pow]; exact Real.log_le_log hqr h1
    refine ⟨?_, by rw [abs_neg, abs_of_nonneg hB]⟩
    rw [abs_of_nonpos (by linarith : -B - θs ≤ 0), abs_of_nonpos (by linarith : Real.log q - θs ≤ 0)]
    linarith
  · push Not at h1
    rw [max_eq_right h1.le]
    by_cases h2 : (q : ℝ) ≤ (2 : ℝ) ^ (2 * R)
    · rw [min_eq_right h2]
      have hl1 : -B < Real.log q := by rw [hBdef, ← log_inv_two_pow]; exact Real.log_lt_log hlo h1
      have hl2 : Real.log q ≤ B := by rw [hBdef, ← log_two_pow]; exact Real.log_le_log hqr h2
      exact ⟨le_rfl, abs_le.2 ⟨hl1.le, hl2⟩⟩
    · push Not at h2
      rw [min_eq_left h2.le, log_two_pow, ← hBdef]
      have : B < Real.log q := by rw [hBdef, ← log_two_pow]; exact Real.log_lt_log (by positivity) h2
      constructor
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonneg hB]

lemma log_one_sub_bound (z : ℝ) (hz : |z| ≤ 1 / 2) : |Real.log (1 - z) + z| ≤ 2 * z ^ 2 := by
  have hz' := abs_le.1 hz
  have hpos : 0 < 1 - z := by linarith
  have hup : Real.log (1 - z) ≤ -z := by
    have := Real.log_le_sub_one_of_pos hpos; linarith
  have hlow : 1 - (1 - z)⁻¹ ≤ Real.log (1 - z) := Real.one_sub_inv_le_log_of_pos hpos
  have hlow2 : -z - 2 * z ^ 2 ≤ 1 - (1 - z)⁻¹ := by
    rw [show 1 - (1 - z)⁻¹ = -z / (1 - z) by field_simp; ring]
    rw [le_div_iff₀ hpos]
    nlinarith [sq_nonneg z]
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg z]

/-- One coordinate of the step. -/
lemma coord_step (B θs θ θ' γ γt ε h : ℝ) (hθ : |θ| ≤ B) (hθs : |θs| ≤ B) (hγ : |γ| ≤ 1)
    (hγt1 : γ - ε ≤ γt) (hγt2 : γt ≤ γ) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hh : 0 < h) (hh1 : h ≤ 1 / 64)
    (hθ' : |θ' - θs| ≤ |θ + Real.log (1 - h * γt) - θs|) :
    (θ' - θs) ^ 2 ≤ (θ - θs) ^ 2 - 2 * h * (θ - θs) * γ + 4 * h * B * ε + 32 * B * h ^ 2 + 9 * h ^ 2 := by
  have hγ' := abs_le.1 hγ
  have hγtb : |γt| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hz : |h * γt| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_pos hh]
    calc h * |γt| ≤ (1 / 64) * 2 := mul_le_mul hh1 hγtb (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 := by norm_num
  set r := Real.log (1 - h * γt) + h * γt with hr
  have hrb : |r| ≤ 8 * h ^ 2 := by
    have := log_one_sub_bound (h * γt) hz
    have h2 : (h * γt) ^ 2 ≤ 4 * h ^ 2 := by
      have hg4 : γt ^ 2 ≤ 4 := by rw [← sq_abs]; nlinarith [abs_nonneg γt]
      rw [mul_pow]; nlinarith [sq_nonneg h]
    linarith
  set a := θ - θs
  have ha : |a| ≤ 2 * B := by
    calc |a| ≤ |θ| + |θs| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hsq : (θ' - θs) ^ 2 ≤ (a + Real.log (1 - h * γt)) ^ 2 := by
    rw [← sq_abs, ← sq_abs (a + _)]
    have : θ + Real.log (1 - h * γt) - θs = a + Real.log (1 - h * γt) := by simp [a]; ring
    rw [this] at hθ'
    exact pow_le_pow_left₀ (abs_nonneg _) hθ' 2
  have hl : Real.log (1 - h * γt) = -h * γt + r := by simp [r]
  rw [hl] at hsq
  -- expand
  have hab := abs_le.1 ha
  have hrab := abs_le.1 hrb
  have e1 : (a + (-h * γt + r)) ^ 2 = a ^ 2 - 2 * h * a * γ + 2 * h * a * (γ - γt) + 2 * a * r +
      (-h * γt + r) ^ 2 := by ring
  rw [e1] at hsq
  have t1 : 2 * h * a * (γ - γt) ≤ 4 * h * B * ε := by
    have : a * (γ - γt) ≤ 2 * B * ε := by
      calc a * (γ - γt) ≤ |a * (γ - γt)| := le_abs_self _
        _ = |a| * (γ - γt) := by rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ γ - γt by linarith)]
        _ ≤ 2 * B * ε := mul_le_mul ha (by linarith) (by linarith) (by linarith [abs_nonneg a])
    nlinarith
  have t2 : 2 * a * r ≤ 32 * B * h ^ 2 := by
    have : a * r ≤ |a| * |r| := by rw [← abs_mul]; exact le_abs_self _
    have : |a| * |r| ≤ 2 * B * (8 * h ^ 2) := mul_le_mul ha hrb (abs_nonneg _) (by linarith [abs_nonneg a])
    nlinarith
  have t3 : (-h * γt + r) ^ 2 ≤ 9 * h ^ 2 := by
    have hb : |-h * γt + r| ≤ 3 * h := by
      calc |-h * γt + r| ≤ |-h * γt| + |r| := abs_add_le _ _
        _ ≤ 2 * h + 8 * h ^ 2 := by
          rw [neg_mul, abs_neg, abs_mul, abs_of_pos hh]
          nlinarith [abs_nonneg γt]
        _ ≤ 3 * h := by nlinarith
    calc (-h * γt + r) ^ 2 = |-h * γt + r| ^ 2 := (sq_abs _).symm
      _ ≤ (3 * h) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
      _ = 9 * h ^ 2 := by ring
  linarith

/-- Jensen's inequality for `exp(-·)`. -/
lemma exp_neg_jensen {ι : Type} (s : Finset ι) (q L : ι → ℝ) (hq : ∀ i ∈ s, 0 ≤ q i)
    (hq1 : ∑ i ∈ s, q i = 1) :
    Real.exp (-(∑ i ∈ s, q i * L i)) ≤ ∑ i ∈ s, q i * Real.exp (-L i) := by
  have h := convexOn_exp.map_sum_le hq hq1 (p := fun i => -L i) (fun i _ => Set.mem_univ _)
  simp only [smul_eq_mul] at h
  calc Real.exp (-(∑ i ∈ s, q i * L i)) = Real.exp (∑ i ∈ s, q i * -L i) := by
        congr 1; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := h

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_param =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

lemma eta_eq (s : ℕ) : (eta s : ℝ) = 1 / (16 * 2 ^ s) := by
  unfold eta alpha; push_cast; field_simp

lemma eta_pos (s : ℕ) : 0 < (eta s : ℝ) := by rw [eta_eq]; positivity

lemma two_pow_ge (s : ℕ) (hs : 2 ≤ s) : (4 : ℝ) ≤ 2 ^ s := by
  calc (4 : ℝ) = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ s := pow_le_pow_right₀ (by norm_num) hs

lemma eta_le (s : ℕ) (hs : 2 ≤ s) : (eta s : ℝ) ≤ 1 / 64 := by
  rw [eta_eq, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [two_pow_ge s hs]

lemma delta_eq (s : ℕ) : (delta s : ℝ) = (eta s : ℝ) / (s + 1) := by
  unfold delta; push_cast; rfl

lemma delta_pos (s : ℕ) : 0 < (delta s : ℝ) := by rw [delta_eq]; have := eta_pos s; positivity

lemma delta_le (s : ℕ) (hs : 2 ≤ s) : (delta s : ℝ) ≤ (eta s : ℝ) / 3 := by
  rw [delta_eq]
  have h2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs' : (3 : ℝ) ≤ s + 1 := by linarith
  exact div_le_div_of_nonneg_left (eta_pos s).le (by norm_num) hs'

lemma t_eq (s : ℕ) : (targetMarginal s : ℝ) = 1 - (delta s : ℝ) := by
  unfold targetMarginal; push_cast; rfl

lemma K_eq (s : ℕ) : (degreeCutoff s : ℝ) = 4 / (delta s : ℝ) ^ 2 := by
  unfold degreeCutoff; push_cast; rfl

lemma delta_small (s : ℕ) (hs : 2 ≤ s) : (delta s : ℝ) ≤ 1 / 192 := by
  have := delta_le s hs; have := eta_le s hs; linarith

lemma K_ge (s : ℕ) (hs : 2 ≤ s) : (1 : ℝ) ≤ degreeCutoff s := by
  rw [K_eq, le_div_iff₀ (by have := delta_pos s; positivity)]
  have h1 := delta_small s hs; have h0 := delta_pos s
  nlinarith

lemma K_ge_q (s : ℕ) (hs : 2 ≤ s) : (1 : ℚ) ≤ degreeCutoff s := by
  have := K_ge s hs; exact_mod_cast this

lemma t_pos (s : ℕ) (hs : 2 ≤ s) : 0 < (targetMarginal s : ℝ) := by
  rw [t_eq]; have := delta_small s hs; linarith

lemma t_lt_one (s : ℕ) : (targetMarginal s : ℝ) < 1 := by
  rw [t_eq]; have := delta_pos s; linarith

lemma t_div_le (s : ℕ) :
    (targetMarginal s : ℝ) / (1 - (targetMarginal s : ℝ)) ^ 2 ≤ 1 / (delta s : ℝ) ^ 2 := by
  rw [t_eq, sub_sub_cancel]
  have := delta_pos s
  apply div_le_div_of_nonneg_right (by linarith) (by positivity)

lemma alpha_eq (s : ℕ) : (alpha s : ℝ) = 16 * (eta s : ℝ) := by
  unfold eta; push_cast; ring

/-- The entropy term is small: `2 h(t) + 2η ≤ 16 η t`. -/
lemma entropy_bound (s : ℕ) (hs : 2 ≤ s) :
    2 * binaryEntropy (targetMarginal s : ℝ) + 2 * (eta s : ℝ) ≤
      16 * (eta s : ℝ) * (targetMarginal s : ℝ) := by
  set δ := (delta s : ℝ)
  set η := (eta s : ℝ)
  have hδ0 : 0 < δ := delta_pos s
  have hδs : δ ≤ 1 / 192 := delta_small s hs
  have hη0 : 0 < η := eta_pos s
  have hδη : δ = η / (s + 1) := delta_eq s
  have hs1 : (0 : ℝ) < s + 1 := by positivity
  have hηδ : η = δ * (s + 1) := by rw [hδη]; field_simp
  unfold binaryEntropy
  rw [t_eq, sub_sub_cancel]
  -- negMulLog (1 - δ) ≤ δ
  have h1 : Real.negMulLog (1 - δ) ≤ δ := by
    unfold Real.negMulLog
    have hp : 0 < 1 - δ := by linarith
    have := Real.one_sub_inv_le_log_of_pos hp
    have e : (1 - δ) * (1 - (1 - δ)⁻¹) = -δ := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left this hp.le]
  -- negMulLog δ ≤ δ (1.7 s + 2.8 + s)
  have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hlogδ : -Real.log δ ≤ (s + 4) * 0.7 + s := by
    have hδ' : δ = 1 / (16 * 2 ^ s * (s + 1)) := by
      rw [hδη, show η = 1 / (16 * 2 ^ s) from eta_eq s]; field_simp
    rw [hδ', one_div, Real.log_inv, neg_neg, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow,
      show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hs1
    push_cast
    nlinarith [Real.log_pos (show (1 : ℝ) < 2 by norm_num)]
  have h2 : Real.negMulLog δ ≤ δ * ((s + 4) * 0.7 + s) := by
    unfold Real.negMulLog
    nlinarith
  have hsr : (0 : ℝ) ≤ s := by positivity
  rw [hηδ]
  nlinarith [mul_le_mul_of_nonneg_left hδs (by positivity : (0 : ℝ) ≤ δ * (s + 1))]

lemma boxRadius_eq (n p s : ℕ) :
    (boxRadius n p s : ℝ) = 2 * (n : ℝ) ^ 2 * (n + p) / (delta s : ℝ) := by
  unfold boxRadius; push_cast; rfl

lemma boxRadius_pos (n p s : ℕ) (hn : 1 ≤ n) : 0 < (boxRadius n p s : ℝ) := by
  rw [boxRadius_eq]
  have := delta_pos s
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  positivity

lemma boxRadius_le_boxInt (n p s : ℕ) : (boxRadius n p s : ℝ) ≤ boxInt n p s := by
  unfold boxInt
  have := Nat.le_ceil (boxRadius n p s)
  exact_mod_cast this

lemma boxInt_pos (n p s : ℕ) (hn : 1 ≤ n) : 1 ≤ boxInt n p s := by
  have h1 := boxRadius_pos n p s hn
  have h2 := boxRadius_le_boxInt n p s
  have : (0 : ℝ) < boxInt n p s := lt_of_lt_of_le h1 h2
  exact_mod_cast this

lemma log_two_bounds : 0.69 < Real.log 2 ∧ Real.log 2 < 0.7 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩

lemma prec_le (n p s : ℕ) :
    (768 * 2 ^ s * n * boxInt n p s : ℝ) * (1 / 2 ^ gradPrec n p s) ≤ 1 := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (768 * 2 ^ s * n * boxInt n p s)
  have h' : (768 * 2 ^ s * n * boxInt n p s : ℝ) ≤ 2 ^ gradPrec n p s := by
    unfold gradPrec; exact_mod_cast h
  rw [mul_one_div, div_le_one (by positivity)]
  exact h'

lemma step_le (n p s : ℕ) :
    (64 * 2 ^ s * (108 * n * boxInt n p s + 32 * n) : ℝ) * (1 / 2 ^ stepExp n p s) ≤ 1 := by
  have h := Nat.le_pow_clog (by norm_num : 1 < 2) (64 * 2 ^ s * (108 * n * boxInt n p s + 32 * n))
  have h' : (64 * 2 ^ s * (108 * n * boxInt n p s + 32 * n) : ℝ) ≤ 2 ^ stepExp n p s := by
    unfold stepExp; exact_mod_cast h
  rw [mul_one_div, div_le_one (by positivity)]
  exact h'

lemma step_small (n p s : ℕ) (hn : 1 ≤ n) : (1 / 2 ^ stepExp n p s : ℝ) ≤ 1 / 64 := by
  have h := step_le n p s
  have hR := boxInt_pos n p s hn
  have hR' : (1 : ℝ) ≤ boxInt n p s := by exact_mod_cast hR
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2s : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hbig : (64 : ℝ) ≤ 64 * 2 ^ s * (108 * n * boxInt n p s + 32 * n) := by
    have : (1 : ℝ) ≤ 108 * n * boxInt n p s + 32 * n := by nlinarith
    nlinarith
  have hpos : (0 : ℝ) < 1 / 2 ^ stepExp n p s := by positivity
  nlinarith

/-- The error terms of one round are at most `h η / 2`. -/
lemma round_error (n p s : ℕ) (hn : 1 ≤ n) :
    let R : ℝ := boxInt n p s
    let B : ℝ := 2 * R * Real.log 2
    let h : ℝ := 1 / 2 ^ stepExp n p s
    let ε : ℝ := 1 / 2 ^ gradPrec n p s
    (2 * n : ℝ) * (4 * h * B * ε + 32 * B * h ^ 2 + 9 * h ^ 2) ≤ h * (eta s : ℝ) / 2 := by
  intro R B h ε
  have hR : (1 : ℝ) ≤ R := by simp only [R]; exact_mod_cast boxInt_pos n p s hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := log_two_bounds
  have hB : B ≤ 1.4 * R := by simp only [B]; nlinarith
  have hB0 : 0 ≤ B := by simp only [B]; nlinarith
  have hh : 0 < h := by positivity
  have hε : 0 < ε := by positivity
  set E : ℝ := 2 ^ s
  have hE : 0 < E := by positivity
  have hpe : (768 * E * n * R) * ε ≤ 1 := prec_le n p s
  have hst : (64 * E * (108 * n * R + 32 * n)) * h ≤ 1 := step_le n p s
  have hη := eta_eq s
  -- term 1
  have t1 : (2 * n : ℝ) * (4 * h * B * ε) ≤ h * (1 / (16 * E)) / 4 := by
    have : (2 * n : ℝ) * (4 * B * ε) ≤ 11.2 * (n * R * ε) := by
      nlinarith [mul_le_mul_of_nonneg_left hB (by positivity : (0:ℝ) ≤ 8 * n * ε)]
    have h2 := hpe
    have : 11.2 * (n * R * ε) ≤ (1 / (16 * E)) / 4 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      nlinarith
    nlinarith
  have t2 : (2 * n : ℝ) * (32 * B * h ^ 2 + 9 * h ^ 2) ≤ h * (1 / (16 * E)) / 4 := by
    have h3 := hst
    have : (2 * n : ℝ) * (32 * B + 9) ≤ 108 * n * R + 32 * n := by nlinarith
    have h4 : (2 * n : ℝ) * (32 * B * h ^ 2 + 9 * h ^ 2) = h * ((2 * n : ℝ) * (32 * B + 9) * h) := by ring
    rw [h4, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ hh.le
    rw [div_div, le_div_iff₀ (by positivity)]
    nlinarith
  rw [hη]
  nlinarith

lemma rounds_large (n p s : ℕ) :
    4 * (n : ℝ) * (boxRadius n p s : ℝ) ^ 2 <
      (rounds n p s : ℝ) * (1 / 2 ^ stepExp n p s) * (eta s : ℝ) := by
  unfold rounds
  set X : ℚ := 4 * (n : ℚ) * boxRadius n p s ^ 2 * 2 ^ stepExp n p s * (16 * 2 ^ s)
  have hX : ((X : ℚ) : ℝ) ≤ (⌈X⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil X
  have hX' : ((X : ℚ) : ℝ) = 4 * (n : ℝ) * (boxRadius n p s : ℝ) ^ 2 * 2 ^ stepExp n p s * (16 * 2 ^ s) := by
    simp [X]
  rw [hX'] at hX
  rw [eta_eq]
  push_cast
  have h2 : (0 : ℝ) < 2 ^ stepExp n p s := by positivity
  have h3 : (0 : ℝ) < 16 * 2 ^ s := by positivity
  rw [show ((⌈X⌉₊ : ℝ) + 1) * (1 / 2 ^ stepExp n p s) * (1 / (16 * 2 ^ s)) =
    ((⌈X⌉₊ : ℝ) + 1) / (2 ^ stepExp n p s * (16 * 2 ^ s)) by field_simp]
  rw [lt_div_iff₀ (by positivity)]
  nlinarith

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_step =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

variable {n : ℕ}

lemma mem_vertexList (v : Vertex n) : v ∈ vertexList n := by
  rcases v with i | j <;> simp [vertexList, List.mem_ofFn]

lemma correction_none {C : Matrix (Fin n) (Fin n) ℚ} {s : ℕ} {x : Vertex n → ℚ}
    (h : correction C s x = none) (v : Vertex n) : degreeQ C x v ≤ 3 * degreeCutoff s / 8 := by
  unfold correction at h
  rw [List.find?_eq_none] at h
  have := h v (mem_vertexList v)
  simpa using this

lemma correction_some {C : Matrix (Fin n) (Fin n) ℚ} {s : ℕ} {x : Vertex n → ℚ} {v : Vertex n}
    (h : correction C s x = some v) : 3 * degreeCutoff s / 8 < degreeQ C x v := by
  have := List.find?_some h
  simpa using this

lemma pairWeight_nonneg (C : Matrix (Fin n) (Fin n) ℚ) (hC : ∀ i j, 0 ≤ C i j) (x : Vertex n → ℚ)
    (hx : ∀ v, 0 < x v) (v z : Vertex n) : 0 ≤ pairWeight C x v z := by
  rcases v with i | j <;> rcases z with k | l <;> simp only [pairWeight, le_refl] <;>
    exact mul_nonneg (mul_nonneg (hC _ _) (hx _).le) (hx _).le

lemma pairWeight_le (C : Matrix (Fin n) (Fin n) ℚ) (hC : ∀ i j, 0 ≤ C i j) (x : Vertex n → ℚ)
    (hx : ∀ v, 0 < x v) (v z : Vertex n) : pairWeight C x v z ≤ degreeQ C x v := by
  rw [← sum_pairWeight]
  exact Finset.single_le_sum (fun z _ => pairWeight_nonneg C hC x hx v z) (Finset.mem_univ z)

lemma pairWeight_self (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (v : Vertex n) :
    pairWeight C x v v = 0 := by
  rcases v with i | j <;> rfl

/-- Basic facts about the instance. -/
structure Inst (n p s : ℕ) (C : Matrix (Fin n) (Fin n) ℚ) : Prop where
  hn : 2 ≤ n
  hs : 2 ≤ s
  hC : RoundedData C p

namespace Inst
variable {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ}

lemma nonneg (I : Inst n p s C) (i j : Fin n) : 0 ≤ C i j := (I.hC.1 i j).1

lemma n_pos (I : Inst n p s C) : 1 ≤ n := le_trans (by norm_num) I.hn

lemma card2 (I : Inst n p s C) : 2 ≤ Fintype.card (Vertex n) := by
  rw [card_vertex]; have := I.hn; omega

lemma K_pos (I : Inst n p s C) : (0 : ℚ) < degreeCutoff s := lt_of_lt_of_le one_pos (K_ge_q s I.hs)

lemma eta_le_one (I : Inst n p s C) : (eta s : ℝ) ≤ 1 := by
  have := eta_le s I.hs; linarith

end Inst

/-- In the main branch the weighted degrees are at most `K`. -/
lemma degrees_le_K {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) (x : Vertex n → ℚ)
    (hx : ∀ v, 0 < x v) (hcor : correction C s x = none) (v : Vertex n) :
    (∑ e : Support (realMatrix C), if v ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x) e
          else 0) ≤ (3 * degreeCutoff s / 8 : ℚ) := by
  rw [degree_x C I.nonneg x hx]
  exact_mod_cast correction_none hcor v

lemma degrees_le_K' {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) (x : Vertex n → ℚ)
    (hx : ∀ v, 0 < x v) (hcor : correction C s x = none) (v : Vertex n) :
    (∑ e : Support (realMatrix C), if v ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x) e
          else 0) ≤ (degreeCutoff s : ℝ) := by
  refine (degrees_le_K I x hx hcor v).trans ?_
  have := I.K_pos
  have : (3 * degreeCutoff s / 8 : ℚ) ≤ degreeCutoff s := by linarith
  exact_mod_cast this

lemma grad_none_real {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (x : Vertex n → ℚ)
    (hx : ∀ v, 0 < x v) (hcor : correction C s x = none) (z : Vertex n) :
    ((gradientQ C s x z : ℚ) : ℝ) =
      evaluate (vertexDerivative (supportGraph (realMatrix C)) z (matrixSurrogate C s))
        (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x)) -
        (targetMarginal s : ℝ) := by
  simp only [gradientQ, hcor]
  push_cast
  rw [evaluate_cast, fieldWeights_x C x hx]

lemma grad_bound {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) (x : Vertex n → ℚ)
    (hx : ∀ v, 0 < x v) (z : Vertex n) : |((gradientQ C s x z : ℚ) : ℝ)| ≤ 1 := by
  cases hcor : correction C s x with
  | none =>
    rw [grad_none_real (p := p) x hx hcor z]
    have hb := vertexDerivative_surrogate_bounds (supportGraph (realMatrix C))
      (supportGraph_simple _) I.card2 (degreeCutoff s) (K_ge_q s I.hs) (eta s : ℝ) (eta_pos s)
      I.eta_le_one (supportWeights (realMatrix C)) (supportWeights_pos _) (logCoord x)
      (degrees_le_K' I x hx hcor) z
    have ht := t_eq s
    have hδ := delta_le s I.hs
    have hδ0 := delta_pos s
    have he := eta_le s I.hs
    rw [abs_le]
    unfold matrixSurrogate
    constructor <;> linarith [hb.1, hb.2]
  | some v =>
    have hd := correction_some hcor
    have hdpos : 0 < degreeQ C x v := lt_trans (by have := I.K_pos; positivity) hd
    simp only [gradientQ, hcor]
    split_ifs
    · simp
    · have h0 := pairWeight_nonneg C I.nonneg x hx v z
      have h1 := pairWeight_le C I.nonneg x hx v z
      have ha : 0 ≤ pairWeight C x v z / degreeQ C x v := div_nonneg h0 hdpos.le
      have hb : pairWeight C x v z / degreeQ C x v ≤ 1 := (div_le_one hdpos).2 h1
      rw [abs_le]; constructor
      · have : (0 : ℝ) ≤ ((pairWeight C x v z / degreeQ C x v : ℚ) : ℝ) := by exact_mod_cast ha
        linarith
      · exact_mod_cast hb

lemma optStep_x {p s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (st : OptState n) :
    (optStep C p s st).x = fun z => clipX (boxInt n p s) (st.x z *
      (1 - 1 / 2 ^ stepExp n p s * roundDown (gradientQ C s st.x z) (gradPrec n p s))) := by
  unfold optStep; split <;> rfl

lemma optStep_best_some {p s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (st : OptState n) (v : Vertex n)
    (h : correction C s st.x = some v) : (optStep C p s st).best = st.best := by
  unfold optStep; rw [h]

lemma optStep_best_none {p s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (st : OptState n)
    (h : correction C s st.x = none) :
    (optStep C p s st).best = some (match st.best with
      | none => expUpper n s (evalQ (matrixSurrogate C s) (fieldWeightsQ C st.x)) / ∏ z, st.x z
      | some b => min b (expUpper n s (evalQ (matrixSurrogate C s) (fieldWeightsQ C st.x)) /
          ∏ z, st.x z)) := by
  unfold optStep; rw [h]; rfl

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_desc =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

variable {n : ℕ}

/-- Box invariant for the multiplicative coordinates. -/
def BoxInv (R : ℕ) (x : Vertex n → ℚ) : Prop :=
  ∀ z, 1 / (2 : ℚ) ^ (2 * R) ≤ x z ∧ x z ≤ 2 ^ (2 * R)

lemma BoxInv.pos {R : ℕ} {x : Vertex n → ℚ} (h : BoxInv R x) (z : Vertex n) : 0 < x z :=
  lt_of_lt_of_le (by positivity) (h z).1

lemma BoxInv.log_bound {R : ℕ} {x : Vertex n → ℚ} (h : BoxInv R x) (z : Vertex n) :
    |logCoord x z| ≤ 2 * R * Real.log 2 := by
  have h1 : ((1 / (2 : ℚ) ^ (2 * R) : ℚ) : ℝ) ≤ (x z : ℝ) := by exact_mod_cast (h z).1
  have h2 : (x z : ℝ) ≤ ((2 : ℚ) ^ (2 * R) : ℚ) := by exact_mod_cast (h z).2
  push_cast at h1 h2
  have hl1 := Real.log_le_log (by positivity) h1
  have hl2 := Real.log_le_log (lt_of_lt_of_le (by positivity) h1) h2
  rw [log_inv_two_pow] at hl1
  rw [log_two_pow] at hl2
  rw [abs_le]; exact ⟨hl1, hl2⟩

lemma boxInv_one (R : ℕ) : BoxInv R (fun _ : Vertex n => (1 : ℚ)) := by
  intro z
  have h1 : (1 : ℚ) ≤ 2 ^ (2 * R) := one_le_pow₀ (by norm_num)
  refine ⟨?_, h1⟩
  rw [div_le_one (by positivity)]; exact h1

/-- Squared distance in logarithmic coordinates. -/
noncomputable def dist2 (x : Vertex n → ℚ) (θs : Vertex n → ℝ) : ℝ :=
  ∑ z, (logCoord x z - θs z) ^ 2

lemma box_le_B (n p s : ℕ) (hn : 1 ≤ n) :
    (boxRadius n p s : ℝ) ≤ 2 * (boxInt n p s : ℝ) * Real.log 2 := by
  have h1 := boxRadius_le_boxInt n p s
  have h2 := log_two_bounds
  have h3 : (0 : ℝ) ≤ boxInt n p s := by positivity
  nlinarith

/-- One round of the method, in logarithmic coordinates. -/
theorem step_descent {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C)
    (x : Vertex n → ℚ) (hI : BoxInv (boxInt n p s) x) (θs : Vertex n → ℝ)
    (hθs : ∀ v, |θs v| ≤ (boxRadius n p s : ℝ)) (x' : Vertex n → ℚ)
    (hx' : x' = fun z => clipX (boxInt n p s) (x z *
      (1 - 1 / 2 ^ stepExp n p s * roundDown (gradientQ C s x z) (gradPrec n p s)))) :
    BoxInv (boxInt n p s) x' ∧
    dist2 x' θs ≤ dist2 x θs -
      2 * (1 / 2 ^ stepExp n p s : ℝ) * ∑ z, (logCoord x z - θs z) * (gradientQ C s x z : ℝ) +
      (1 / 2 ^ stepExp n p s : ℝ) * (eta s : ℝ) / 2 := by
  set R := boxInt n p s
  set h : ℝ := 1 / 2 ^ stepExp n p s
  set ε : ℝ := 1 / 2 ^ gradPrec n p s
  set B : ℝ := 2 * R * Real.log 2
  have hn1 := I.n_pos
  have hh : 0 < h := by positivity
  have hh1 : h ≤ 1 / 64 := step_small n p s hn1
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    simp only [ε]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have hθsB : ∀ v, |θs v| ≤ B := fun v => (hθs v).trans (box_le_B n p s hn1)
  have hxpos := hI.pos
  constructor
  · rw [hx']; intro z; exact clipX_bounds R _
  -- per coordinate
  have hcoord : ∀ z, (logCoord x' z - θs z) ^ 2 ≤ (logCoord x z - θs z) ^ 2 -
      2 * h * (logCoord x z - θs z) * (gradientQ C s x z : ℝ) +
      (4 * h * B * ε + 32 * B * h ^ 2 + 9 * h ^ 2) := by
    intro z
    set g := gradientQ C s x z
    set gt := roundDown g (gradPrec n p s)
    have hg := grad_bound I x hxpos z
    have hgt := roundDown_bounds g (gradPrec n p s)
    have hgt1 : (g : ℝ) - ε ≤ (gt : ℝ) := by
      have : ((g - 1 / 2 ^ gradPrec n p s : ℚ) : ℝ) ≤ (gt : ℝ) := by exact_mod_cast hgt.1.le
      push_cast at this; exact this
    have hgt2 : (gt : ℝ) ≤ g := by exact_mod_cast hgt.2
    have hga := abs_le.1 hg
    have hhg : h * (gt : ℝ) ≤ 1 / 64 := by
      have : (gt : ℝ) ≤ 1 := by linarith
      nlinarith
    set q : ℚ := x z * (1 - 1 / 2 ^ stepExp n p s * gt)
    have hqr : (q : ℝ) = (x z : ℝ) * (1 - h * gt) := by simp [q, h]
    have hxz : (0 : ℝ) < x z := by exact_mod_cast hxpos z
    have hq1 : (0 : ℝ) < 1 - h * gt := by linarith
    have hqpos : (0 : ℝ) < (q : ℝ) := by rw [hqr]; positivity
    have hq : 0 < q := by exact_mod_cast hqpos
    have hlogq : Real.log (q : ℝ) = logCoord x z + Real.log (1 - h * gt) := by
      rw [hqr, Real.log_mul hxz.ne' hq1.ne']; rfl
    have hcl := log_clipX R q hq (θs z) (hθsB z)
    have hx'z : logCoord x' z = Real.log (clipX R q : ℝ) := by rw [hx']; rfl
    rw [← hx'z, hlogq] at hcl
    have := coord_step B (θs z) (logCoord x z) (logCoord x' z) g gt ε h (hI.log_bound z) (hθsB z) hg
      hgt1 hgt2 hε.le hε1 hh hh1 hcl.1
    linarith
  have hsum := Finset.sum_le_sum (fun z (_ : z ∈ Finset.univ) => hcoord z)
  unfold dist2
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    card_vertex, nsmul_eq_mul] at hsum
  have herr := round_error n p s hn1
  simp only at herr
  have hmul : ∑ z, 2 * h * (logCoord x z - θs z) * (gradientQ C s x z : ℝ) =
      2 * h * ∑ z, (logCoord x z - θs z) * (gradientQ C s x z : ℝ) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ => by ring
  rw [hmul] at hsum
  push_cast at hsum
  linarith

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_bad =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

variable {n : ℕ}

/-- In the correction branch the inner product with the distance vector is larger than `η`. -/
theorem inner_correction {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C)
    (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) (v : Vertex n) (hcor : correction C s x = some v)
    (θs : Vertex n → ℝ)
    (hdeg : ∀ u, (∑ e : Support (realMatrix C), if u ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θs e else 0) ≤
          1 / (delta s : ℝ) ^ 2) :
    (eta s : ℝ) < ∑ z, (logCoord x z - θs z) * (gradientQ C s x z : ℝ) := by
  have hdQ := correction_some hcor
  set d : ℝ := (degreeQ C x v : ℝ)
  have hδ0 := delta_pos s
  have hK := K_eq s
  have hd : 3 / (2 * (delta s : ℝ) ^ 2) < d := by
    have : ((3 * degreeCutoff s / 8 : ℚ) : ℝ) < d := by simp only [d]; exact_mod_cast hdQ
    push_cast at this; rw [hK] at this
    have e : 3 * (4 / (delta s : ℝ) ^ 2) / 8 = 3 / (2 * (delta s : ℝ) ^ 2) := by field_simp; ring
    linarith
  have hdpos : 0 < d := lt_trans (by positivity) hd
  set q : Vertex n → ℝ := fun z => (pairWeight C x v z : ℝ) / d
  have hq0 : ∀ z, 0 ≤ q z := fun z => div_nonneg (by exact_mod_cast pairWeight_nonneg C I.nonneg x hx v z) hdpos.le
  have hq1 : ∑ z, q z = 1 := by
    simp only [q]; rw [← Finset.sum_div, ← Rat.cast_sum, sum_pairWeight]; exact div_self hdpos.ne'
  have hqv : q v = 0 := by simp [q, pairWeight_self]
  have hg : ∀ z, (gradientQ C s x z : ℝ) = (if z = v then 1 else 0) + q z := by
    intro z
    simp only [gradientQ, hcor]
    by_cases hz : z = v
    · subst hz; simp [hqv]
    · simp [hz, q, d]
  set a : Vertex n → ℝ := fun z => logCoord x z - θs z
  have hsum : ∑ z, (logCoord x z - θs z) * (gradientQ C s x z : ℝ) = ∑ z, q z * (a v + a z) := by
    simp only [hg, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, hq1]
    simp only [a]
    rw [Finset.sum_congr rfl fun z _ => mul_comm (logCoord x z - θs z) (q z)]
    ring
  rw [hsum]
  have hJ := exp_neg_jensen Finset.univ q (fun z => a v + a z) (fun z _ => hq0 z) hq1
  have hterm : ∀ z, q z * Real.exp (-(a v + a z)) =
      (pairWeight C (fun _ => 1) v z : ℝ) * Real.exp (θs v + θs z) / d := by
    intro z
    simp only [q, a]
    rw [pairWeight_eq C x v z]
    have e1 : Real.exp (-(logCoord x v - θs v + (logCoord x z - θs z))) =
        Real.exp (θs v + θs z) / (Real.exp (logCoord x v) * Real.exp (logCoord x z)) := by
      rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
    rw [e1, exp_logCoord x hx, exp_logCoord x hx]
    have : (0 : ℝ) < x v := by exact_mod_cast hx v
    have : (0 : ℝ) < x z := by exact_mod_cast hx z
    push_cast
    field_simp
  simp only [hterm] at hJ
  rw [← Finset.sum_div, ← degree_real C I.nonneg θs v] at hJ
  have h23 : (∑ e : Support (realMatrix C), if v ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θs e else 0) / d
      < 2 / 3 := by
    rw [div_lt_iff₀ hdpos]
    have := hdeg v
    have e : 1 / (delta s : ℝ) ^ 2 = 2 / 3 * (3 / (2 * (delta s : ℝ) ^ 2)) := by field_simp
    nlinarith
  have hη := eta_le s I.hs
  have hexp : 2 / 3 < Real.exp (-(eta s : ℝ)) := by
    have := Real.add_one_le_exp (-(eta s : ℝ)); linarith
  have hlt : Real.exp (-(∑ z, q z * (a v + a z))) < Real.exp (-(eta s : ℝ)) := by linarith
  rw [Real.exp_lt_exp] at hlt
  linarith

/-- In the main branch the inner product dominates the objective gap (first-order convexity). -/
theorem inner_none {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C)
    (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) (hcor : correction C s x = none)
    (θs : Vertex n → ℝ)
    (hdeg : ∀ u, (∑ e : Support (realMatrix C), if u ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θs e else 0) ≤
          (degreeCutoff s : ℝ)) :
    surrogateObjective C s (logCoord x) - surrogateObjective C s θs ≤
      ∑ z, (logCoord x z - θs z) * (gradientQ C s x z : ℝ) := by
  have h := convex_gradient_ineq (supportGraph (realMatrix C)) (supportGraph_simple _) I.card2
    (degreeCutoff s) (K_ge_q s I.hs) (eta s : ℝ) (eta_pos s) I.eta_le_one
    (supportWeights (realMatrix C)) (supportWeights_pos _) (logCoord x) θs
    (degrees_le_K' I x hx hcor) hdeg (targetMarginal s : ℝ)
  unfold surrogateObjective matrixSurrogate
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
  rw [grad_none_real (p := p) x hx hcor z]
  rfl

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_value =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

variable {n : ℕ}

lemma Inst.per_pos {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) :
    0 < (realMatrix C).permanent := lt_of_lt_of_le one_pos I.hC.2.2.1

lemma Inst.A_nonneg {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) (i j : Fin n) :
    0 ≤ realMatrix C i j := by simp [realMatrix, I.nonneg i j]

lemma binaryEntropy_nonneg (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : 0 ≤ binaryEntropy t := by
  unfold binaryEntropy
  have := Real.negMulLog_nonneg h0 h1
  have := Real.negMulLog_nonneg (by linarith : 0 ≤ 1 - t) (by linarith)
  linarith

/-- `log per(A) + Σ θ ≤ log Z(w(θ))` for every `θ` (letting `t → 1` in duality). -/
theorem logZ_ge {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) (θ : Vertex n → ℝ) :
    Real.log (realMatrix C).permanent + ∑ v, θ v ≤
      Real.log (Z (supportGraph (realMatrix C))
        (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ)) := by
  set A := realMatrix C
  set L := Real.log (Z (supportGraph A) (fieldWeights (supportGraph A) (supportWeights A) θ))
  set c := Real.log A.permanent + ∑ v, θ v
  have key : ∀ t : ℝ, 0 < t → t < 1 → t * c ≤ L := by
    intro t ht ht1
    obtain ⟨⟨θm, hm⟩, h2⟩ := lemma_2_3 I.n_pos A I.A_nonneg I.per_pos I.hC.2.2.2 t ht ht1
    have hF := (h2 θm hm).2
    have hT := (theorem_2_1 I.n_pos A I.A_nonneg I.per_pos t ht ht1).1
    have hmin := hm θ
    have hb := binaryEntropy_nonneg t ht.le ht1.le
    unfold Phi dualObjective at hmin hF
    have : (0 : ℝ) ≤ n * binaryEntropy t := by positivity
    simp only [c]
    nlinarith
  by_contra hlt
  push Not at hlt
  by_cases hc : c ≤ 0
  · have := key (1 / 2) (by norm_num) (by norm_num); nlinarith
  · push Not at hc
    set t : ℝ := (1 + max 0 L / c) / 2
    have hm0 : 0 ≤ max 0 L := le_max_left _ _
    have hmc : max 0 L < c := max_lt hc hlt
    have hr : max 0 L / c < 1 := (div_lt_one hc).2 hmc
    have hr0 : 0 ≤ max 0 L / c := div_nonneg hm0 hc.le
    have ht0 : 0 < t := by simp only [t]; positivity
    have ht1 : t < 1 := by simp only [t]; linarith
    have := key t ht0 ht1
    have e : t * c = (c + max 0 L) / 2 := by simp only [t]; field_simp
    have := le_max_right 0 L
    linarith

/-- Surrogate bounds `log Z ≤ U ≤ log Z + η n` inside the degree region. -/
theorem surrogate_sandwich {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C)
    (θ : Vertex n → ℝ)
    (hdeg : ∀ u, (∑ e : Support (realMatrix C), if u ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ e else 0) ≤
          (degreeCutoff s : ℝ)) :
    Real.log (Z (supportGraph (realMatrix C))
        (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ)) ≤
      evaluate (matrixSurrogate C s)
        (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ) ∧
    evaluate (matrixSurrogate C s)
        (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ) ≤
      Real.log (Z (supportGraph (realMatrix C))
        (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ)) +
        (eta s : ℝ) * n := by
  obtain ⟨c, -, hc⟩ := theorem_3_1_analytic
  have h := (hc (supportGraph (realMatrix C)) (supportGraph_simple _) I.card2 (degreeCutoff s)
    (K_ge_q s I.hs) (eta s : ℝ) (eta_pos s) I.eta_le_one).2.2.2
  set W := fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θ
  have hy := log_fieldWeights_mem (supportGraph (realMatrix C)) (degreeCutoff s : ℝ)
    (supportWeights (realMatrix C)) (supportWeights_pos _) θ hdeg
  have hb := h _ hy
  have hW : expWeights (fun e => Real.log (W e)) = W := by
    funext e; exact Real.exp_log (OPTD.fieldWeights_pos _ (supportWeights_pos _) θ e)
  rw [hW, card_vertex] at hb
  unfold matrixSurrogate
  constructor
  · linarith [hb.1]
  · have : (eta s : ℝ) * ((2 * n : ℕ) : ℝ) / 2 = (eta s : ℝ) * n := by push_cast; ring
    linarith [hb.2]

lemma u_cast {s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) :
    ((evalQ (matrixSurrogate C s) (fieldWeightsQ C x) : ℚ) : ℝ) =
      evaluate (matrixSurrogate C s)
        (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x)) := by
  rw [evaluate_cast, fieldWeights_x C x hx]

/-- Lower bound for recorded values. -/
theorem value_lower {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C)
    (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) (hcor : correction C s x = none) :
    (realMatrix C).permanent ≤
      ((expUpper n s (evalQ (matrixSurrogate C s) (fieldWeightsQ C x)) / ∏ z, x z : ℚ) : ℝ) := by
  set u := evalQ (matrixSurrogate C s) (fieldWeightsQ C x)
  set W := fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x)
  have hsw := surrogate_sandwich I (logCoord x) (degrees_le_K' I x hx hcor)
  have hu : (u : ℝ) = evaluate (matrixSurrogate C s) W := u_cast C x hx
  have hZ1 : 1 ≤ Z (supportGraph (realMatrix C)) W :=
    OPTD.one_le_Z _ (fun e => (OPTD.fieldWeights_pos _ (supportWeights_pos _) _ e).le)
  have hlogZ0 : 0 ≤ Real.log (Z (supportGraph (realMatrix C)) W) := Real.log_nonneg hZ1
  -- upper bound on log Z
  have hZle := Z_le_exp_sum (supportGraph (realMatrix C)) W
    (fun e => (OPTD.fieldWeights_pos _ (supportWeights_pos _) _ e).le)
  have hlogZ : Real.log (Z (supportGraph (realMatrix C)) W) ≤ ∑ e, W e := by
    have := Real.log_le_log (by linarith) hZle
    rwa [Real.log_exp] at this
  have hrows : ∑ e, W e ≤ n * ((3 * degreeCutoff s / 8 : ℚ) : ℝ) := by
    rw [sum_weights_rows]
    calc ∑ i : Fin n, ∑ e, (if (Sum.inl i : Vertex n) ∈ (supportGraph (realMatrix C)).ends e then W e else 0)
        ≤ ∑ _i : Fin n, ((3 * degreeCutoff s / 8 : ℚ) : ℝ) :=
          Finset.sum_le_sum fun i _ => degrees_le_K I x hx hcor (Sum.inl i)
      _ = n * ((3 * degreeCutoff s / 8 : ℚ) : ℝ) := by simp
  have hK0 : (0 : ℝ) ≤ degreeCutoff s := by exact_mod_cast I.K_pos.le
  have hKc : (degreeCutoff s : ℝ) ≤ ⌈degreeCutoff s⌉₊ := by exact_mod_cast Nat.le_ceil _
  have hη := eta_le s I.hs
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hu0 : 0 ≤ u := by
    have : (0 : ℝ) ≤ u := by rw [hu]; linarith [hsw.1]
    exact_mod_cast this
  have huM : (u : ℝ) ≤ n * (⌈degreeCutoff s⌉₊ + 1) := by
    rw [hu]
    push_cast at hrows
    nlinarith [hsw.2]
  have hexp := exp_le_expUpper n s u hu0 huM
  have hlow := logZ_ge I (logCoord x)
  have hprod := prod_x x hx
  rw [Rat.cast_div, hprod, le_div_iff₀ (Real.exp_pos _)]
  calc (realMatrix C).permanent * Real.exp (∑ z, logCoord x z)
      = Real.exp (Real.log (realMatrix C).permanent + ∑ z, logCoord x z) := by
        rw [Real.exp_add, Real.exp_log I.per_pos]
    _ ≤ Real.exp u := Real.exp_le_exp.2 (by rw [hu]; linarith [hsw.1])
    _ ≤ _ := by exact_mod_cast hexp

/-- Upper bound for the value recorded in a good round. -/
theorem value_upper {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C)
    (x : Vertex n → ℚ) (hx : ∀ v, 0 < x v) (hcor : correction C s x = none)
    (θs : Vertex n → ℝ) (hmin : IsMinimizer (Phi (realMatrix C) (targetMarginal s : ℝ)) θs)
    (hdeg : ∀ u, (∑ e : Support (realMatrix C), if u ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θs e else 0) ≤
          (degreeCutoff s : ℝ))
    (hgood : surrogateObjective C s (logCoord x) ≤ surrogateObjective C s θs + (eta s : ℝ) * n) :
    ((expUpper n s (evalQ (matrixSurrogate C s) (fieldWeightsQ C x)) / ∏ z, x z : ℚ) : ℝ) ≤
      (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) * (realMatrix C).permanent := by
  set u := evalQ (matrixSurrogate C s) (fieldWeightsQ C x)
  set t := (targetMarginal s : ℝ)
  have ht0 := t_pos s I.hs
  have ht1 := t_lt_one s
  have hu : (u : ℝ) = evaluate (matrixSurrogate C s)
      (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x)) :=
    u_cast C x hx
  have hsw := surrogate_sandwich I (logCoord x) (degrees_le_K' I x hx hcor)
  have hZ1 : 1 ≤ Z (supportGraph (realMatrix C))
      (fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) (logCoord x)) :=
    OPTD.one_le_Z _ (fun e => (OPTD.fieldWeights_pos _ (supportWeights_pos _) _ e).le)
  have hu0' : (0 : ℝ) ≤ u := by rw [hu]; linarith [hsw.1, Real.log_nonneg hZ1]
  have hu0 : 0 ≤ u := by exact_mod_cast hu0'
  -- f(θs) ≤ F(t) + η n ≤ t log per + 2 n h(t) + η n
  have hsws := surrogate_sandwich I θs hdeg
  have hF := ((lemma_2_3 I.n_pos (realMatrix C) I.A_nonneg I.per_pos I.hC.2.2.2 t ht0 ht1).2 θs hmin).2
  have hT := (theorem_2_1 I.n_pos (realMatrix C) I.A_nonneg I.per_pos t ht0 ht1).2
  unfold Phi dualObjective at hF
  have hfs : surrogateObjective C s θs ≤
      t * Real.log (realMatrix C).permanent + 2 * n * binaryEntropy t + (eta s : ℝ) * n := by
    unfold surrogateObjective
    linarith [hsws.2]
  -- u - Σθ ≤ (u - t Σθ)/t
  set S := ∑ z, logCoord x z
  have hfx : surrogateObjective C s (logCoord x) = u - t * S := by
    unfold surrogateObjective; rw [hu]
  have hent := entropy_bound s I.hs
  have halpha := alpha_eq s
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hkey : (u : ℝ) - S ≤ Real.log (realMatrix C).permanent + (alpha s : ℝ) * n := by
    have h1 : t * ((u : ℝ) - S) ≤ (u : ℝ) - t * S := by nlinarith
    have h2 : (u : ℝ) - t * S ≤ t * Real.log (realMatrix C).permanent + t * ((alpha s : ℝ) * n) := by
      have : 2 * n * binaryEntropy t + 2 * (eta s : ℝ) * n ≤ t * ((alpha s : ℝ) * n) := by
        rw [halpha]; nlinarith
      linarith
    have h3 : t * ((u : ℝ) - S) ≤ t * (Real.log (realMatrix C).permanent + (alpha s : ℝ) * n) := by
      linarith
    exact le_of_mul_le_mul_left h3 ht0
  have hup := expUpper_le n s u hu0
  have hprod := prod_x x hx
  rw [Rat.cast_div, hprod, div_le_iff₀ (Real.exp_pos _)]
  have hη0 := eta_pos s
  calc (expUpper n s u : ℝ) ≤ (1 + (eta s : ℝ)) * Real.exp u := hup
    _ ≤ (1 + (eta s : ℝ)) * Real.exp (Real.log (realMatrix C).permanent + (alpha s : ℝ) * n + S) := by
        gcongr; linarith
    _ = (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) * (realMatrix C).permanent * Real.exp S := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log I.per_pos]; ring

end DetPermanentApprox.Alg.OPT

-- ===== Sol_OPT_main =====

open scoped BigOperators

namespace DetPermanentApprox.Alg.OPT
open DetPermanentApprox.Main

variable {n : ℕ}

/-- Degrees at the dual minimizer are at most `1/δ²` (from (2.7)). -/
lemma minimizer_degrees {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C)
    (θs : Vertex n → ℝ) (hmin : IsMinimizer (Phi (realMatrix C) (targetMarginal s : ℝ)) θs)
    (v : Vertex n) :
    (∑ e : Support (realMatrix C), if v ∈ (supportGraph (realMatrix C)).ends e then
        fieldWeights (supportGraph (realMatrix C)) (supportWeights (realMatrix C)) θs e else 0) ≤
      1 / (delta s : ℝ) ^ 2 := by
  classical
  have h := eq_2_7_degree_bound I.n_pos (realMatrix C) I.A_nonneg I.per_pos I.hC.2.2.2
    (targetMarginal s : ℝ) (t_pos s I.hs) (t_lt_one s) θs hmin v
  refine le_trans (le_of_eq ?_) (h.trans (t_div_le s))
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases hv : v ∈ (supportGraph (realMatrix C)).ends e
  · have h' : Incident (supportGraph (realMatrix C)) v e := hv
    rw [if_pos hv, if_pos h']
  · have h' : ¬ Incident (supportGraph (realMatrix C)) v e := hv
    rw [if_neg hv, if_neg h']

lemma inv_delta_le_K (s : ℕ) : 1 / (delta s : ℝ) ^ 2 ≤ (degreeCutoff s : ℝ) := by
  rw [K_eq]
  have := delta_pos s
  apply div_le_div_of_nonneg_right (by norm_num) (by positivity)

/-- The state after `k` rounds. -/
noncomputable def state {p s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) : OptState n :=
  (optStep C p s)^[k] ⟨fun _ => 1, none⟩

lemma state_succ {p s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    state (p := p) (s := s) C (k + 1) = optStep C p s (state (p := p) (s := s) C k) :=
  Function.iterate_succ_apply' _ _ _

lemma state_inv {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) (k : ℕ) :
    BoxInv (boxInt n p s) (state (p := p) (s := s) C k).x := by
  induction k with
  | zero => exact boxInv_one _
  | succ k ih =>
    rw [state_succ, optStep_x]
    intro z; exact clipX_bounds _ _

lemma state_lower {p s : ℕ} {C : Matrix (Fin n) (Fin n) ℚ} (I : Inst n p s C) (k : ℕ) :
    ∀ b, (state (p := p) (s := s) C k).best = some b → (realMatrix C).permanent ≤ (b : ℝ) := by
  induction k with
  | zero => intro b hb; simp [state] at hb
  | succ k ih =>
    intro b hb
    rw [state_succ] at hb
    set st := state (p := p) (s := s) C k
    have hx := (state_inv I k).pos
    cases hcor : correction C s st.x with
    | some v => rw [optStep_best_some C st v hcor] at hb; exact ih b hb
    | none =>
      rw [optStep_best_none C st hcor] at hb
      have hV := value_lower I st.x hx hcor
      cases hbest : st.best with
      | none => simp only [hbest, Option.some.injEq] at hb; rw [← hb]; exact hV
      | some b' =>
        simp only [hbest, Option.some.injEq] at hb
        rw [← hb, Rat.cast_min]
        exact le_min (ih b' hbest) hV

/-- Recorded-value bound propagates. -/
lemma state_upper_mono {p s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (Bnd : ℝ) (k : ℕ)
    (h : ∃ b, (state (p := p) (s := s) C k).best = some b ∧ (b : ℝ) ≤ Bnd) :
    ∃ b, (state (p := p) (s := s) C (k + 1)).best = some b ∧ (b : ℝ) ≤ Bnd := by
  obtain ⟨b, hb, hbB⟩ := h
  rw [state_succ]
  set st := state (p := p) (s := s) C k
  cases hcor : correction C s st.x with
  | some v => exact ⟨b, by rw [optStep_best_some C st v hcor, hb], hbB⟩
  | none =>
    rw [optStep_best_none C st hcor, hb]
    refine ⟨_, rfl, ?_⟩
    rw [Rat.cast_min]
    exact (min_le_left _ _).trans hbB

lemma state_upper_mono' {p s : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (Bnd : ℝ) (k m : ℕ)
    (h : ∃ b, (state (p := p) (s := s) C k).best = some b ∧ (b : ℝ) ≤ Bnd) :
    ∃ b, (state (p := p) (s := s) C (k + m)).best = some b ∧ (b : ℝ) ≤ Bnd := by
  induction m with
  | zero => simpa using h
  | succ m ih => exact state_upper_mono C Bnd (k + m) ih

end DetPermanentApprox.Alg.OPT

open DetPermanentApprox.Main DetPermanentApprox.Alg.OPT in
/-- Correctness of phase B: the output of the projected subgradient method is an
`(1+η) e^{α n}`-approximation of the permanent from above. -/
theorem DetPermanentApprox.Alg.OPT.optimize_correct_aux {n : ℕ} (hn : 2 ≤ n)
    (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (hs : 2 ≤ s) (hC : RoundedData C p) :
    (realMatrix C).permanent ≤ (DetPermanentApprox.Alg.optValue C p s : ℝ) ∧
    (DetPermanentApprox.Alg.optValue C p s : ℝ) ≤
      (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) * (realMatrix C).permanent := by
  have I : Inst n p s C := ⟨hn, hs, hC⟩
  obtain ⟨θs, hmin, hbox⟩ := lemma_4_2 hn C p s hs hC
  have hdegs := minimizer_degrees I θs hmin
  have hdegsK : ∀ v, _ ≤ (degreeCutoff s : ℝ) := fun v => (hdegs v).trans (inv_delta_le_K s)
  set Bnd : ℝ := (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) * (realMatrix C).permanent
  set T := rounds n p s
  set h : ℝ := 1 / 2 ^ stepExp n p s
  have hh : 0 < h := by positivity
  have hη0 := eta_pos s
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast I.n_pos
  -- a good round exists
  have hgood : ∃ k < T, correction C s (state (p := p) (s := s) C k).x = none ∧
      surrogateObjective C s (logCoord (state (p := p) (s := s) C k).x) ≤
        surrogateObjective C s θs + (eta s : ℝ) * n := by
    by_contra hno
    push Not at hno
    have hdesc : ∀ k, k ≤ T → dist2 (state (p := p) (s := s) C k).x θs ≤
        dist2 (state (p := p) (s := s) C 0).x θs - k * (h * (eta s : ℝ)) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have ih' := ih (by omega)
        set st := state (p := p) (s := s) C k
        have hI := state_inv I k
        have hx := hI.pos
        have hstep := (step_descent I st.x hI θs hbox (state (p := p) (s := s) C (k + 1)).x
          (by rw [state_succ, optStep_x])).2
        have hinner : (eta s : ℝ) ≤ ∑ z, (logCoord st.x z - θs z) * (gradientQ C s st.x z : ℝ) := by
          cases hcor : correction C s st.x with
          | some v => exact (inner_correction I st.x hx v hcor θs hdegs).le
          | none =>
            have hbad := hno k (by omega) hcor
            have hin := inner_none I st.x hx hcor θs hdegsK
            nlinarith
        push_cast
        nlinarith
    have hT := hdesc T le_rfl
    have h0 : dist2 (state (p := p) (s := s) C 0).x θs ≤ 2 * n * (boxRadius n p s : ℝ) ^ 2 := by
      unfold dist2
      have : ∀ z, (logCoord (state (p := p) (s := s) C 0).x z - θs z) ^ 2 ≤ (boxRadius n p s : ℝ) ^ 2 := by
        intro z
        have hz : logCoord (state (p := p) (s := s) C 0).x z = 0 := by simp [state, logCoord]
        rw [hz, zero_sub, neg_sq, ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hbox z) 2
      calc _ ≤ ∑ _z : Vertex n, (boxRadius n p s : ℝ) ^ 2 := Finset.sum_le_sum fun z _ => this z
        _ = 2 * n * (boxRadius n p s : ℝ) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_vertex, nsmul_eq_mul]; push_cast; ring
    have hlarge := rounds_large n p s
    have hnn : 0 ≤ dist2 (state (p := p) (s := s) C T).x θs :=
      Finset.sum_nonneg fun z _ => sq_nonneg _
    have : (0 : ℝ) ≤ n * (boxRadius n p s : ℝ) ^ 2 := by positivity
    nlinarith
  obtain ⟨k, hkT, hcor, hgk⟩ := hgood
  -- the round k records a value below the bound
  have hup : ∃ b, (state (p := p) (s := s) C (k + 1)).best = some b ∧ (b : ℝ) ≤ Bnd := by
    rw [state_succ]
    set st := state (p := p) (s := s) C k
    have hx := (state_inv I k).pos
    have hV := value_upper I st.x hx hcor θs hmin hdegsK hgk
    rw [optStep_best_none C st hcor]
    cases hbest : st.best with
    | none => exact ⟨_, rfl, hV⟩
    | some b' => exact ⟨_, rfl, by rw [Rat.cast_min]; exact (min_le_right _ _).trans hV⟩
  obtain ⟨b, hb, hbB⟩ := by
    have := state_upper_mono' C Bnd (k + 1) (T - (k + 1)) hup
    rwa [show k + 1 + (T - (k + 1)) = T by omega] at this
  have hlow := state_lower I T b hb
  have hopt : DetPermanentApprox.Alg.optValue C p s = b := by
    unfold DetPermanentApprox.Alg.optValue DetPermanentApprox.Alg.optimize
    have : (state (p := p) (s := s) C T) = (optStep C p s)^[rounds n p s] ⟨fun _ => 1, none⟩ := rfl
    rw [← this, hb]; rfl
  rw [hopt]
  exact ⟨hlow, hbB⟩


open DetPermanentApprox.Main in
theorem solution {n : ℕ} (hn : 2 ≤ n) (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (hs : 2 ≤ s)
    (hC : RoundedData C p) :
    (realMatrix C).permanent ≤ (DetPermanentApprox.Alg.optValue C p s : ℝ) ∧
    (DetPermanentApprox.Alg.optValue C p s : ℝ) ≤
      (1 + (eta s : ℝ)) * Real.exp ((alpha s : ℝ) * n) * (realMatrix C).permanent :=
  DetPermanentApprox.Alg.OPT.optimize_correct_aux hn C p s hs hC
