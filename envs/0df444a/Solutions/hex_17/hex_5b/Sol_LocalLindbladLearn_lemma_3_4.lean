-- Prove2me | solution 1 for LocalLindbladLearn.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-14T05:51:44.846085+00:00
-- url     : https://prove2.me/submissions/67a05b26-16cc-4431-a441-488981e827dd

import Mathlib
import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_63.hex_d7.Def_LocalLindbladLearn_Shadow
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement
open LocalLindbladLearn
noncomputable section
namespace PauliShadow
open LindbladTolerant.Testing.PL
variable {n : ℕ}

def inVal (p : Fin 4) (s : Fin 6) : ℝ :=
  if p = 0 then 1 else if p = inputLetter s then inputSign s else 0

def scale (p : Fin 4) : ℝ := if p ≠ 0 then 3 else 1

def outVal (p : Fin 4) (B : Fin 3) (o : Bool) : ℝ :=
  if p ≠ 0 then 3 * outcomeValue o * (if basisLetter B = p then 1 else 0) else 1

lemma input_trace (p : Fin 4) (s : Fin 6) :
    (onePauli p * inputState s).trace = (inVal p s : ℂ) := by
  have h : inputLetter s ≠ 0 := by revert s; decide
  rw [inputState, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_smul, onePauli_zero, Matrix.mul_one, trace_onePauli,
    onePauli_mul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, phase_trace_factor]
  unfold inVal
  split_ifs <;> first | grind | norm_num

lemma scale_prod (p : Pauli n) : ∏ i, scale (p i) = 3 ^ weight p := by
  simp only [scale, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  rfl

lemma record_factor (v w : Pauli n) (s : Fin n → Fin 6) (B : Fin n → Fin 3) (o : Qubits n) :
    Rhat v w (s, B, o) =
      (∏ i, scale (w i) * inVal (w i) (s i)) * (∏ i, outVal (v i) (B i) (o i)) := by
  have ht : (pauliMatrix w * productInput s).trace.re = ∏ i, inVal (w i) (s i) := by
    change (prodMat (fun i => onePauli (w i)) * prodMat (fun i => inputState (s i))).trace.re = _
    rw [prodMat_mul, trace_prodMat]
    simp only [input_trace, ← Complex.ofReal_prod, Complex.ofReal_re]
  rw [Finset.prod_mul_distrib, scale_prod, Rhat, ht]
  unfold outVal
  conv_rhs => rhs; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  rfl

set_option maxHeartbeats 1400000 in
lemma input_moment (p : Fin 4) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∑ s : Fin 6, (((scale p * inVal p s)^m : ℝ) : ℂ) • inputState s =
    if m = 1 then (3 : ℂ) • onePauli p else ((3 : ℂ) * scale p) • onePauli 0 := by
  ext x y : 1
  rcases hm with rfl | rfl <;> fin_cases p <;>
    simp (config := {decide := true}) [Fin.sum_univ_succ, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.add_apply, inputState, inVal, inputLetter, inputSign, scale, Fin.ext_iff] <;> ring

set_option maxHeartbeats 1400000 in
lemma output_moment (p : Fin 4) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    ∑ b : Fin 3, ∑ o : Bool, ((outVal p b o ^ m : ℝ) : ℂ) • outcomeProjector b o =
    if m = 1 then (3 : ℂ) • onePauli p else ((3 : ℂ) * scale p) • onePauli 0 := by
  ext x y : 1
  rcases hm with rfl | rfl <;> fin_cases p <;>
    simp (config := {decide := true}) [Fin.sum_univ_succ, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.add_apply, outcomeProjector, outVal, outcomeValue, basisLetter, scale, Fin.ext_iff] <;> ring
def inputWeight (m : ℕ) (w : Pauli n) (s : Fin n → Fin 6) : ℝ :=
  ∏ i, (scale (w i) * inVal (w i) (s i)) ^ m

def outputWeight (m : ℕ) (v : Pauli n) (B : Fin n → Fin 3) (o : Qubits n) : ℝ :=
  ∏ i, (outVal (v i) (B i) (o i)) ^ m

def tensorMoment (m : ℕ) (v : Pauli n) : Op (Qubits n) :=
  prodMat (fun i => if m = 1 then (3 : ℂ) • onePauli (v i)
    else ((3 : ℂ) * scale (v i)) • onePauli 0)

lemma first (v : Pauli n) : tensorMoment 1 v = ((3 : ℂ)^n) • pauliMatrix v := by
  simp only [tensorMoment, if_true, prodMat_smul (fun _ => (3 : ℂ)),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

lemma second (v : Pauli n) :
    tensorMoment 2 v = ((3 : ℂ)^n * (3 : ℂ)^weight v) • (1 : Op (Qubits n)) := by
  simp only [tensorMoment, OfNat.ofNat_ne_one, if_false, prodMat_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, onePauli_zero, prodMat_one,
    ← Complex.ofReal_prod, scale_prod, Complex.ofReal_pow, Complex.ofReal_ofNat]

lemma input_sum (w : Pauli n) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (∑ s, (inputWeight m w s : ℂ) • productInput s) = tensorMoment m w := by
  unfold tensorMoment
  simp_rw [← input_moment _ m hm]
  ext x y : 1
  simp only [prodMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, inputWeight,
    Complex.ofReal_prod, productInput]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

lemma output_sum (v : Pauli n) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    (∑ B, ∑ o, (outputWeight m v B o : ℂ) • measurementProjector B o) = tensorMoment m v := by
  unfold tensorMoment
  simp_rw [← output_moment _ m hm]
  ext x y : 1
  simp only [prodMat, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, outputWeight,
    Complex.ofReal_prod, measurementProjector]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

def applyLinear (g : Super (Qubits n) (Qubits n)) : Op (Qubits n) →ₗ[ℂ] Op (Qubits n) where
  toFun := applySuper g
  map_add' x y := by
    ext i j : 1
    simp only [applySuper, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z x := by
    ext i j : 1
    simp only [applySuper, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_left_comm]

lemma moment (g : Super (Qubits n) (Qubits n)) (t : ℝ) (v w : Pauli n)
    (m : ℕ) (hm : m = 1 ∨ m = 2) :
    shadowExpect g t (fun r => Rhat v w r ^ m) =
      ((6 : ℝ)^n)⁻¹ * ((3 : ℝ)^n)⁻¹ *
      (tensorMoment m v * applyLinear (evolution g t) (tensorMoment m w)).trace.re := by
  rw [← input_sum w m hm, ← output_sum v m hm, map_sum, Matrix.mul_sum]
  simp only [shadowExpect, Fintype.sum_prod_type, recordProb, Matrix.trace_sum, Complex.re_sum,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_smul, Matrix.sum_mul]
  simp only [Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro B _
  rw [Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro o _
  have h : Rhat v w (s, B, o) ^ m = inputWeight m w s * outputWeight m v B o := by
    rw [record_factor, mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    rfl
  rw [h, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  change _ = _ * (_ * (_ * (measurementProjector B o * applySuper (evolution g t) (productInput s)).trace.re))
  ring
def act (X : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] Op (Qubits n) where
  toFun g := applySuper g X
  map_add' g h := by
    ext i j : 1
    simp only [applySuper, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r g := by
    ext i j : 1
    simp only [applySuper, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum, mul_assoc]

lemma act_lr (A B X : Op (Qubits n)) : act X (leftRight A B) = A * X * B := by
  change applySuper _ _ = _
  ext i j : 1
  simp only [applySuper, leftRight, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_right_comm]

lemma act_mul (g h : Super (Qubits n) (Qubits n)) (X : Op (Qubits n)) :
    act X (g * h) = act (act X h) g := by
  ext i j : 1
  simp only [act, LinearMap.coe_mk, AddHom.coe_mk, applySuper, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b : Qubits n × Qubits n => g (i, j) b * (h b a * X a.1 a.2)))

lemma act_id (X : Op (Qubits n)) : act X 1 = X := by
  ext i j : 1
  simp [act, applySuper, Matrix.one_apply, Prod.mk.injEq, ite_and]

lemma trace_gen (c : Coeffs n) (X : Op (Qubits n)) :
    (act X (gen c)).trace = 0 := by
  simp only [gen, map_add, map_sum, map_smul, map_sub, act_lr, Matrix.mul_one, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sub, smul_eq_mul]
  refine (congrArg₂ (· + ·) (show _ = (0 : ℂ) from ?_) (show _ = (0 : ℂ) from ?_)).trans (zero_add _)
  · apply Finset.sum_eq_zero
    intro a _
    rw [Matrix.trace_mul_comm, sub_self, mul_zero]
  · apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [Matrix.trace_mul_comm (_ * X) _, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm X]
    ring

def response (X : Op (Qubits n)) : Super (Qubits n) (Qubits n) →ₗ[ℂ] ℂ where
  toFun g := (act X g).trace
  map_add' _ _ := by rw [map_add, Matrix.trace_add]
  map_smul' _ _ := by rw [map_smul, Matrix.trace_smul]; rfl

open scoped Matrix.Norms.Operator in
lemma trace_evolution (c : Coeffs n) (t : ℝ) (X : Op (Qubits n)) :
    (applyLinear (evolution (gen c) t) X).trace = X.trace := by
  let z := (t : ℂ) • gen c
  have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).map (response X)
    (response X).continuous_of_finiteDimensional
  change response X (NormedSpace.exp z) = _
  refine h.tsum_eq.symm.trans ?_
  rw [tsum_eq_single 0]
  · simp only [Function.comp_apply, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul]
    change (act X 1).trace = _
    rw [act_id]
  · intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    simp only [Function.comp_apply, map_smul, pow_succ', z, Matrix.smul_mul, smul_eq_mul]
    change _ * (_ * (act X (gen c * _)).trace) = 0
    rw [act_mul, trace_gen, mul_zero, mul_zero]
lemma second_moment (c : Coeffs n) (t : ℝ) (v w : Pauli n) :
    shadowExpect (gen c) t (fun r => Rhat v w r ^ 2) = (3 : ℝ) ^ (weight v + weight w) := by
  rw [moment _ _ _ _ 2 (Or.inr rfl), second, second, map_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, trace_evolution, Matrix.trace_one]
  simp only [Qubits, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat, smul_eq_mul]
  have h (a : ℕ) : (3 : ℂ)^a = (((3 : ℝ)^a : ℝ) : ℂ) := by norm_cast
  have h₂ : (2 : ℂ)^n = (((2 : ℝ)^n : ℝ) : ℂ) := by norm_cast
  simp only [h, h₂, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [show (6 : ℝ)^n = 2^n * 3^n by rw [← mul_pow]; norm_num, pow_add]
  field_simp

lemma mass_one (c : Coeffs n) (t : ℝ) :
    ∑ r, recordProb (gen c) t r = 1 := by
  have hz : ∀ r : ShadowRecord n, Rhat 0 0 r = 1 := by
    rintro ⟨s, B, o⟩
    simp [record_factor, scale, inVal, outVal]
  simpa [shadowExpect, hz, weight, support] using second_moment c t 0 0

lemma variance (c : Coeffs n) (t : ℝ) (F : ShadowRecord n → ℝ) :
    shadowExpect (gen c) t (fun r => (F r - shadowExpect (gen c) t F)^2) ≤
      shadowExpect (gen c) t (fun r => F r ^ 2) := by
  let μ := shadowExpect (gen c) t F
  let P := recordProb (gen c) t
  have h (r : ShadowRecord n) : P r * (F r - μ)^2 =
      P r * F r ^ 2 - P r * F r * (2 * μ) + P r * μ^2 := by ring
  change ∑ r, P r * (F r - μ)^2 ≤ ∑ r, P r * F r ^ 2
  simp only [h, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
  have hm : ∑ r, P r = 1 := mass_one c t
  have hm' : ∑ r, P r * F r = μ := rfl
  rw [hm, hm']
  nlinarith [sq_nonneg μ]

end PauliShadow

-- Only normalization of the record law is needed for the variance calculation.
set_option linter.unusedVariables false in
theorem solution {n : ℕ} (k : ℕ) (c : Coeffs n) (hc : IsLindbladCoeffs c)
    (hloc : IsKLocal k c) (v w : Pauli n) (hvw : (v, w) ∈ Tk n k) (t : ℝ) (ht : 0 ≤ t) :
    shadowExpect (gen c) t (fun r => Rhat v w r ^ 2) = (3 : ℝ) ^ (weight v + weight w) ∧
      shadowExpect (gen c) t (fun r => (Rhat v w r - shadowExpect (gen c) t (Rhat v w)) ^ 2) ≤
        (3 : ℝ) ^ (weight v + weight w) := by
  exact ⟨PauliShadow.second_moment c t v w,
    (PauliShadow.variance c t (Rhat v w)).trans_eq (PauliShadow.second_moment c t v w)⟩
