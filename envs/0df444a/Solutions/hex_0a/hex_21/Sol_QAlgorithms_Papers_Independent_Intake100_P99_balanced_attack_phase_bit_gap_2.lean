-- Prove2me | solution 2 for QAlgorithms.Papers.Independent.Intake100.P99.balanced_attack_phase_bit_gap
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-15T18:36:18.792934+00:00
-- url     : https://prove2.me/submissions/23fcc5d4-6bf3-4779-bc28-03cdeddb9ba4

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic
import Definitions.hex_35.hex_07.Def_QAlgorithms_Defs_Gates
import Definitions.hex_e7.hex_33.Def_QAlgorithms_Defs_Information
import Definitions.hex_0f.hex_8e.Def_QAlgorithms_Defs_Measurement
import Definitions.hex_21.hex_78.Def_QAlgorithms_Papers_Independent_Intake100_P99
import Theorems.hex_e0.hex_e4.Thm_PartialTraceState_posSemidef_traceLeft
import Theorems.hex_3e.hex_ab.Thm_PartialTraceState_trace_traceLeft
import Theorems.hex_ba.hex_f1.Thm_QAlgorithms_Papers_Independent_Intake100_P99_complementary_coin_concentration
import Theorems.hex_8b.hex_62.Thm_QKD_GLLP_phaseBitGapFailure_le_coin_deviations

open QAlgorithms

open QAlgorithms.Papers.Independent.Intake100.P99

open scoped Matrix ComplexConjugate BigOperators Kronecker ComplexOrder

attribute [local instance] Classical.propDecidable

noncomputable section

namespace GLLP2

/-! ## Sign characters and the Hadamard transform -/

/-- The sign character of a bit. -/
def sgnC (b : Bool) : ℂ := if b then -1 else 1

theorem sgnC_false : sgnC false = 1 := rfl

theorem sgnC_true : sgnC true = -1 := rfl

theorem sgnC_xor (a b : Bool) : sgnC (xor a b) = sgnC a * sgnC b := by
  cases a <;> cases b <;> simp [sgnC]

theorem star_sgnC_mul (b : Bool) (r : ℝ) :
    star (sgnC b * ((r : ℝ) : ℂ)) = sgnC b * ((r : ℝ) : ℂ) := by
  cases b <;> simp [sgnC]

/-- The bit-string dot product is additive in its first argument. -/
theorem dotBits_xor_left {n : ℕ} (c a x : Qubits n) :
    dotBits (fun i => xor (c i) (a i)) x = xor (dotBits c x) (dotBits a x) := by
  classical
  have h : ∀ k : Fin n, (xor (c k) (a k) && x k) = (c k && x k) + (a k && x k) := by
    intro k; cases hc : c k <;> cases ha : a k <;> cases hx : x k <;> simp [Bool.add_eq_xor]
  simp only [dotBits]
  rw [Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => h k), Finset.sum_add_distrib,
    Bool.add_eq_xor]

theorem hadamardN_apply' {n : ℕ} (x y : Qubits n) :
    hadamardN n x y = sgnC (dotBits y x) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) := by
  unfold hadamardN sgnC
  by_cases h : dotBits y x <;> simp [h]

/-- The diagonal of a Hadamard conjugation, written with sign characters. -/
theorem hadConj_diag {n : ℕ} (sigma : Matrix (Qubits n) (Qubits n) ℂ) (x : Qubits n) :
    (hadamardN n * sigma * (hadamardN n)ᴴ) x x
      = ∑ y : Qubits n, ∑ y' : Qubits n,
          sgnC (dotBits y' x) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) * sigma y' y *
            (sgnC (dotBits y x) * (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ)) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul,
    hadamardN_apply', star_sgnC_mul]

theorem sum_swap3 {n : ℕ} (f : Qubits n → Qubits n → PairBits n → ℂ) :
    (∑ y : Qubits n, ∑ y' : Qubits n, ∑ w : PairBits n, f y y' w)
      = ∑ w : PairBits n, ∑ y : Qubits n, ∑ y' : Qubits n, f y y' w := by
  have h1 : ∀ y : Qubits n, (∑ y' : Qubits n, ∑ w : PairBits n, f y y' w)
      = ∑ w : PairBits n, ∑ y' : Qubits n, f y y' w := fun _ => Finset.sum_comm
  simp only [h1]
  exact Finset.sum_comm

/-! ## The CNOT from the pair register into the coin -/

/-- XOR by a fixed string, as a permutation of bit strings. -/
def xorPerm {n : ℕ} (a : Qubits n) : Equiv.Perm (Qubits n) :=
  Function.Involutive.toPerm (fun y i => xor (y i) (a i))
    (fun y => by funext i; simp)

@[simp] theorem xorPerm_apply {n : ℕ} (a y : Qubits n) :
    xorPerm a y = fun i => xor (y i) (a i) := rfl

/-- The CNOT from the pair register (read through `g`) into the coin, on basis labels. -/
def coinCNOT {n : ℕ} (g : PairBits n → Qubits n) : Equiv.Perm (PairCoinBits n) :=
  Function.Involutive.toPerm (fun z => (z.1, fun i => xor (z.2 i) (g z.1 i)))
    (fun z => by
      refine Prod.ext rfl ?_
      funext i
      simp)

@[simp] theorem coinCNOT_apply {n : ℕ} (g : PairBits n → Qubits n) (z : PairCoinBits n) :
    coinCNOT g z = (z.1, fun i => xor (z.2 i) (g z.1 i)) := rfl

/-- The coin marginal after that CNOT: the virtual register whose Z value is `c xor g(bp)`. -/
def coinShift {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  traceLeft (tau.submatrix (coinCNOT g) (coinCNOT g))

theorem coinShift_apply {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (y y' : Qubits n) :
    coinShift g tau y y' = ∑ w : PairBits n,
      tau (w, fun i => xor (y i) (g w i)) (w, fun i => xor (y' i) (g w i)) := rfl

/-- **Z statistics.** Measuring the shifted coin register is measuring `c xor g(bp)`. -/
theorem densityEvent_coinShift {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (P : Qubits n → Prop) :
    densityEvent (coinShift g tau) P
      = densityEvent tau (fun z => P (fun i => xor (z.2 i) (g z.1 i))) := by
  classical
  have key : ∀ y : Qubits n, densityProb (coinShift g tau) y
      = ∑ w : PairBits n, densityProb tau (w, fun i => xor (y i) (g w i)) := by
    intro y
    simp only [densityProb, coinShift_apply, Complex.re_sum]
  unfold densityEvent
  calc ∑ y : Qubits n, (if P y then densityProb (coinShift g tau) y else 0)
      = ∑ y : Qubits n, ∑ w : PairBits n,
          (if P y then densityProb tau (w, fun i => xor (y i) (g w i)) else 0) := by
        refine Finset.sum_congr rfl (fun y _ => ?_)
        rw [key y]
        split <;> simp
    _ = ∑ w : PairBits n, ∑ y : Qubits n,
          (if P y then densityProb tau (w, fun i => xor (y i) (g w i)) else 0) :=
        Finset.sum_comm
    _ = ∑ z : PairCoinBits n,
          (if P (fun i => xor (z.2 i) (g z.1 i)) then densityProb tau z else 0) := by
        conv_rhs => rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun w _ => ?_)
        rw [← Equiv.sum_comp (xorPerm (g w))
          (fun c : Qubits n =>
            if P (fun i => xor (c i) (g w i)) then densityProb tau (w, c) else 0)]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have h1 : (fun i => xor ((xorPerm (g w) y) i) (g w i)) = y := by
          funext i; simp [Bool.xor_assoc]
        rw [h1]
        simp only [xorPerm_apply]

/-- **CNOT X-invariance** (arXiv:quant-ph/0212066v3, eq. (16), second line).
The CNOT from the pair register into the coin leaves the coin's X-basis statistics alone. -/
theorem hadConj_diag_coinShift {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (x : Qubits n) :
    (hadamardN n * coinShift g tau * (hadamardN n)ᴴ) x x
      = (hadamardN n * traceLeft tau * (hadamardN n)ᴴ) x x := by
  classical
  set s : ℂ := (((Real.sqrt 2)⁻¹ ^ n : ℝ) : ℂ) with hsdef
  rw [hadConj_diag, hadConj_diag]
  have hL : ∀ y y' : Qubits n,
      sgnC (dotBits y' x) * s * coinShift g tau y' y * (sgnC (dotBits y x) * s)
        = ∑ w : PairBits n, sgnC (dotBits y' x) * s *
            tau (w, fun i => xor (y' i) (g w i)) (w, fun i => xor (y i) (g w i)) *
            (sgnC (dotBits y x) * s) := by
    intro y y'
    rw [coinShift_apply, Finset.mul_sum, Finset.sum_mul]
  have hR : ∀ y y' : Qubits n,
      sgnC (dotBits y' x) * s * traceLeft tau y' y * (sgnC (dotBits y x) * s)
        = ∑ w : PairBits n, sgnC (dotBits y' x) * s * tau (w, y') (w, y) *
            (sgnC (dotBits y x) * s) := by
    intro y y'
    rw [show traceLeft tau y' y = ∑ w : PairBits n, tau (w, y') (w, y) from rfl,
      Finset.mul_sum, Finset.sum_mul]
  have key : ∀ w : PairBits n,
      (∑ y : Qubits n, ∑ y' : Qubits n, sgnC (dotBits y' x) * s *
          tau (w, fun i => xor (y' i) (g w i)) (w, fun i => xor (y i) (g w i)) *
          (sgnC (dotBits y x) * s))
        = ∑ y : Qubits n, ∑ y' : Qubits n,
            sgnC (dotBits y' x) * s * tau (w, y') (w, y) * (sgnC (dotBits y x) * s) := by
    intro w
    rw [← Equiv.sum_comp (xorPerm (g w)) (fun y : Qubits n => ∑ y' : Qubits n,
      sgnC (dotBits y' x) * s * tau (w, y') (w, y) * (sgnC (dotBits y x) * s))]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [← Equiv.sum_comp (xorPerm (g w)) (fun y' : Qubits n =>
      sgnC (dotBits y' x) * s * tau (w, y') (w, (xorPerm (g w)) y) *
        (sgnC (dotBits ((xorPerm (g w)) y) x) * s))]
    refine Finset.sum_congr rfl (fun y' _ => ?_)
    simp only [xorPerm_apply, dotBits_xor_left, sgnC_xor]
    cases hb : dotBits (g w) x <;> simp only [hb, sgnC_false, sgnC_true] <;> ring
  calc (∑ y : Qubits n, ∑ y' : Qubits n,
          sgnC (dotBits y' x) * s * coinShift g tau y' y * (sgnC (dotBits y x) * s))
      = ∑ y : Qubits n, ∑ y' : Qubits n, ∑ w : PairBits n, sgnC (dotBits y' x) * s *
          tau (w, fun i => xor (y' i) (g w i)) (w, fun i => xor (y i) (g w i)) *
          (sgnC (dotBits y x) * s) :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => hL y y'))
    _ = ∑ w : PairBits n, ∑ y : Qubits n, ∑ y' : Qubits n, sgnC (dotBits y' x) * s *
          tau (w, fun i => xor (y' i) (g w i)) (w, fun i => xor (y i) (g w i)) *
          (sgnC (dotBits y x) * s) := sum_swap3 _
    _ = ∑ w : PairBits n, ∑ y : Qubits n, ∑ y' : Qubits n,
          sgnC (dotBits y' x) * s * tau (w, y') (w, y) * (sgnC (dotBits y x) * s) :=
        Finset.sum_congr rfl (fun w _ => key w)
    _ = ∑ y : Qubits n, ∑ y' : Qubits n, ∑ w : PairBits n,
          sgnC (dotBits y' x) * s * tau (w, y') (w, y) * (sgnC (dotBits y x) * s) :=
        (sum_swap3 _).symm
    _ = ∑ y : Qubits n, ∑ y' : Qubits n,
          sgnC (dotBits y' x) * s * traceLeft tau y' y * (sgnC (dotBits y x) * s) :=
        Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun y' _ => (hR y y').symm))

theorem coinXFailure_coinShift {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (delta : ℝ) :
    coinXFailure (coinShift g tau) delta = coinXFailure (traceLeft tau) delta := by
  unfold coinXFailure densityEvent densityProb
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hadConj_diag_coinShift]

/-! ## The shifted coin marginal is a state -/

theorem isDensityMatrix_coinShift {n : ℕ} (g : PairBits n → Qubits n)
    (tau : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (htau : IsDensityMatrix tau) :
    IsDensityMatrix (coinShift g tau) := by
  classical
  refine ⟨PartialTraceState.posSemidef_traceLeft
    ((Matrix.posSemidef_submatrix_equiv (coinCNOT g)).mpr htau.1), ?_⟩
  rw [coinShift, PartialTraceState.trace_traceLeft, ← htau.2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (coinCNOT g) (fun z => tau z z)

/-! ## The Bell change of basis is unitary -/

theorem sum_pair_prod {n : ℕ} (f : Fin n → Bool → Bool → ℂ) :
    ∑ uv : Qubits n × Qubits n, ∏ i : Fin n, f i (uv.1 i) (uv.2 i)
      = ∏ i : Fin n, ∑ ab : Bool × Bool, f i ab.1 ab.2 := by
  classical
  have hequiv := Fintype.sum_equiv
    (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Bool) (fun _ => Bool))
    (fun w : Fin n → Bool × Bool => ∏ i : Fin n, f i (w i).1 (w i).2)
    (fun uv : Qubits n × Qubits n => ∏ i : Fin n, f i (uv.1 i) (uv.2 i))
    (fun w => by simp [Equiv.arrowProdEquivProdArrow])
  rw [← hequiv, ← Fintype.piFinset_univ,
    ← Finset.prod_univ_sum (fun _ => (Finset.univ : Finset (Bool × Bool)))
      (fun (i : Fin n) (ab : Bool × Bool) => f i ab.1 ab.2)]

/-- One-site Bell amplitude. -/
def bell1 (x y b p : Bool) : ℂ :=
  if y = Bool.xor x b then (if x && p then -((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ))
  else 0

theorem bell1_star (x y b p : Bool) : star (bell1 x y b p) = bell1 x y b p := by
  unfold bell1
  split <;> [skip; simp]
  split <;> simp

theorem bellChange_apply {n : ℕ} (uv bp : PairBits n) :
    bellChange n uv bp = ∏ i : Fin n, bell1 (uv.1 i) (uv.2 i) (bp.1 i) (bp.2 i) := by
  simp [bellChange, bell1]

theorem bell_persite_unit (x y x' y' : Bool) :
    ∑ bp : Bool × Bool, bell1 x y bp.1 bp.2 * bell1 x' y' bp.1 bp.2
      = if x = x' ∧ y = y' then (1 : ℂ) else 0 := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by simp
  cases x <;> cases y <;> cases x' <;> cases y' <;>
    simp [bell1, Fintype.sum_prod_type] <;>
    field_simp <;>
    first
      | linear_combination h2
      | linear_combination (-1 : ℂ) * h2
      | ring

/-- The Bell change of basis is unitary. -/
theorem bellChange_mul_conjTranspose (n : ℕ) :
    bellChange n * (bellChange n)ᴴ = 1 := by
  classical
  ext uv u'v'
  rw [Matrix.mul_apply]
  have hstar : ∀ ab bp : PairBits n, star (bellChange n ab bp)
      = ∏ i : Fin n, bell1 (ab.1 i) (ab.2 i) (bp.1 i) (bp.2 i) := by
    intro ab bp
    rw [bellChange_apply, star_prod]
    exact Finset.prod_congr rfl (fun i _ => bell1_star _ _ _ _)
  calc ∑ bp : PairBits n, bellChange n uv bp * (bellChange n)ᴴ bp u'v'
      = ∑ bp : PairBits n, ∏ i : Fin n, (bell1 (uv.1 i) (uv.2 i) (bp.1 i) (bp.2 i)
          * bell1 (u'v'.1 i) (u'v'.2 i) (bp.1 i) (bp.2 i)) := by
        refine Finset.sum_congr rfl (fun bp _ => ?_)
        rw [Matrix.conjTranspose_apply, bellChange_apply, hstar, ← Finset.prod_mul_distrib]
    _ = ∏ i : Fin n, ∑ ab : Bool × Bool,
          bell1 (uv.1 i) (uv.2 i) ab.1 ab.2 * bell1 (u'v'.1 i) (u'v'.2 i) ab.1 ab.2 :=
        sum_pair_prod
          (fun i b p => bell1 (uv.1 i) (uv.2 i) b p * bell1 (u'v'.1 i) (u'v'.2 i) b p)
    _ = ∏ i : Fin n, (if uv.1 i = u'v'.1 i ∧ uv.2 i = u'v'.2 i then (1 : ℂ) else 0) :=
        Finset.prod_congr rfl (fun i _ => bell_persite_unit _ _ _ _)
    _ = (1 : Matrix (PairBits n) (PairBits n) ℂ) uv u'v' := by
        rw [Matrix.one_apply]
        by_cases h : uv = u'v'
        · rw [if_pos h]
          refine Finset.prod_eq_one (fun i _ => ?_)
          rw [if_pos ⟨by rw [h], by rw [h]⟩]
        · rw [if_neg h]
          have hex : ∃ i : Fin n, ¬ (uv.1 i = u'v'.1 i ∧ uv.2 i = u'v'.2 i) := by
            by_contra hc
            push_neg at hc
            exact h (Prod.ext (funext fun i => (hc i).1) (funext fun i => (hc i).2))
          obtain ⟨i, hi⟩ := hex
          exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-! ## Partial trace under a `U ⊗ I` conjugation -/

theorem kron_eq {A B : Type*} (U : Matrix A A ℂ) (V : Matrix B B ℂ) :
    Matrix.kronecker U V = U ⊗ₖ V := rfl

/-- The single-entry matrix used to read one entry of a partial trace as a trace. -/
def unitCell {B : Type*} [DecidableEq B] (y y' : B) : Matrix B B ℂ :=
  Matrix.of fun b b' => (if b = y' then (1 : ℂ) else 0) * (if b' = y then (1 : ℂ) else 0)

theorem traceLeft_eq_trace {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : Matrix (A × B) (A × B) ℂ) (y y' : B) :
    traceLeft N y y' = (N * Matrix.kronecker (1 : Matrix A A ℂ) (unitCell y y')).trace := by
  classical
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.one_apply, unitCell,
    Fintype.sum_prod_type, traceLeft]

theorem traceLeft_kron_conj {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (U : Matrix A A ℂ) (hU : U * Uᴴ = 1) (M : Matrix (A × B) (A × B) ℂ) :
    traceLeft ((Matrix.kronecker U (1 : Matrix B B ℂ))ᴴ * M
        * Matrix.kronecker U (1 : Matrix B B ℂ)) = traceLeft M := by
  classical
  ext y y'
  rw [traceLeft_eq_trace, traceLeft_eq_trace]
  set K : Matrix (A × B) (A × B) ℂ := Matrix.kronecker (1 : Matrix A A ℂ) (unitCell y y')
    with hK
  set Bm : Matrix (A × B) (A × B) ℂ := Matrix.kronecker U (1 : Matrix B B ℂ) with hBm
  have hBK : Bm * K * Bmᴴ = K := by
    rw [hBm, hK, kron_eq, kron_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_one, hU]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hBK]

/-! ## The post-Bell-basis state and the two virtual coin registers -/

/-- The state in the Bell basis of the pairs. -/
def bellConj {n : ℕ} (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) :
    Matrix (PairCoinBits n) (PairCoinBits n) ℂ :=
  (Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ * rho
    * Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ)

theorem isDensityMatrix_bellConj {n : ℕ} (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ)
    (h : IsDensityMatrix rho) : IsDensityMatrix (bellConj rho) := by
  classical
  refine ⟨h.1.conjTranspose_mul_mul_same _, ?_⟩
  have hBB : (Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))
      * (Matrix.kronecker (bellChange n) (1 : Matrix (Qubits n) (Qubits n) ℂ))ᴴ = 1 := by
    rw [kron_eq, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, bellChange_mul_conjTranspose,
      Matrix.one_kronecker_one]
  rw [bellConj, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hBB, Matrix.mul_one,
    h.2]

theorem traceLeft_bellConj {n : ℕ} (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) :
    traceLeft (bellConj rho) = traceLeft rho :=
  traceLeft_kron_conj (bellChange n) (bellChange_mul_conjTranspose n) rho

/-- A virtual coin register of eq. (16): the coin after the CNOT controlled by `g` of the
Bell-basis error labels. -/
def coinReg {n : ℕ} (g : PairBits n → Qubits n)
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ :=
  coinShift g (bellConj rho)

theorem isDensityMatrix_coinReg {n : ℕ} (g : PairBits n → Qubits n)
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (h : IsDensityMatrix rho) :
    IsDensityMatrix (coinReg g rho) :=
  isDensityMatrix_coinShift g _ (isDensityMatrix_bellConj rho h)

/-- The X statistics of a virtual coin register are the X statistics of the physical coins. -/
theorem coinXFailure_coinReg {n : ℕ} (g : PairBits n → Qubits n)
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (delta : ℝ) :
    coinXFailure (coinReg g rho) delta = coinXFailure (traceLeft rho) delta := by
  rw [coinReg, coinXFailure_coinShift, traceLeft_bellConj]

/-- The Z statistics of a virtual coin register are those of `c xor g(bp)`. -/
theorem coinZFailure_coinReg {n : ℕ} (g : PairBits n → Qubits n)
    (rho : Matrix (PairCoinBits n) (PairCoinBits n) ℂ) (delta epsilon : ℝ) :
    coinZFailure (coinReg g rho) delta epsilon
      = densityEvent (bellConj rho) (fun z => (n : ℝ) * (entropyGap delta + epsilon)
          ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => xor (z.2 i) (g z.1 i)) : ℝ)|) := by
  rw [coinZFailure, coinReg, densityEvent_coinShift]

/-! ## Exponential smallness is closed under sums and domination -/

theorem expSmall_of_le {f g : ℕ → ℝ} (hg : ExponentiallySmall g) (h : ∀ n, f n ≤ g n) :
    ExponentiallySmall f := by
  obtain ⟨C, hC, n0, hn0⟩ := hg
  exact ⟨C, hC, n0, fun n hn => le_trans (h n) (hn0 n hn)⟩

theorem expSmall_add {f g : ℕ → ℝ} (hf : ExponentiallySmall f) (hg : ExponentiallySmall g) :
    ExponentiallySmall (fun n => f n + g n) := by
  obtain ⟨C1, hC1, n1, h1⟩ := hf
  obtain ⟨C2, hC2, n2, h2⟩ := hg
  set C : ℝ := min C1 C2 with hCdef
  have hCpos : 0 < C := lt_min hC1 hC2
  refine ⟨C / 2, by positivity, max (max n1 n2) ⌈2 * Real.log 2 / C⌉₊, ?_⟩
  intro n hn
  have hn1 : n1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : n2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hn3 : ⌈2 * Real.log 2 / C⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hnR : 2 * Real.log 2 / C ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hn3)
  have hnn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hb1 : f n ≤ Real.exp (-C * n) :=
    le_trans (h1 n hn1) (Real.exp_le_exp.mpr (by nlinarith [min_le_left C1 C2]))
  have hb2 : g n ≤ Real.exp (-C * n) :=
    le_trans (h2 n hn2) (Real.exp_le_exp.mpr (by nlinarith [min_le_right C1 C2]))
  have hlog : Real.log 2 ≤ C * n / 2 := by
    rw [div_le_iff₀ hCpos] at hnR
    linarith
  have hexp : (2 : ℝ) * Real.exp (-C * n) ≤ Real.exp (-(C / 2) * n) := by
    have h2e : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    calc (2 : ℝ) * Real.exp (-C * n)
        = Real.exp (Real.log 2) * Real.exp (-C * n) := by rw [← h2e]
      _ ≤ Real.exp (C * n / 2) * Real.exp (-C * n) := by gcongr
      _ = Real.exp (-(C / 2) * n) := by rw [← Real.exp_add]; ring_nf
  have : f n + g n ≤ 2 * Real.exp (-C * n) := by linarith
  exact le_trans this hexp

end GLLP2

/-! ## The theorem -/

theorem solution
    (delta : ℝ) (hdelta : 0 ≤ delta ∧ delta ≤ 1 / 2)
    (rho : (n : ℕ) → Matrix (PairCoinBits n) (PairCoinBits n) ℂ)
    (hstate : ∀ n, IsDensityMatrix (rho n))
    (hbalanced : ExponentiallySmall
      (fun n => coinXFailure (traceLeft (rho n)) delta)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ExponentiallySmall (fun n => phaseBitGapFailure (rho n) delta epsilon) := by
  classical
  intro epsilon hepsilon
  -- the two virtual coin registers of eq. (16)
  have hXb : ExponentiallySmall
      (fun n => coinXFailure (GLLP2.coinReg (fun w : PairBits n => w.1) (rho n)) delta) := by
    have hfun : (fun n => coinXFailure (GLLP2.coinReg (fun w : PairBits n => w.1) (rho n)) delta)
        = fun n => coinXFailure (traceLeft (rho n)) delta := by
      funext n; exact GLLP2.coinXFailure_coinReg _ _ _
    rw [hfun]; exact hbalanced
  have hXp : ExponentiallySmall
      (fun n => coinXFailure (GLLP2.coinReg (fun w : PairBits n => w.2) (rho n)) delta) := by
    have hfun : (fun n => coinXFailure (GLLP2.coinReg (fun w : PairBits n => w.2) (rho n)) delta)
        = fun n => coinXFailure (traceLeft (rho n)) delta := by
      funext n; exact GLLP2.coinXFailure_coinReg _ _ _
    rw [hfun]; exact hbalanced
  -- Lemma 1 applied to each of them
  have hZb := complementary_coin_concentration delta hdelta
    (fun n => GLLP2.coinReg (fun w : PairBits n => w.1) (rho n))
    (fun n => GLLP2.isDensityMatrix_coinReg _ _ (hstate n)) hXb epsilon hepsilon
  have hZp := complementary_coin_concentration delta hdelta
    (fun n => GLLP2.coinReg (fun w : PairBits n => w.2) (rho n))
    (fun n => GLLP2.isDensityMatrix_coinReg _ _ (hstate n)) hXp epsilon hepsilon
  -- rewrite both as events of the Bell-basis state
  have hswap : ∀ (n : ℕ) (z : PairCoinBits n) (u : Qubits n),
      (fun i => xor (z.2 i) (u i)) = (fun i => xor (u i) (z.2 i)) := by
    intro n z u; funext i; exact Bool.xor_comm _ _
  have hdevb : ExponentiallySmall (fun n => densityEvent (GLLP2.bellConj (rho n))
      (fun z => (n : ℝ) * (entropyGap delta + epsilon)
        ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)|)) := by
    have hfun : (fun n => coinZFailure
          (GLLP2.coinReg (fun w : PairBits n => w.1) (rho n)) delta epsilon)
        = fun n => densityEvent (GLLP2.bellConj (rho n))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.1 i) (z.2 i)) : ℝ)|) := by
      funext n
      rw [GLLP2.coinZFailure_coinReg]
      congr 1
      funext z
      rw [hswap n z z.1.1]
    rw [hfun] at hZb
    exact hZb
  have hdevp : ExponentiallySmall (fun n => densityEvent (GLLP2.bellConj (rho n))
      (fun z => (n : ℝ) * (entropyGap delta + epsilon)
        ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)|)) := by
    have hfun : (fun n => coinZFailure
          (GLLP2.coinReg (fun w : PairBits n => w.2) (rho n)) delta epsilon)
        = fun n => densityEvent (GLLP2.bellConj (rho n))
          (fun z => (n : ℝ) * (entropyGap delta + epsilon)
            ≤ |(n : ℝ) / 2 - (hammingWeight (fun i => Bool.xor (z.1.2 i) (z.2 i)) : ℝ)|) := by
      funext n
      rw [GLLP2.coinZFailure_coinReg]
      congr 1
      funext z
      rw [hswap n z z.1.2]
    rw [hfun] at hZp
    exact hZp
  -- and feed them to the published reduction
  refine GLLP2.expSmall_of_le (GLLP2.expSmall_add hdevb hdevp) (fun n => ?_)
  exact QKD.GLLP.phaseBitGapFailure_le_coin_deviations (rho n) (hstate n) delta epsilon

end
