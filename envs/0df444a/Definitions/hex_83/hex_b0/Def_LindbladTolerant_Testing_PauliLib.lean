-- Prove2me | Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
-- name    : LindbladTolerant_Testing_PauliLib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T20:18:02.88514+00:00
-- url     : https://prove2.me/theorems/83b08ec0-5875-5b7a-92f2-837bf0a5caeb
-- title:
--   Pauli algebra toolkit: product-form matrices, Pauli products, orthogonality, expansion, Bell basis
-- statement:
--   Pauli-algebra toolkit for $n$-qubit operators, indexed by bit strings $x\in\{0,1\}^n$.
--
--   For a family of $2\times2$ matrices $A_1,\dots,A_n$ the **product-form matrix** is $(\bigotimes_iA_i)_{x,y}=\prod_iA_i(x_i,y_i)$; products, traces, adjoints and transposes of product-form matrices factor over the qubits. For single-qubit Paulis $\sigma_0=I,\sigma_1=X,\sigma_2=Y,\sigma_3=Z$ one has $\sigma_a\sigma_b=\omega(a,b)\,\sigma_{a\star b}$, where $a\star b$ is the label of the product and $\omega(a,b)\in\{1,\pm i\}$ its phase; for Pauli strings $P,Q$,
--
--   $$P_pP_q=\Big(\prod_i\omega(p_i,q_i)\Big)P_{p\star q},\qquad \operatorname{Tr}(P_pP_q)=2^n\delta_{pq}.$$
--
--   Consequently every operator has the Pauli expansion $X=\sum_pc_p(X)P_p$ with normalized coefficients $c_p(X)=\operatorname{Tr}(P_pX)/2^n$; the normalized Pauli vectors $|P_p\rangle\!\rangle$ form an orthonormal basis of $\mathcal H\otimes\mathcal H$ (Bell basis), $\langle\!\langle P_p|L\rangle\!\rangle=c_p(L)$, Parseval's identity $\langle\!\langle L|L\rangle\!\rangle=\sum_p|c_p(L)|^2$ holds, and there are exactly $4^{|S|}$ Pauli strings supported in a set $S$ of qubits. An operator whose Pauli coefficients vanish outside strings supported in $S$ is the corresponding partial Pauli sum ($k$-locality, Definition 2.9).
--
--   These identities underlie Pauli orthogonality used in Section 4.1 (Pauli-vector measurements, Eq. (47)) and in the locality bounds of Lemma 2.10.
-- source:
--   Bao–Cai–Shang, Optimal Tolerant Testing of Lindbladian Dissipation, STOC 2027 #238, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/238.pdf, §2.1 notation, §4.1 Eq. (47), Definition 2.9

import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators ComplexConjugate Matrix

namespace LindbladTolerant.Testing.PL
open LindbladTolerant.Testing

def prodMat {n : ℕ} (A : Fin n → Matrix Bool Bool ℂ) : Op (Qubits n) :=
  fun x y => ∏ i, A i (x i) (y i)

def mulLabel (a b : Fin 4) : Fin 4 :=
  if a = 0 then b else if b = 0 then a else if a = b then 0 else 6 - a - b

def mulPhase (a b : Fin 4) : ℂ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then Complex.I else -Complex.I

variable {n : ℕ}

theorem pauliMatrix_eq_prodMat (p : Pauli n) :
    pauliMatrix p = prodMat (fun i => onePauli (p i)) := rfl

theorem prodMat_mul (A B : Fin n → Matrix Bool Bool ℂ) :
    prodMat A * prodMat B = prodMat (fun i => A i * B i) := by
  ext x y
  simp only [prodMat, Matrix.mul_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.prod_mul_distrib]

theorem trace_prodMat (A : Fin n → Matrix Bool Bool ℂ) :
    (prodMat A).trace = ∏ i, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag, prodMat]
  rw [Fintype.prod_sum]

theorem prodMat_conjTranspose (A : Fin n → Matrix Bool Bool ℂ) :
    (prodMat A)ᴴ = prodMat (fun i => (A i)ᴴ) := by
  ext x y
  simp [prodMat, Matrix.conjTranspose_apply, star_prod]

theorem prodMat_transpose (A : Fin n → Matrix Bool Bool ℂ) :
    (prodMat A)ᵀ = prodMat (fun i => (A i)ᵀ) := by
  ext x y; rfl

theorem prodMat_one : prodMat (fun _ : Fin n => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext x y
  simp only [prodMat, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

theorem prodMat_smul (c : Fin n → ℂ) (A : Fin n → Matrix Bool Bool ℂ) :
    prodMat (fun i => c i • A i) = (∏ i, c i) • prodMat A := by
  ext x y
  simp [prodMat, Finset.prod_mul_distrib]

theorem fin4_neg_one : (-1 : Fin 4) = 3 := by decide
theorem fin4_neg_three : (-3 : Fin 4) = 1 := by decide

theorem onePauli_mul (a b : Fin 4) :
    onePauli a * onePauli b = mulPhase a b • onePauli (mulLabel a b) := by
  fin_cases a <;> fin_cases b <;> simp (config := {decide := true}) only [mulLabel, mulPhase] <;>
    ext x y <;> fin_cases x <;> fin_cases y <;> simp [onePauli, Matrix.mul_apply, fin4_neg_one, fin4_neg_three]

theorem trace_onePauli (a : Fin 4) : (onePauli a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;> simp [Matrix.trace, onePauli]

theorem onePauli_isHermitian (a : Fin 4) : (onePauli a).IsHermitian := by
  ext x y
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [onePauli, Matrix.conjTranspose_apply]

theorem onePauli_transpose (a : Fin 4) :
    (onePauli a)ᵀ = (if a = 2 then -1 else 1 : ℂ) • onePauli a := by
  ext x y
  fin_cases a <;> fin_cases x <;> fin_cases y <;> simp [onePauli, Matrix.transpose_apply]

theorem mulLabel_self (a : Fin 4) : mulLabel a a = 0 := by
  fin_cases a <;> simp [mulLabel]

theorem mulPhase_self (a : Fin 4) : mulPhase a a = 1 := by
  simp [mulPhase]

theorem onePauli_zero : onePauli 0 = 1 := by
  ext x y; simp [onePauli, Matrix.one_apply]

theorem pauliMatrix_mul (p q : Pauli n) :
    pauliMatrix p * pauliMatrix q =
      (∏ i, mulPhase (p i) (q i)) • pauliMatrix (fun i => mulLabel (p i) (q i)) := by
  rw [pauliMatrix_eq_prodMat, pauliMatrix_eq_prodMat, pauliMatrix_eq_prodMat, prodMat_mul]
  simp only [onePauli_mul]
  rw [prodMat_smul]

theorem pauliMatrix_isHermitian (p : Pauli n) : (pauliMatrix p).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [pauliMatrix_eq_prodMat, prodMat_conjTranspose]
  congr 1; funext i; exact onePauli_isHermitian (p i)

theorem pauliMatrix_zero : pauliMatrix (0 : Pauli n) = 1 := by
  rw [pauliMatrix_eq_prodMat]
  simp only [Pi.zero_apply, onePauli_zero]
  exact prodMat_one

theorem pauliMatrix_mul_self (p : Pauli n) : pauliMatrix p * pauliMatrix p = 1 := by
  rw [pauliMatrix_mul]
  simp only [mulPhase_self, mulLabel_self, Finset.prod_const_one, one_smul]
  exact pauliMatrix_zero

theorem pauliMatrix_transpose (p : Pauli n) :
    (pauliMatrix p)ᵀ = (∏ i, (if p i = 2 then -1 else 1 : ℂ)) • pauliMatrix p := by
  rw [pauliMatrix_eq_prodMat, prodMat_transpose]
  simp only [onePauli_transpose]
  rw [prodMat_smul]

theorem phase_trace_factor (a b : Fin 4) :
    mulPhase a b * (onePauli (mulLabel a b)).trace = if a = b then 2 else 0 := by
  rw [trace_onePauli]
  fin_cases a <;> fin_cases b <;> simp (config := {decide := true}) [mulLabel, mulPhase, fin4_neg_one, fin4_neg_three]

/-- Pauli orthogonality: `Tr(P_p P_q) = 2^n δ_{pq}`. -/
theorem trace_pauli_mul (p q : Pauli n) :
    (pauliMatrix p * pauliMatrix q).trace = if p = q then (2 : ℂ)^n else 0 := by
  rw [pauliMatrix_mul, Matrix.trace_smul, pauliMatrix_eq_prodMat, trace_prodMat, smul_eq_mul,
    ← Finset.prod_mul_distrib]
  simp only [phase_trace_factor]
  rw [Finset.prod_ite_zero]
  by_cases h : p = q
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hc; exact h (funext fun i => hc i (Finset.mem_univ i))

theorem onePauli_sum_mul (u v x y : Bool) :
    ∑ a : Fin 4, onePauli a u v * onePauli a x y = if u = y ∧ v = x then 2 else 0 := by
  rw [Fin.sum_univ_four]
  cases u <;> cases v <;> cases x <;> cases y <;> simp [onePauli] <;> ring_nf

theorem pauli_sum_mul (u v x y : Qubits n) :
    ∑ p : Pauli n, pauliMatrix p u v * pauliMatrix p x y =
      if u = y ∧ v = x then (2 : ℂ)^n else 0 := by
  simp only [pauliMatrix, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a => onePauli a (u i) (v i) * onePauli a (x i) (y i))]
  simp only [onePauli_sum_mul]
  rw [Finset.prod_ite_zero]
  by_cases h : u = y ∧ v = x
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rw [if_neg, if_neg h]
    intro hc
    exact h ⟨funext fun i => (hc i (Finset.mem_univ i)).1, funext fun i => (hc i (Finset.mem_univ i)).2⟩

/-- Pauli expansion of an arbitrary operator. -/
theorem pauli_expansion (X : Op (Qubits n)) :
    X = ∑ p, pauliCoefficient X p • pauliMatrix p := by
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoefficient, Matrix.trace,
    Matrix.diag, Matrix.mul_apply]
  have h2 : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ two_ne_zero
  have e : ∀ p : Pauli n, (∑ u, ∑ v, pauliMatrix p u v * X v u) / 2^n * pauliMatrix p x y =
      ∑ u, ∑ v, X v u * (pauliMatrix p u v * pauliMatrix p x y) / 2^n := by
    intro p
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    ring
  rw [Finset.sum_congr rfl (fun p _ => e p), Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Pauli n)))]
  simp_rw [← Finset.sum_div, ← Finset.mul_sum, pauli_sum_mul]
  simp only [mul_ite, mul_zero, ite_div, zero_div]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp [h2]
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; apply Finset.sum_eq_zero; intro c _; simp [hb]
  · simp

theorem card_qubits : (Fintype.card (Qubits n) : ℝ) = 2^n := by
  simp [Qubits]

theorem ket_inner (M N : Op (Qubits n)) :
    ∑ i, star (ket M i) * ket N i = (Mᴴ * N).trace / 2^n := by
  simp only [ket, card_qubits, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  have hs : ((Real.sqrt (2^n) : ℝ) : ℂ) * ((Real.sqrt (2^n) : ℝ) : ℂ) = (2:ℂ)^n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hs]

/-- Normalized Pauli vectors are orthonormal. -/
theorem ket_pauli_inner (p q : Pauli n) :
    ∑ i, star (ket (pauliMatrix p) i) * ket (pauliMatrix q) i = if p = q then 1 else 0 := by
  rw [ket_inner, (pauliMatrix_isHermitian p).eq, trace_pauli_mul]
  split_ifs <;> simp

/-- The overlap of a Pauli vector with a vectorized operator is its normalized Pauli coefficient. -/
theorem ket_pauli_inner_ket (p : Pauli n) (L : Op (Qubits n)) :
    ∑ i, star (ket (pauliMatrix p) i) * ket L i = pauliCoefficient L p := by
  rw [ket_inner, (pauliMatrix_isHermitian p).eq]; rfl

/-- Pauli-vector expansion of a vectorized operator. -/
theorem ket_expansion (L : Op (Qubits n)) :
    ket L = ∑ p, pauliCoefficient L p • ket (pauliMatrix p) := by
  funext i
  conv_lhs => rw [pauli_expansion L]
  simp only [ket, Matrix.sum_apply, Matrix.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_div, mul_div_assoc]

/-- Parseval: `‖ket L‖² = ∑_p |c_p|²`. -/
theorem ket_norm_sq (L : Op (Qubits n)) :
    ∑ i, Complex.normSq (ket L i) = ∑ p, Complex.normSq (pauliCoefficient L p) := by
  have h1 : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := by
    intro z; rw [Complex.normSq_eq_conj_mul_self]; rfl
  apply Complex.ofReal_injective
  push_cast
  simp only [h1]
  have e : ∀ i, star (ket L i) * ket L i = ∑ p, pauliCoefficient L p * (star (ket L i) * ket (pauliMatrix p) i) := by
    intro i
    conv_lhs => arg 2; rw [ket_expansion L]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_); ring
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [← Finset.mul_sum]
  have : ∑ i, star (ket L i) * ket (pauliMatrix p) i = star (pauliCoefficient L p) := by
    rw [← ket_pauli_inner_ket, star_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [star_mul, star_star, mul_comm]
  rw [this, mul_comm]

/-- Completeness of the Pauli-vector (Bell) basis. -/
theorem bell_completeness :
    ∑ p : Pauli n, outer (ket (pauliMatrix p)) (ket (pauliMatrix p)) = 1 := by
  ext i j
  have hs : ((Real.sqrt (2^n) : ℝ) : ℂ) * ((Real.sqrt (2^n) : ℝ) : ℂ) = (2:ℂ)^n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  have h2 : (2 : ℂ)^n ≠ 0 := pow_ne_zero _ two_ne_zero
  simp only [Matrix.sum_apply, outer, ket, card_qubits]
  have e : ∀ p : Pauli n, pauliMatrix p i.1 i.2 / ((Real.sqrt (2^n) : ℝ) : ℂ) *
      star (pauliMatrix p j.1 j.2 / ((Real.sqrt (2^n) : ℝ) : ℂ)) =
      pauliMatrix p i.1 i.2 * pauliMatrix p j.2 j.1 / 2^n := by
    intro p
    have hh := congrFun (congrFun (pauliMatrix_isHermitian p) j.2) j.1
    rw [Matrix.conjTranspose_apply] at hh
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hs, ← Complex.star_def, hh]
  rw [Finset.sum_congr rfl (fun p _ => e p), ← Finset.sum_div, pauli_sum_mul, Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp [h2]
  · have : ¬ (i.1 = j.1 ∧ i.2 = j.2) := fun hc => h (Prod.ext hc.1 hc.2)
    simp [this, h]

/-- Number of Pauli strings supported inside a set `s`. -/
theorem card_support_subset (s : Finset (Fin n)) :
    (Finset.univ.filter (fun p : Pauli n => support p ⊆ s)).card = 4 ^ s.card := by
  have : Finset.univ.filter (fun p : Pauli n => support p ⊆ s) =
      Fintype.piFinset (fun i => if i ∈ s then (Finset.univ : Finset (Fin 4)) else {0}) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, support,
      Finset.subset_iff]
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simp [hi]
      · simp only [hi, if_false, Finset.mem_singleton]
        by_contra hc; exact hi (h hc)
    · intro h i hi
      by_contra hs
      have := h i
      simp only [hs, if_false, Finset.mem_singleton] at this
      exact hi this
  rw [this, Fintype.card_piFinset]
  have hc : ∀ i, (if i ∈ s then (Finset.univ : Finset (Fin 4)) else {0}).card =
      if i ∈ s then 4 else 1 := by intro i; split_ifs <;> simp
  simp only [hc]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem support_mulLabel_subset (p q : Pauli n) :
    support (fun i => mulLabel (p i) (q i)) ⊆ support p ∪ support q := by
  intro i
  simp only [support, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  intro h
  by_contra hc
  push Not at hc
  apply h
  rw [hc.1, hc.2]; rfl

/-- A k-local operator is a combination of Paulis supported in its support set. -/
theorem local_expansion (L : Op (Qubits n)) (s : Finset (Fin n))
    (h : ∀ p : Pauli n, ¬ support p ⊆ s → pauliCoefficient L p = 0) :
    L = ∑ p ∈ Finset.univ.filter (fun p : Pauli n => support p ⊆ s),
      pauliCoefficient L p • pauliMatrix p := by
  rw [Finset.sum_filter]
  conv_lhs => rw [pauli_expansion L]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  split_ifs with hp
  · rfl
  · rw [h p hp, zero_smul]

end LindbladTolerant.Testing.PL


