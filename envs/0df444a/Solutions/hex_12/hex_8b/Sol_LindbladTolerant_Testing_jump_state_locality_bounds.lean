-- Prove2me | solution 1 for LindbladTolerant.Testing.jump_state_locality_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:18:53.49774+00:00
-- url     : https://prove2.me/submissions/4ab04b4c-e84f-4436-bfab-e9f1f03859c9

import Definitions.hex_83.hex_b0.Def_LindbladTolerant_Testing_PauliLib
import Theorems.hex_bf.hex_ac.Thm_LindbladTolerant_Testing_canonical_jump_block

set_option autoImplicit false
open scoped ComplexOrder
noncomputable section
open scoped BigOperators ComplexConjugate Matrix

namespace LindbladTolerant.Testing.M210
open LindbladTolerant.Testing

attribute [local instance] Classical.propDecidable

variable {n : ℕ}

def xorQ (x t : Qubits n) : Qubits n := fun i => xor (x i) (t i)

lemma xorQ_invol (t : Qubits n) : Function.Involutive (fun x => xorQ x t) := by
  intro x; funext i; simp [xorQ]

def rel (s : Finset (Fin n)) (x y : Qubits n) : Prop := ∀ i, i ∉ s → x i = y i

lemma card_rel (s : Finset (Fin n)) (x : Qubits n) :
    (Finset.univ.filter (fun y => rel s x y)).card = 2 ^ s.card := by
  have : Finset.univ.filter (fun y => rel s x y) =
      Fintype.piFinset (fun i => if i ∈ s then (Finset.univ : Finset Bool) else {x i}) := by
    ext y
    rw [Finset.mem_filter, Fintype.mem_piFinset]
    simp only [Finset.mem_univ, true_and]
    unfold rel
    constructor
    · intro h i
      by_cases hi : i ∈ s
      · simp [hi]
      · simp [hi, h i hi]
    · intro h i hi
      have := h i
      simp [hi] at this
      exact this.symm
  rw [this, Fintype.card_piFinset]
  have hc : ∀ i, (if i ∈ s then (Finset.univ : Finset Bool) else {x i}).card =
      if i ∈ s then 2 else 1 := by intro i; split_ifs <;> simp
  simp_rw [hc]
  rw [Finset.prod_ite_mem]
  simp

lemma rel_xor (s : Finset (Fin n)) (t x y : Qubits n) :
    rel s (xorQ x t) (xorQ y t) ↔ rel s x y := by
  unfold rel xorQ
  constructor
  · intro h i hi; have := h i hi; cases hx : x i <;> cases hy : y i <;> cases ht : t i <;> simp_all
  · intro h i hi; rw [h i hi]

/-- Key operator bound for operators supported on `s`. -/
theorem key_bound (s : Finset (Fin n)) (L : Op (Qubits n))
    (h0 : ∀ x y, ¬ rel s x y → L x y = 0)
    (hT : ∀ t : Qubits n, (∀ i ∈ s, t i = false) → ∀ x y, L (xorQ x t) (xorQ y t) = L x y)
    (w : Qubits n → ℂ) :
    ∑ x, Complex.normSq (∑ y, L x y * w y) ≤
      (2 ^ s.card / (Fintype.card (Qubits n) : ℝ)) *
        (∑ x, ∑ y, Complex.normSq (L x y)) * ∑ y, Complex.normSq (w y) := by
  set A : Qubits n → ℝ := fun x => ∑ y, Complex.normSq (L x y) with hA
  set B : Qubits n → ℝ := fun x => ∑ y, if rel s x y then Complex.normSq (w y) else 0 with hB
  -- Step 1: Cauchy–Schwarz rowwise
  have step1 : ∀ x, Complex.normSq (∑ y, L x y * w y) ≤ A x * B x := by
    intro x
    have hrw : ∑ y, L x y * w y = ∑ y, L x y * (if rel s x y then w y else 0) := by
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : rel s x y
      · simp [h]
      · simp [h, h0 x y h]
    rw [hrw]
    have h1 : ‖∑ y, L x y * (if rel s x y then w y else 0)‖ ≤
        ∑ y, ‖L x y‖ * ‖(if rel s x y then w y else 0)‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl (fun y _ => ?_)
      rw [norm_mul]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun y => ‖L x y‖)
      (fun y => ‖(if rel s x y then w y else 0)‖)
    rw [Complex.normSq_eq_norm_sq]
    calc ‖∑ y, L x y * (if rel s x y then w y else 0)‖ ^ 2
        ≤ (∑ y, ‖L x y‖ * ‖(if rel s x y then w y else 0)‖) ^ 2 := by
          gcongr
      _ ≤ _ := h2
      _ = A x * B x := by
          simp only [hA, hB]
          congr 1
          · exact Finset.sum_congr rfl (fun y _ => by rw [Complex.normSq_eq_norm_sq])
          · refine Finset.sum_congr rfl (fun y _ => ?_)
            by_cases h : rel s x y
            · simp [h, Complex.normSq_eq_norm_sq]
            · simp [h]
  -- Step 2: swap
  set T : Qubits n → ℝ := fun y => ∑ x, if rel s x y then A x else 0 with hTdef
  have step2 : ∑ x, A x * B x = ∑ y, Complex.normSq (w y) * T y := by
    simp only [hB, hTdef, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun x _ => ?_))
    by_cases h : rel s x y <;> simp [h, mul_comm]
  -- A is translation invariant
  have hAinv : ∀ t : Qubits n, (∀ i ∈ s, t i = false) → ∀ x, A (xorQ x t) = A x := by
    intro t ht x
    simp only [hA]
    rw [← Equiv.sum_comp ((xorQ_invol t).toPerm)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [Function.Involutive.coe_toPerm]
    rw [hT t ht]
  -- T is constant
  have hTconst : ∀ y y', T y = T y' := by
    intro y y'
    let t : Qubits n := fun i => if i ∈ s then false else xor (y i) (y' i)
    have ht : ∀ i ∈ s, t i = false := by intro i hi; simp [t, hi]
    have e1 : T (xorQ y t) = T y := by
      simp only [hTdef]
      conv_lhs => rw [← Equiv.sum_comp ((xorQ_invol t).toPerm)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      simp only [Function.Involutive.coe_toPerm]
      simp only [rel_xor, hAinv t ht]
    have e2 : T (xorQ y t) = T y' := by
      simp only [hTdef]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      have : rel s x (xorQ y t) ↔ rel s x y' := by
        unfold rel
        refine forall_congr' (fun i => imp_congr_right (fun hi => ?_))
        simp only [xorQ, t, hi, if_false]
        cases y i <;> cases y' i <;> simp
      simp [this]
    rw [← e1, e2]
  -- sum of T
  have hsumT : ∑ y, T y = 2 ^ s.card * ∑ x, A x := by
    simp only [hTdef]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, card_rel, nsmul_eq_mul]
    push_cast; ring
  have hcard : (0 : ℝ) < Fintype.card (Qubits n) := by
    exact_mod_cast Fintype.card_pos
  have hTval : ∀ y, T y = 2 ^ s.card / (Fintype.card (Qubits n) : ℝ) * ∑ x, A x := by
    intro y
    have : ∑ y', T y' = (Fintype.card (Qubits n) : ℝ) * T y := by
      rw [Finset.sum_congr rfl (fun y' _ => hTconst y' y)]
      simp
    rw [hsumT] at this
    field_simp
    linarith
  calc ∑ x, Complex.normSq (∑ y, L x y * w y) ≤ ∑ x, A x * B x :=
        Finset.sum_le_sum (fun x _ => step1 x)
    _ = ∑ y, Complex.normSq (w y) * T y := step2
    _ = _ := by
        simp only [hTval, hA]
        rw [← Finset.sum_mul]
        ring

end LindbladTolerant.Testing.M210

namespace LindbladTolerant.Testing.M210
open LindbladTolerant.Testing

section Gram
variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J]

def ip (u v : ι → ℂ) : ℂ := ∑ i, star (u i) * v i

lemma normSq_ip_le (u v : ι → ℂ) :
    Complex.normSq (ip u v) ≤ (∑ i, Complex.normSq (u i)) * ∑ i, Complex.normSq (v i) := by
  have h1 : ‖ip u v‖ ≤ ∑ i, ‖u i‖ * ‖v i‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_mul, norm_star]
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  rw [Complex.normSq_eq_norm_sq]
  calc ‖ip u v‖ ^ 2 ≤ (∑ i, ‖u i‖ * ‖v i‖) ^ 2 := by gcongr
    _ ≤ _ := h2
    _ = _ := by
      congr 1 <;> exact Finset.sum_congr rfl (fun i _ => by rw [Complex.normSq_eq_norm_sq])

lemma form_outer (u v : ι → ℂ) :
    star v ⬝ᵥ (outer u u *ᵥ v) = (Complex.normSq (ip u v) : ℂ) := by
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [dotProduct, Matrix.mulVec, outer, ip, Pi.star_apply]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp [mul_comm, mul_left_comm, mul_assoc]

def gram (c : J → ℝ) (u : J → ι → ℂ) : Matrix ι ι ℂ :=
  ∑ j, (c j : ℂ) • outer (u j) (u j)

lemma gram_form (c : J → ℝ) (u : J → ι → ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ (gram c u *ᵥ v) = ((∑ j, c j * Complex.normSq (ip (u j) v) : ℝ) : ℂ) := by
  unfold gram
  rw [Matrix.sum_mulVec, dotProduct_sum]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.smul_mulVec, dotProduct_smul, form_outer, smul_eq_mul]

lemma gram_hermitian (c : J → ℝ) (u : J → ι → ℂ) : (gram c u).IsHermitian := by
  unfold gram Matrix.IsHermitian
  ext i k
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, outer,
    smul_eq_mul, star_sum, star_mul', star_star, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_conj]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  ring

lemma gram_psd (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (u : J → ι → ℂ) : (gram c u).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (gram_hermitian c u) (fun v => ?_)
  rw [gram_form]
  exact_mod_cast Finset.sum_nonneg (fun j _ => mul_nonneg (hc j) (Complex.normSq_nonneg _))

lemma gram_trace (c : J → ℝ) (u : J → ι → ℂ) :
    (gram c u).trace = ((∑ j, c j * ∑ i, Complex.normSq (u j i) : ℝ) : ℂ) := by
  unfold gram
  rw [Matrix.trace_sum]
  push_cast
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.trace_smul, smul_eq_mul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, outer]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self, mul_comm]; rfl

lemma trace_outer_mul (u : ι → ℂ) (M : Matrix ι ι ℂ) :
    (outer u u * M).trace = star u ⬝ᵥ (M *ᵥ u) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, outer, dotProduct, Matrix.mulVec,
    Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma gram_trace_mul_nonneg (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (u : J → ι → ℂ)
    (M : Matrix ι ι ℂ) (hM : M.PosSemidef) : 0 ≤ (gram c u * M).trace.re := by
  unfold gram
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_nonneg (fun j _ => ?_)
  rw [Matrix.smul_mul, Matrix.trace_smul, trace_outer_mul, smul_eq_mul]
  have h := hM.dotProduct_mulVec_nonneg (u j)
  have h2 : 0 ≤ (c j : ℂ) * (star (u j) ⬝ᵥ (M *ᵥ u j)) :=
    mul_nonneg (by exact_mod_cast hc j) h
  exact (Complex.nonneg_iff.mp h2).1

lemma ip_swap (u v : ι → ℂ) : ip v u = star (ip u v) := by
  simp only [ip, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring

lemma trace_outer_mul_outer (u v : ι → ℂ) :
    (outer u u * outer v v).trace = (Complex.normSq (ip u v) : ℂ) := by
  rw [trace_outer_mul, form_outer, ip_swap, Complex.star_def, Complex.normSq_conj]

lemma gram_trace_sq (c : J → ℝ) (hc : ∀ j, 0 ≤ c j) (u : J → ι → ℂ) :
    0 ≤ (gram c u * gram c u).trace.re ∧
      (gram c u * gram c u).trace.re ≤ ((gram c u).trace.re) ^ 2 := by
  have hexp : (gram c u * gram c u).trace.re =
      ∑ j, ∑ l, c j * c l * Complex.normSq (ip (u j) (u l)) := by
    unfold gram
    rw [Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
      trace_outer_mul_outer]
    simp only [smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have htr : (gram c u).trace.re = ∑ j, c j * ∑ i, Complex.normSq (u j i) := by
    rw [gram_trace, Complex.ofReal_re]
  rw [hexp, htr]
  constructor
  · exact Finset.sum_nonneg (fun j _ => Finset.sum_nonneg (fun l _ =>
      mul_nonneg (mul_nonneg (hc j) (hc l)) (Complex.normSq_nonneg _)))
  · rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun l _ => ?_))
    have := normSq_ip_le (u j) (u l)
    have h0 : 0 ≤ c j * c l := mul_nonneg (hc j) (hc l)
    calc c j * c l * Complex.normSq (ip (u j) (u l))
        ≤ c j * c l * ((∑ i, Complex.normSq (u j i)) * ∑ i, Complex.normSq (u l i)) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring

end Gram

/-- For a Hermitian matrix, `card · Re Tr X² ≥ (Re Tr X)²`. -/
lemma card_mul_trace_sq_ge {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ)
    (hX : X.IsHermitian) :
    (X.trace.re) ^ 2 ≤ (Fintype.card ι : ℝ) * (X * X).trace.re := by
  have h1 : (X * X).trace.re = ∑ i, ∑ k, Complex.normSq (X i k) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    have : X k i = star (X i k) := (hX.apply k i).symm
    rw [this, Complex.normSq_apply]
    simp [Complex.mul_re]
  have h2 : ∀ i, (X i i).re ^ 2 ≤ ∑ k, Complex.normSq (X i k) := by
    intro i
    calc (X i i).re ^ 2 ≤ Complex.normSq (X i i) := by
          rw [Complex.normSq_apply]; nlinarith [sq_nonneg (X i i).im]
      _ ≤ _ := Finset.single_le_sum (f := fun k => Complex.normSq (X i k))
          (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
  have h3 : X.trace.re = ∑ i, (X i i).re := by
    simp [Matrix.trace, Complex.re_sum]
  rw [h3, h1]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => (X i i).re)
  simp only [Finset.card_univ] at this
  calc (∑ i, (X i i).re) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (X i i).re ^ 2 := by
        exact_mod_cast this
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ => h2 i))
        positivity

end LindbladTolerant.Testing.M210

namespace LindbladTolerant.Testing.M210
open LindbladTolerant.Testing

section Local
variable {n : ℕ}

lemma pauli_h0 (s : Finset (Fin n)) (p : Pauli n) (hp : support p ⊆ s) (x y : Qubits n)
    (h : ¬ rel s x y) : pauliMatrix p x y = 0 := by
  unfold rel at h
  simp only [not_forall] at h
  obtain ⟨i, hi, hxy⟩ := h
  have hpi : p i = 0 := by
    by_contra hne
    exact hi (hp (by simp [support, hne]))
  unfold pauliMatrix
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [onePauli, hpi, hxy]

lemma pauli_hT (s : Finset (Fin n)) (p : Pauli n) (hp : support p ⊆ s) (t : Qubits n)
    (ht : ∀ i ∈ s, t i = false) (x y : Qubits n) :
    pauliMatrix p (xorQ x t) (xorQ y t) = pauliMatrix p x y := by
  unfold pauliMatrix
  refine Finset.prod_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ s
  · simp [xorQ, ht i hi]
  · have hpi : p i = 0 := by
      by_contra hne
      exact hi (hp (by simp [support, hne]))
    have key : ∀ a b c : Bool, ((a ^^ c) = (b ^^ c)) ↔ (a = b) := by decide
    simp only [xorQ, hpi, onePauli, if_true, key]

lemma local_h0 (s : Finset (Fin n)) (L : Op (Qubits n))
    (hL : ∀ p : Pauli n, ¬ support p ⊆ s → pauliCoefficient L p = 0) :
    ∀ x y, ¬ rel s x y → L x y = 0 := by
  intro x y h
  rw [PL.local_expansion L s hL, Matrix.sum_apply]
  refine Finset.sum_eq_zero (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  rw [Matrix.smul_apply, pauli_h0 s p hp.2 x y h, smul_zero]

lemma local_hT (s : Finset (Fin n)) (L : Op (Qubits n))
    (hL : ∀ p : Pauli n, ¬ support p ⊆ s → pauliCoefficient L p = 0) :
    ∀ t : Qubits n, (∀ i ∈ s, t i = false) → ∀ x y, L (xorQ x t) (xorQ y t) = L x y := by
  intro t ht x y
  rw [PL.local_expansion L s hL, Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  rw [Finset.mem_filter] at hp
  rw [Matrix.smul_apply, Matrix.smul_apply, pauli_hT s p hp.2 t ht x y]

lemma jump_bound (k : ℕ) (L : Op (Qubits n)) (hL : IsLocalJump k L) (v : Qubits n → ℂ) :
    ∑ b, Complex.normSq (ip (fun i => ket L (b, i)) v) ≤
      (2 ^ k / (Fintype.card (Qubits n) : ℝ)) * (∑ z, Complex.normSq (ket L z)) *
        ∑ i, Complex.normSq (v i) := by
  obtain ⟨s, hs, hloc⟩ := hL
  have kb : ∑ x, Complex.normSq (∑ y, L x y * star (v y)) ≤
      (2 ^ s.card / (Fintype.card (Qubits n) : ℝ)) *
        (∑ x, ∑ y, Complex.normSq (L x y)) * ∑ y, Complex.normSq (star (v y)) :=
    key_bound s L (local_h0 s L hloc) (local_hT s L hloc) (fun i => star (v i))
  have hd : (0:ℝ) < Fintype.card (Qubits n) := by exact_mod_cast Fintype.card_pos
  have hnorm : ∀ z : ℂ, Complex.normSq (z / (Real.sqrt (Fintype.card (Qubits n) : ℝ) : ℂ)) =
      Complex.normSq z / (Fintype.card (Qubits n) : ℝ) := by
    intro z
    rw [Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt hd.le]
  have e1 : ∀ b, Complex.normSq (ip (fun i => ket L (b, i)) v) =
      Complex.normSq (∑ i, L b i * star (v i)) / (Fintype.card (Qubits n) : ℝ) := by
    intro b
    have : ip (fun i => ket L (b, i)) v =
        star (∑ i, L b i * star (v i)) / (Real.sqrt (Fintype.card (Qubits n) : ℝ) : ℂ) := by
      simp only [ip, ket, star_sum, star_mul', star_star, Finset.sum_div, star_div₀,
        Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [this, hnorm, Complex.star_def, Complex.normSq_conj]
  have e2 : ∑ z, Complex.normSq (ket L z) =
      (∑ x, ∑ y, Complex.normSq (L x y)) / (Fintype.card (Qubits n) : ℝ) := by
    rw [Fintype.sum_prod_type, Finset.sum_div]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [ket]
    rw [hnorm]
  have e3 : ∑ i, Complex.normSq (star (v i)) = ∑ i, Complex.normSq (v i) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.star_def, Complex.normSq_conj]
  rw [Finset.sum_congr rfl (fun b _ => e1 b), ← Finset.sum_div, e2]
  rw [e3] at kb
  have h2 : (2:ℝ) ^ s.card ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hs
  have hS : 0 ≤ ∑ x, ∑ y, Complex.normSq (L x y) :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => Complex.normSq_nonneg _))
  have hW : 0 ≤ ∑ i, Complex.normSq (v i) :=
    Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg _)
  set S := ∑ x, ∑ y, Complex.normSq (L x y)
  set W := ∑ i, Complex.normSq (v i)
  set d := (Fintype.card (Qubits n) : ℝ)
  rw [show 2 ^ k / d * (S / d) * W = (2 ^ k / d * S * W) / d by ring]
  apply div_le_div_of_nonneg_right _ hd.le
  refine kb.trans ?_
  apply mul_le_mul_of_nonneg_right _ hW
  apply mul_le_mul_of_nonneg_right _ hS
  exact div_le_div_of_nonneg_right h2 hd.le

lemma traceSystem_gram {A B J : Type} [Fintype A] [Fintype B] [Fintype J]
    (c : J → ℝ) (u : J → A × B → ℂ) :
    traceSystem (gram c u) = gram (fun jb : J × A => c jb.1) (fun jb i => u jb.1 (jb.2, i)) := by
  ext i k
  simp only [traceSystem, gram, Matrix.sum_apply, Matrix.smul_apply, outer, smul_eq_mul,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma trace_traceSystem {A B : Type} [Fintype A] [Fintype B] (X : Op (A × B)) :
    (traceSystem X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, traceSystem, Fintype.sum_prod_type]
  rw [Finset.sum_comm]

lemma dot_self {ι : Type} [Fintype ι] (v : ι → ℂ) :
    star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Complex.normSq_eq_conj_mul_self]; rfl

end Local

end LindbladTolerant.Testing.M210

open LindbladTolerant.Testing LindbladTolerant.Testing.M210 in
theorem solution {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (g : Super (Qubits n) (Qubits n)) (hl : LocalGenerator k g) (hp : 0 < rate g) :
    (((2 : ℂ)^k / (2 : ℂ)^n) • (1 : Op (Qubits n)) - traceSystem (jumpState g hp)).PosSemidef ∧
    1 ≤ (2 : ℝ)^n * (traceSystem (jumpState g hp) * traceSystem (jumpState g hp)).trace.re ∧
    (2 : ℝ)^n * (traceSystem (jumpState g hp) * traceSystem (jumpState g hp)).trace.re ≤ (2 : ℝ)^k ∧
    0 ≤ functional (jumpState g hp) ∧ functional (jumpState g hp) ≤ ((2 : ℝ)^k + 1)/2 := by
  obtain ⟨r, hr, hloc⟩ := hl
  obtain ⟨-, hC, -, -, hTr, -⟩ := canonical_jump_block hn r
  rw [hr] at hC hTr
  have hc : ∀ _a : Fin r.count, 0 ≤ (rate (g))⁻¹ := fun _ => inv_nonneg.mpr hp.le
  have hc' : ∀ _ab : Fin r.count × Qubits n, 0 ≤ (rate (g))⁻¹ :=
    fun _ => inv_nonneg.mpr hp.le
  have hrep : representationC r = gram (fun _ => (1:ℝ)) (fun a => ket (r.jump a)) := by
    unfold representationC gram
    simp
  have hσ : jumpState (g) hp =
      gram (fun _ => (rate (g))⁻¹) (fun a => ket (r.jump a)) := by
    unfold jumpState
    rw [← hC]
    unfold representationC gram
    rw [Finset.smul_sum]
    push_cast
    rfl
  have hσR : traceSystem (jumpState (g) hp) =
      gram (fun _ : Fin r.count × Qubits n => (rate (g))⁻¹)
        (fun jb i => ket (r.jump jb.1) (jb.2, i)) := by
    rw [hσ, traceSystem_gram]
  have htr1 : (jumpState (g) hp).trace.re = 1 := by
    unfold jumpState
    rw [Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    exact inv_mul_cancel₀ hp.ne'
  have htrR : (traceSystem (jumpState (g) hp)).trace.re = 1 := by
    rw [trace_traceSystem, htr1]
  have hsumΓ : ∑ a, ∑ z, Complex.normSq (ket (r.jump a) z) = rate (g) := by
    rw [← hTr, hrep, gram_trace, Complex.ofReal_re]
    simp
  set c0 : ℝ := 2 ^ k / 2 ^ n with hc0
  have hc0C : (2 : ℂ) ^ k / (2 : ℂ) ^ n = (c0 : ℂ) := by rw [hc0]; push_cast; rfl
  have hcard : (Fintype.card (Qubits n) : ℝ) = 2 ^ n := PL.card_qubits
  -- PSD part
  have hPSD : ((c0 : ℂ) • (1 : Op (Qubits n)) - (traceSystem (jumpState g hp))).PosSemidef := by
    have hherm : ((c0 : ℂ) • (1 : Op (Qubits n)) - (traceSystem (jumpState g hp))).IsHermitian := by
      unfold Matrix.IsHermitian
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, 
        hσR, (gram_hermitian _ _).eq, Complex.star_def, Complex.conj_ofReal]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm (fun v => ?_)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, dot_self, hσR, gram_form, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg]
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum]
    have hb : ∀ a, ∑ b, Complex.normSq (ip (fun i => ket (r.jump a) (b, i)) v) ≤
        c0 * (∑ z, Complex.normSq (ket (r.jump a) z)) * ∑ i, Complex.normSq (v i) := by
      intro a
      have := jump_bound k (r.jump a) (hloc a) v
      rwa [hcard] at this
    have e : ∑ a, c0 * (∑ z, Complex.normSq (ket (r.jump a) z)) * ∑ i, Complex.normSq (v i) =
        c0 * (∑ i, Complex.normSq (v i)) * ∑ a, ∑ z, Complex.normSq (ket (r.jump a) z) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      ring
    calc (rate g)⁻¹ * ∑ a, ∑ b, Complex.normSq (ip (fun i => ket (r.jump a) (b, i)) v)
        ≤ (rate g)⁻¹ * ∑ a, c0 * (∑ z, Complex.normSq (ket (r.jump a) z)) *
            ∑ i, Complex.normSq (v i) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hb a)) (inv_nonneg.mpr hp.le)
      _ = c0 * ∑ i, Complex.normSq (v i) := by
          rw [e, hsumΓ]
          field_simp
  -- trace-square bounds for (traceSystem (jumpState g hp))
  have hherR : (traceSystem (jumpState g hp)).IsHermitian := by rw [hσR]; exact gram_hermitian _ _
  have hlow : 1 ≤ (2 : ℝ) ^ n * ((traceSystem (jumpState g hp)) * (traceSystem (jumpState g hp))).trace.re := by
    have := card_mul_trace_sq_ge (traceSystem (jumpState g hp)) hherR
    rw [htrR, hcard] at this
    simpa using this
  have hup : (2 : ℝ) ^ n * ((traceSystem (jumpState g hp)) * (traceSystem (jumpState g hp))).trace.re ≤ 2 ^ k := by
    have h0 := gram_trace_mul_nonneg _ hc'
      (fun jb i => ket (r.jump jb.1) (jb.2, i)) _ hPSD
    rw [← hσR] at h0
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, htrR, mul_one, sub_nonneg] at h0
    have h2n : (0:ℝ) < 2 ^ n := by positivity
    calc (2 : ℝ) ^ n * ((traceSystem (jumpState g hp)) * (traceSystem (jumpState g hp))).trace.re ≤ 2 ^ n * c0 := by gcongr
      _ = 2 ^ k := by rw [hc0]; field_simp
  -- trace-square bounds for σ
  have hsq := gram_trace_sq _ hc (fun a => ket (r.jump a))
  rw [← hσ, htr1] at hsq
  refine ⟨by rw [hc0C]; exact hPSD, hlow, hup, ?_, ?_⟩
  · unfold functional
    have := hsq.1
    linarith
  · unfold functional
    have := hsq.2
    nlinarith
