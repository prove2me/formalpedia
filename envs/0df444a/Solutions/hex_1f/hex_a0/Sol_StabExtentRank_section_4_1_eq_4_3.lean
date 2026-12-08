-- Prove2me | solution 1 for StabExtentRank.section_4_1_eq_4_3
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-08T07:30:13.517898+00:00
-- url     : https://prove2.me/submissions/682e8247-fd44-4d13-a497-6a63eaf0fb23

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms
import Definitions.hex_97.hex_90.Def_StabExtentRank_Choi

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

section Sec4Eq43

/-! ### Bit-splitting and Kronecker product helpers for `Bits (n + n)` -/

private lemma firstHalf_append {n : ℕ} (x y : Bits n) :
    firstHalf (Fin.append x y) = x := by
  ext i; simp only [firstHalf, Fin.append_left]

private lemma secondHalf_append {n : ℕ} (x y : Bits n) :
    secondHalf (Fin.append x y) = y := by
  ext i; simp only [secondHalf, Fin.append_right]

private lemma append_firstHalf_secondHalf {n : ℕ} (w : Bits (n + n)) :
    Fin.append (firstHalf w) (secondHalf w) = w := by
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [firstHalf, Fin.append_left]
  · simp only [secondHalf, Fin.append_right]

private def bitsAddEquiv (n : ℕ) : Bits (n + n) ≃ Bits n × Bits n where
  toFun w := (firstHalf w, secondHalf w)
  invFun p := Fin.append p.1 p.2
  left_inv w := append_firstHalf_secondHalf w
  right_inv p := Prod.ext (firstHalf_append p.1 p.2) (secondHalf_append p.1 p.2)

private lemma sum_bits_add {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Bits (n + n) → α) :
    ∑ w : Bits (n + n), f w = ∑ x : Bits n, ∑ y : Bits n, f (Fin.append x y) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (bitsAddEquiv n) f (fun p => f (Fin.append p.1 p.2))
    (fun w => by simp [bitsAddEquiv, append_firstHalf_secondHalf])

private lemma filter_card_add {n : ℕ} (p : Bits (n + n)) :
    (Finset.univ.filter fun i : Fin (n + n) => p i).card =
      (Finset.univ.filter fun i : Fin n => firstHalf p i).card +
      (Finset.univ.filter fun i : Fin n => secondHalf p i).card := by
  rw [Finset.card_filter, Finset.card_filter, Finset.card_filter]
  simp only [firstHalf, secondHalf]
  exact Fin.sum_univ_add (fun i : Fin (n + n) => if p i then 1 else 0)

private lemma neg_one_pow_filter_card {n : ℕ} (p : Bits n) :
    (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => p i).card =
      ∏ i : Fin n, if p i then (-1 : ℂ) else 1 := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

private lemma sqrt2n_pos (n : ℕ) : 0 < Real.sqrt ((2 : ℝ) ^ n) := by positivity

private lemma sqrt2n_ne_zero (n : ℕ) : (Real.sqrt ((2 : ℝ) ^ n) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (sqrt2n_pos n))

private lemma sqrt2n_sq_complex (n : ℕ) :
    (Real.sqrt ((2 : ℝ) ^ n) : ℂ) * (Real.sqrt ((2 : ℝ) ^ n) : ℂ) = (2 : ℂ) ^ n := by
  norm_cast
  rw [Real.mul_self_sqrt (by positivity)]

private lemma cutMatrix_choi {n : ℕ} (A : Op n) :
    cutMatrix (choi A) = ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) • A := by
  ext x y
  simp [cutMatrix, choi, firstHalf_append, secondHalf_append, div_eq_inv_mul]

private lemma choi_cutMatrix {n : ℕ} (w : QState (n + n)) :
    choi ((Real.sqrt ((2 : ℝ) ^ n) : ℂ) • cutMatrix w) = w := by
  ext z
  have hne := sqrt2n_ne_zero n
  simp [choi, cutMatrix, append_firstHalf_secondHalf, mul_div_cancel_left₀ _ hne]

private lemma choi_injective {n : ℕ} : Function.Injective (choi (n := n)) := by
  intro A B h
  have hc := congrArg cutMatrix h
  rw [cutMatrix_choi, cutMatrix_choi] at hc
  have hne : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (sqrt2n_ne_zero n)
  exact smul_right_injective (Op n) hne hc

private lemma choi_smul {n : ℕ} (c : ℂ) (A : Op n) : choi (c • A) = c • choi A := by
  ext z; simp [choi, mul_div_assoc]

private lemma choi_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Op n) :
    choi (∑ j ∈ s, f j) = ∑ j ∈ s, choi (f j) := by
  ext z
  simp only [choi, Matrix.sum_apply, Finset.sum_apply, Finset.sum_div]

private def kronOp {n : ℕ} (A B : Op n) : Op (n + n) :=
  Matrix.of fun y x => A (firstHalf y) (firstHalf x) * B (secondHalf y) (secondHalf x)

private lemma kronOp_mul {n : ℕ} (A₁ B₁ A₂ B₂ : Op n) :
    kronOp A₁ B₁ * kronOp A₂ B₂ = kronOp (A₁ * A₂) (B₁ * B₂) := by
  ext y x
  simp only [Matrix.mul_apply, kronOp, Matrix.of_apply]
  rw [sum_bits_add]
  simp_rw [firstHalf_append, secondHalf_append]
  trans (∑ u : Bits n, ∑ v : Bits n,
      (A₁ (firstHalf y) u * A₂ u (firstHalf x)) * (B₁ (secondHalf y) v * B₂ v (secondHalf x)))
  · refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  · rw [← Finset.sum_mul_sum]

private lemma kronOp_conjTranspose {n : ℕ} (A B : Op n) :
    (kronOp A B)ᴴ = kronOp Aᴴ Bᴴ := by
  ext y x
  simp [kronOp, Matrix.conjTranspose_apply]

private lemma kronOp_one {n : ℕ} : kronOp (1 : Op n) (1 : Op n) = 1 := by
  ext y x
  simp only [kronOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h]
    have hne : firstHalf y ≠ firstHalf x ∨ secondHalf y ≠ secondHalf x := by
      by_contra hall
      push Not at hall
      apply h
      rw [← append_firstHalf_secondHalf y, ← append_firstHalf_secondHalf x, hall.1, hall.2]
    rcases hne with h1 | h2
    · simp [if_neg h1]
    · simp [if_neg h2]

private lemma kronOp_smul_left {n : ℕ} (c : ℂ) (A B : Op n) :
    kronOp (c • A) B = c • kronOp A B := by
  ext y x; simp [kronOp, mul_assoc]

private lemma kronOp_mulVec_choi {n : ℕ} (A B C : Op n) :
    kronOp A B *ᵥ choi C = choi (A * C * Bᵀ) := by
  ext w
  simp only [Matrix.mulVec, dotProduct, kronOp, Matrix.of_apply, choi]
  rw [sum_bits_add]
  simp_rw [firstHalf_append, secondHalf_append]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => by ring

/-! ### Pauli matrix algebra -/

private lemma pauliMatrix_eq_kron {n : ℕ} (a b : Bits (n + n)) :
    pauliMatrix a b =
      kronOp (pauliMatrix (firstHalf a) (firstHalf b))
        (pauliMatrix (secondHalf a) (secondHalf b)) := by
  ext y x
  simp only [pauliMatrix, kronOp, Matrix.of_apply]
  have hiff :
      (y = fun i => xor (a i) (x i)) ↔
        (firstHalf y = fun i => xor (firstHalf a i) (firstHalf x i)) ∧
        (secondHalf y = fun i => xor (secondHalf a i) (secondHalf x i)) := by
    constructor
    · intro h; subst h; constructor <;> ext i <;> rfl
    · rintro ⟨h1, h2⟩
      rw [← append_firstHalf_secondHalf y]
      ext i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · simpa only [firstHalf, Fin.append_left] using congrFun h1 j
      · simpa only [secondHalf, Fin.append_right] using congrFun h2 j
  by_cases hy : y = fun i => xor (a i) (x i)
  · rcases hiff.mp hy with ⟨h1, h2⟩
    rw [if_pos hy, if_pos h1, if_pos h2]
    have hcard : (Finset.univ.filter fun i : Fin (n + n) => b i && x i).card =
        (Finset.univ.filter fun i : Fin n => firstHalf b i && firstHalf x i).card +
        (Finset.univ.filter fun i : Fin n => secondHalf b i && secondHalf x i).card :=
      filter_card_add (fun i => b i && x i)
    rw [hcard, pow_add]
  · rw [if_neg hy]
    have hnot : ¬ (firstHalf y = fun i => xor (firstHalf a i) (firstHalf x i)) ∨
        ¬ (secondHalf y = fun i => xor (secondHalf a i) (secondHalf x i)) := by
      by_contra hall; push Not at hall; exact hy (hiff.mpr hall)
    rcases hnot with h1 | h2
    · simp [if_neg h1]
    · simp [if_neg h2]

private lemma pauliMatrix_transpose {n : ℕ} (a b : Bits n) :
    (pauliMatrix a b)ᵀ =
      (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && a i).card • pauliMatrix a b := by
  ext y x
  simp only [Matrix.transpose_apply, pauliMatrix, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  have hiff : (x = fun i => xor (a i) (y i)) ↔ (y = fun i => xor (a i) (x i)) := by
    constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
      revert hi <;> cases a i <;> cases x i <;> cases y i <;> decide
  by_cases hy : y = fun i => xor (a i) (x i)
  · rw [if_pos (hiff.mpr hy), if_pos hy]
    rw [neg_one_pow_filter_card, neg_one_pow_filter_card, neg_one_pow_filter_card,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hi := congrFun hy i
    rw [hi]
    cases a i <;> cases b i <;> cases x i <;> norm_num
  · rw [if_neg (mt hiff.mp hy), if_neg hy, mul_zero]

private lemma pauliMatrix_conjTranspose {n : ℕ} (a b : Bits n) :
    (pauliMatrix a b)ᴴ = (pauliMatrix a b)ᵀ := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, pauliMatrix, Matrix.of_apply]
  split_ifs <;> simp

private lemma pauliMatrix_mul_self {n : ℕ} (a b : Bits n) :
    pauliMatrix a b * pauliMatrix a b =
      (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && a i).card • (1 : Op n) := by
  ext y x
  simp only [Matrix.mul_apply, pauliMatrix, Matrix.of_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (fun i => xor (a i) (x i))]
  · simp only [↓reduceIte]
    have hiff : (y = fun i => xor (a i) (xor (a i) (x i))) ↔ y = x := by
      have hxx : (fun i => xor (a i) (xor (a i) (x i))) = x := by
        ext i; cases a i <;> cases x i <;> rfl
      rw [hxx]
    by_cases hyx : y = x
    · rw [if_pos (hiff.mpr hyx), if_pos hyx, mul_one]
      rw [neg_one_pow_filter_card, neg_one_pow_filter_card, neg_one_pow_filter_card,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      cases a i <;> cases b i <;> cases x i <;> norm_num
    · rw [if_neg (mt hiff.mp hyx), if_neg hyx, zero_mul, mul_zero]
  · intro z _ hz; rw [if_neg hz, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliMatrix_transpose_mul_self {n : ℕ} (a b : Bits n) :
    (pauliMatrix a b)ᵀ * pauliMatrix a b = 1 := by
  rw [pauliMatrix_transpose, Matrix.smul_mul, pauliMatrix_mul_self, smul_smul, ← pow_add,
    ← two_mul, pow_mul]
  norm_num

private lemma pauliMatrix_zero_mulVec_zeroState {n : ℕ} (b : Bits n) :
    pauliMatrix (fun _ => false) b *ᵥ zeroState n = zeroState n := by
  ext y
  simp only [Matrix.mulVec, dotProduct, pauliMatrix, Matrix.of_apply, zeroState]
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp
  · intro x _ hx; rw [if_neg hx, mul_zero]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma pauliMatrix_zero_inj {n : ℕ} {b₁ b₂ : Bits n}
    (h : pauliMatrix (fun _ => false) b₁ = pauliMatrix (fun _ => false) b₂) : b₁ = b₂ := by
  ext i
  let x : Bits n := fun j => decide (j = i)
  have hxx := congrFun (congrFun h x) x
  simp only [pauliMatrix, Matrix.of_apply, Bool.false_xor, ↓reduceIte] at hxx
  have hcard : ∀ b : Bits n,
      (Finset.univ.filter fun j : Fin n => b j && x j).card = if b i then 1 else 0 := by
    intro b
    rw [Finset.card_filter, Finset.sum_eq_single i]
    · simp [x]
    · intro j _ hj; simp [x, hj]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [hcard b₁, hcard b₂] at hxx
  cases h1 : b₁ i <;> cases h2 : b₂ i <;> rw [h1, h2] at hxx <;> norm_num at hxx

private lemma I_pow_smul_mem_pauliGroupSet {n : ℕ} (k : ℕ) {P : Op n}
    (hP : P ∈ pauliGroupSet n) : Complex.I ^ k • P ∈ pauliGroupSet n := by
  rcases hP with ⟨c, a, b, rfl⟩
  refine ⟨⟨(k + c.val) % 4, Nat.mod_lt _ (by omega)⟩, a, b, ?_⟩
  rw [smul_smul, ← pow_add]
  congr 1
  have h4 : (Complex.I : ℂ) ^ 4 = 1 := by
    calc (Complex.I : ℂ) ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
      _ = 1 := by norm_num
  have hdiv := Nat.div_add_mod (k + c.val) 4
  conv_lhs => rw [← hdiv, pow_add, pow_mul, h4, one_pow, one_mul]

private lemma neg_one_pow_smul_mem_pauliGroupSet {n : ℕ} (k : ℕ) {P : Op n}
    (hP : P ∈ pauliGroupSet n) : (-1 : ℂ) ^ k • P ∈ pauliGroupSet n := by
  have h : (-1 : ℂ) ^ k = Complex.I ^ (2 * k) := by
    rw [pow_mul, Complex.I_sq]
  rw [h]
  exact I_pow_smul_mem_pauliGroupSet (2 * k) hP

private lemma isCliffordUnitary_mul' {n : ℕ} {U V : Op n}
    (hU : IsCliffordUnitary U) (hV : IsCliffordUnitary V) : IsCliffordUnitary (U * V) := by
  refine ⟨Submonoid.mul_mem _ hU.1 hV.1, fun P hP => ?_⟩
  have h1 := hU.2 (V * P * star V) (hV.2 P hP)
  simpa [star_mul, Matrix.mul_assoc] using h1

/-! ### Explicit Clifford unitaries for the `←` direction -/

private lemma isCliffordUnitary_kron_left {n : ℕ} {C : Op n} (hC : IsCliffordUnitary C) :
    IsCliffordUnitary (kronOp C 1) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, kronOp_conjTranspose, kronOp_mul, Matrix.conjTranspose_one,
      Matrix.mul_one]
    have hCU : C * Cᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC.1
    rw [hCU, kronOp_one]
  · intro P hP
    rcases hP with ⟨c, a, b, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply I_pow_smul_mem_pauliGroupSet c.val
    rw [pauliMatrix_eq_kron, Matrix.star_eq_conjTranspose, kronOp_conjTranspose,
      Matrix.conjTranspose_one, kronOp_mul, kronOp_mul, Matrix.one_mul, Matrix.mul_one]
    have h1 : pauliMatrix (firstHalf a) (firstHalf b) ∈ pauliGroupSet n :=
      ⟨0, firstHalf a, firstHalf b, by simp⟩
    rcases hC.2 _ h1 with ⟨c', a₁', b₁', hc'⟩
    rw [Matrix.star_eq_conjTranspose] at hc'
    rw [hc', kronOp_smul_left]
    refine ⟨c', Fin.append a₁' (secondHalf a), Fin.append b₁' (secondHalf b), ?_⟩
    rw [pauliMatrix_eq_kron, firstHalf_append, firstHalf_append, secondHalf_append, secondHalf_append]

private noncomputable def hadamardAll (n : ℕ) : Op n :=
  Matrix.of fun y x =>
    ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) *
      (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => y i && x i).card

private lemma sum_neg_one_inner {n : ℕ} (z : Bits n) :
    ∑ x : Bits n, (-1 : ℂ) ^ (Finset.univ.filter fun i : Fin n => z i && x i).card =
      if z = (fun _ => false) then (2 : ℂ) ^ n else 0 := by
  simp_rw [neg_one_pow_filter_card]
  rw [← Fintype.prod_sum (fun (i : Fin n) (xi : Bool) => if z i && xi then (-1 : ℂ) else 1)]
  by_cases hz : z = (fun _ => false)
  · rw [if_pos hz, hz]
    simp
  · rw [if_neg hz]
    have hex : ∃ i : Fin n, z i = true := by
      by_contra hall; push Not at hall
      apply hz; ext i; exact Bool.eq_false_iff.mpr (hall i)
    rcases hex with ⟨i₀, hi₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    simp [hi₀]

private lemma hadamardAll_conjTranspose (n : ℕ) : (hadamardAll n)ᴴ = hadamardAll n := by
  ext y x
  simp only [Matrix.conjTranspose_apply, hadamardAll, Matrix.of_apply, star_mul', star_inv₀,
    Complex.star_def, Complex.conj_ofReal, star_pow, star_neg, star_one]
  congr 1
  rw [show (Finset.univ.filter fun i : Fin n => x i && y i) =
      Finset.univ.filter fun i : Fin n => y i && x i from
    Finset.filter_congr fun i _ => by rw [Bool.and_comm]]

private lemma hadamardAll_mul_self (n : ℕ) : hadamardAll n * hadamardAll n = 1 := by
  ext y x
  simp only [Matrix.mul_apply, hadamardAll, Matrix.of_apply, Matrix.one_apply]
  have h1 : ∀ z : Bits n,
      ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ *
        (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && z i).card) *
      ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ *
        (-1 : ℂ) ^ (Finset.univ.filter fun i => z i && x i).card) =
      ((2 : ℂ) ^ n)⁻¹ *
        (-1 : ℂ) ^ (Finset.univ.filter fun i => xor (y i) (x i) && z i).card := by
    intro z
    have hinv : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) =
        ((2 : ℂ) ^ n)⁻¹ := by
      rw [← mul_inv, sqrt2n_sq_complex]
    rw [show ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ * _) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ * _) =
        ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ * (Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) *
        ((-1 : ℂ) ^ (Finset.univ.filter fun i => y i && z i).card *
          (-1 : ℂ) ^ (Finset.univ.filter fun i => z i && x i).card) by ring, hinv]
    congr 1
    rw [neg_one_pow_filter_card, neg_one_pow_filter_card, neg_one_pow_filter_card,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases y i <;> cases x i <;> cases z i <;> norm_num
  simp_rw [h1]
  rw [← Finset.mul_sum, sum_neg_one_inner]
  have hiff : (fun i => xor (y i) (x i)) = (fun _ => false) ↔ y = x := by
    constructor
    · intro h; ext i; have hi := congrFun h i; revert hi; cases y i <;> cases x i <;> decide
    · intro h; subst h; ext i; cases y i <;> rfl
  by_cases hyx : y = x
  · rw [if_pos (hiff.mpr hyx), if_pos hyx]
    exact inv_mul_cancel₀ (pow_ne_zero n (by norm_num))
  · rw [if_neg (mt hiff.mp hyx), if_neg hyx, mul_zero]

private lemma hadamardAll_isClifford (n : ℕ) : IsCliffordUnitary (hadamardAll n) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hadamardAll_conjTranspose,
      hadamardAll_mul_self]
  · intro P hP
    rcases hP with ⟨c, a, b, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply I_pow_smul_mem_pauliGroupSet c.val
    have hconj : hadamardAll n * pauliMatrix a b * star (hadamardAll n) =
        (-1 : ℂ) ^ (Finset.univ.filter fun i => a i && b i).card • pauliMatrix b a := by
      rw [Matrix.star_eq_conjTranspose, hadamardAll_conjTranspose]
      ext y x
      simp only [Matrix.mul_apply, hadamardAll, pauliMatrix, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hinner : ∀ z : Bits n,
          (∑ u : Bits n,
            ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ *
              (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && u i).card) *
            (if u = fun i => xor (a i) (z i) then
              (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && z i).card else 0)) =
          ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && xor (a i) (z i)).card *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && z i).card := by
        intro z
        rw [Finset.sum_eq_single (fun i => xor (a i) (z i))]
        · simp [mul_assoc]
        · intro u _ hu; simp [if_neg hu]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner]
      have hterm : ∀ z : Bits n,
          ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && xor (a i) (z i)).card *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && z i).card) *
          ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => z i && x i).card) =
          ((2 : ℂ) ^ n)⁻¹ *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && a i).card *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => xor (xor (y i) (b i)) (x i) && z i).card := by
        intro z
        have hinv : ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) =
            ((2 : ℂ) ^ n)⁻¹ := by rw [← mul_inv, sqrt2n_sq_complex]
        calc _ = (((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) * ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹)) *
              ((-1 : ℂ) ^ (Finset.univ.filter fun i => y i && xor (a i) (z i)).card *
               (-1 : ℂ) ^ (Finset.univ.filter fun i => b i && z i).card *
               (-1 : ℂ) ^ (Finset.univ.filter fun i => z i && x i).card) := by ring
          _ = ((2 : ℂ) ^ n)⁻¹ *
              ((-1 : ℂ) ^ (Finset.univ.filter fun i => y i && a i).card *
               (-1 : ℂ) ^ (Finset.univ.filter fun i => xor (xor (y i) (b i)) (x i) && z i).card) := by
              rw [hinv]; congr 1
              simp_rw [neg_one_pow_filter_card, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun i _ => ?_
              cases y i <;> cases a i <;> cases b i <;> cases x i <;> cases z i <;> norm_num
          _ = _ := by ring
      simp_rw [hterm]
      rw [← Finset.mul_sum, sum_neg_one_inner]
      have hiff : (fun i => xor (xor (y i) (b i)) (x i)) = (fun _ => false) ↔
          y = fun i => xor (b i) (x i) := by
        constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
          revert hi <;> cases y i <;> cases b i <;> cases x i <;> decide
      by_cases hy : y = fun i => xor (b i) (x i)
      · rw [if_pos (hiff.mpr hy), if_pos hy]
        have hcancel : ((2 : ℂ) ^ n)⁻¹ *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && a i).card * (2 : ℂ) ^ n =
            (-1 : ℂ) ^ (Finset.univ.filter fun i => y i && a i).card := by
          rw [mul_comm (((2 : ℂ) ^ n)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero n (by norm_num)),
            mul_one]
        rw [hcancel]
        simp_rw [neg_one_pow_filter_card, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hi := congrFun hy i; rw [hi]
        cases a i <;> cases b i <;> cases x i <;> norm_num
      · rw [if_neg (mt hiff.mp hy), if_neg hy, mul_zero, mul_zero]
    rw [hconj]
    exact neg_one_pow_smul_mem_pauliGroupSet _ ⟨0, b, a, by simp⟩

private def cnotLRMap {n : ℕ} (x : Bits (n + n)) : Bits (n + n) :=
  Fin.append (firstHalf x) (fun i => xor (firstHalf x i) (secondHalf x i))

private lemma cnotLRMap_invol {n : ℕ} (x : Bits (n + n)) : cnotLRMap (cnotLRMap x) = x := by
  rw [← append_firstHalf_secondHalf x]
  simp only [cnotLRMap, firstHalf_append, secondHalf_append]
  congr 1
  ext i; cases firstHalf x i <;> cases secondHalf x i <;> rfl

private def cnotLR (n : ℕ) : Op (n + n) :=
  Matrix.of fun y x => if y = cnotLRMap x then 1 else 0

private lemma cnotLR_conjTranspose (n : ℕ) : (cnotLR n)ᴴ = cnotLR n := by
  ext y x
  simp only [Matrix.conjTranspose_apply, cnotLR, Matrix.of_apply]
  have hiff : x = cnotLRMap y ↔ y = cnotLRMap x := by
    constructor
    · intro h; subst h; exact (cnotLRMap_invol y).symm
    · intro h; subst h; exact (cnotLRMap_invol x).symm
  by_cases h : y = cnotLRMap x
  · rw [if_pos (hiff.mpr h), if_pos h, star_one]
  · rw [if_neg (mt hiff.mp h), if_neg h, star_zero]

private lemma cnotLR_mul_self (n : ℕ) : cnotLR n * cnotLR n = 1 := by
  ext y x
  simp only [Matrix.mul_apply, cnotLR, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (cnotLRMap x)]
  · simp [cnotLRMap_invol]
  · intro z _ hz; simp [if_neg hz]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma cnotLR_isClifford (n : ℕ) : IsCliffordUnitary (cnotLR n) := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, cnotLR_conjTranspose,
      cnotLR_mul_self]
  · intro P hP
    rcases hP with ⟨c, a, b, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply I_pow_smul_mem_pauliGroupSet c.val
    let a' : Bits (n + n) := cnotLRMap a
    let b' : Bits (n + n) := Fin.append (fun i => xor (firstHalf b i) (secondHalf b i)) (secondHalf b)
    have hconj : cnotLR n * pauliMatrix a b * star (cnotLR n) = pauliMatrix a' b' := by
      rw [Matrix.star_eq_conjTranspose, cnotLR_conjTranspose]
      ext y x
      simp only [Matrix.mul_apply, cnotLR, pauliMatrix, Matrix.of_apply]
      rw [Finset.sum_eq_single (cnotLRMap x)]
      · simp only [↓reduceIte, mul_one]
        rw [Finset.sum_eq_single (cnotLRMap y)]
        · simp only [cnotLRMap_invol, ↓reduceIte, one_mul]
          have hxor : cnotLRMap (fun i => xor (a i) (cnotLRMap x i)) =
              fun i => xor (a' i) (x i) := by
            ext i
            refine Fin.addCases (fun j => ?_) (fun j => ?_) i
            · simp only [cnotLRMap, a', firstHalf, secondHalf, Fin.append_left]
            · simp only [cnotLRMap, a', firstHalf, secondHalf, Fin.append_left, Fin.append_right]
              cases a (Fin.castAdd n j) <;> cases a (Fin.natAdd n j) <;>
                cases x (Fin.castAdd n j) <;> cases x (Fin.natAdd n j) <;> rfl
          have hiff : cnotLRMap y = (fun i => xor (a i) (cnotLRMap x i)) ↔
              y = fun i => xor (a' i) (x i) := by
            constructor
            · intro h
              have := congrArg cnotLRMap h
              rw [cnotLRMap_invol, hxor] at this
              exact this
            · intro h
              rw [h, ← hxor, cnotLRMap_invol]
          by_cases hy : y = fun i => xor (a' i) (x i)
          · rw [if_pos (hiff.mpr hy), if_pos hy]
            have hc1 := filter_card_add (fun i => b i && cnotLRMap x i)
            have hc2 := filter_card_add (fun i => b' i && x i)
            rw [hc1, hc2, pow_add, pow_add]
            simp only [firstHalf, secondHalf, cnotLRMap, b', Fin.append_left, Fin.append_right]
            simp_rw [neg_one_pow_filter_card, ← Finset.prod_mul_distrib]
            refine Finset.prod_congr rfl fun i _ => ?_
            cases b (Fin.castAdd n i) <;> cases b (Fin.natAdd n i) <;>
              cases x (Fin.castAdd n i) <;> cases x (Fin.natAdd n i) <;> norm_num
          · rw [if_neg (mt hiff.mp hy), if_neg hy]
        · intro u _ hu
          have hne : y ≠ cnotLRMap u := by
            intro h; apply hu; rw [h, cnotLRMap_invol]
          simp [if_neg hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro z _ hz
        have hne : z ≠ cnotLRMap x := hz
        simp [if_neg hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hconj]
    exact ⟨0, a', b', by simp⟩

private lemma cnotLR_hadamard_zeroState (n : ℕ) :
    (cnotLR n * kronOp (hadamardAll n) 1) *ᵥ zeroState (n + n) = choi (1 : Op n) := by
  ext w
  rw [← Matrix.mulVec_mulVec]
  simp only [Matrix.mulVec, dotProduct, cnotLR, kronOp, hadamardAll, Matrix.of_apply,
    Matrix.one_apply, zeroState, choi]
  have hHL : ∀ z : Bits (n + n),
      (∑ x : Bits (n + n),
        (((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹ *
            (-1 : ℂ) ^ (Finset.univ.filter fun i => firstHalf z i && firstHalf x i).card) *
          if secondHalf z = secondHalf x then 1 else 0) *
        if x = (fun _ => false) then 1 else 0) =
      if secondHalf z = (fun _ => false) then ((Real.sqrt ((2 : ℝ) ^ n) : ℂ)⁻¹) else 0 := by
    intro z
    rw [Finset.sum_eq_single (fun _ => false)]
    · have hsf : secondHalf (fun _ : Fin (n + n) => false) = (fun _ => false) := rfl
      rw [hsf]
      simp [firstHalf]
    · intro x _ hx; simp [if_neg hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hHL]
  rw [Finset.sum_eq_single (cnotLRMap w)]
  · simp only [cnotLRMap_invol, ↓reduceIte, one_mul]
    have hiff : secondHalf (cnotLRMap w) = (fun _ => false) ↔ firstHalf w = secondHalf w := by
      simp only [cnotLRMap, secondHalf_append]
      constructor
      · intro h; ext i; have hi := congrFun h i; revert hi; cases firstHalf w i <;> cases secondHalf w i <;> decide
      · intro h; ext i; rw [h]; cases secondHalf w i <;> rfl
    by_cases hfs : firstHalf w = secondHalf w
    · rw [if_pos (hiff.mpr hfs), if_pos hfs, one_div]
    · rw [if_neg (mt hiff.mp hfs), if_neg hfs, zero_div]
  · intro z _ hz
    have hne : w ≠ cnotLRMap z := by
      intro h; apply hz; rw [h, cnotLRMap_invol]
    simp [if_neg hne]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma isMaxEntStab_iff_choi_clifford {n : ℕ} (w : QState (n + n)) :
    IsMaxEntStab w ↔ ∃ C : Op n, IsCliffordUnitary C ∧ w = choi C := by
  constructor
  · rintro ⟨⟨U, hU, hwU⟩, hME⟩
    let C : Op n := (Real.sqrt ((2 : ℝ) ^ n) : ℂ) • cutMatrix w
    have hwC : w = choi C := (choi_cutMatrix w).symm
    have hCU_mul : C * Cᴴ = 1 := by
      simp only [C, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [show star (Real.sqrt ((2 : ℝ) ^ n) : ℂ) * (Real.sqrt ((2 : ℝ) ^ n) : ℂ) = (2 : ℂ) ^ n by
        simp [sqrt2n_sq_complex]]
      rw [hME, smul_smul, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]
    have hCU : C ∈ Matrix.unitaryGroup (Bits n) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      exact hCU_mul
    have hUU : U * Uᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU.1
    have hUHU : Uᴴ * U = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU.1
    have hP_mem : ∀ b : Bits (n + n),
        U * pauliMatrix (fun _ => false) b * star U ∈ pauliGroupSet (n + n) :=
      fun b => hU.2 _ ⟨0, fun _ => false, b, by simp⟩
    choose c a d hcad using hP_mem
    have hfix : ∀ b : Bits (n + n),
        (Complex.I ^ (c b : ℕ) •
          (pauliMatrix (firstHalf (a b)) (firstHalf (d b)) * C *
            (pauliMatrix (secondHalf (a b)) (secondHalf (d b)))ᵀ)) = C := by
      intro b
      apply choi_injective
      rw [choi_smul, ← kronOp_mulVec_choi, ← pauliMatrix_eq_kron, ← Matrix.smul_mulVec, ← hcad b,
        ← hwC, hwU, Matrix.star_eq_conjTranspose, Matrix.mulVec_mulVec]
      have hmul : U * pauliMatrix (fun _ => false) b * Uᴴ * U = U * pauliMatrix (fun _ => false) b := by
        calc U * pauliMatrix (fun _ => false) b * Uᴴ * U
            = U * pauliMatrix (fun _ => false) b * (Uᴴ * U) := by simp [Matrix.mul_assoc]
          _ = U * pauliMatrix (fun _ => false) b := by rw [hUHU, Matrix.mul_one]
      rw [hmul, ← Matrix.mulVec_mulVec, pauliMatrix_zero_mulVec_zeroState]
    let φ : Bits (n + n) → Bits n × Bits n := fun b => (secondHalf (a b), secondHalf (d b))
    have hφ_inj : Function.Injective φ := by
      intro b₁ b₂ hφ
      have ha2 : secondHalf (a b₁) = secondHalf (a b₂) := congrArg Prod.fst hφ
      have hd2 : secondHalf (d b₁) = secondHalf (d b₂) := congrArg Prod.snd hφ
      let Q := pauliMatrix (secondHalf (a b₁)) (secondHalf (d b₁))
      let L₁ := Complex.I ^ (c b₁ : ℕ) • pauliMatrix (firstHalf (a b₁)) (firstHalf (d b₁))
      let L₂ := Complex.I ^ (c b₂ : ℕ) • pauliMatrix (firstHalf (a b₂)) (firstHalf (d b₂))
      have h1 : L₁ * C * Qᵀ = C := by
        simpa [L₁, Q, Matrix.smul_mul] using hfix b₁
      have h2 : L₂ * C * Qᵀ = C := by
        simpa [L₂, Q, ha2, hd2, Matrix.smul_mul] using hfix b₂
      have hL : L₁ = L₂ := by
        have h1' : L₁ = C * Q * Cᴴ := by
          calc L₁ = L₁ * (C * Cᴴ) := by rw [hCU_mul, Matrix.mul_one]
            _ = L₁ * C * 1 * Cᴴ := by simp [Matrix.mul_assoc]
            _ = L₁ * C * (Qᵀ * Q) * Cᴴ := by rw [pauliMatrix_transpose_mul_self]
            _ = (L₁ * C * Qᵀ) * Q * Cᴴ := by simp [Matrix.mul_assoc]
            _ = C * Q * Cᴴ := by rw [h1]
        have h2' : L₂ = C * Q * Cᴴ := by
          calc L₂ = L₂ * (C * Cᴴ) := by rw [hCU_mul, Matrix.mul_one]
            _ = L₂ * C * 1 * Cᴴ := by simp [Matrix.mul_assoc]
            _ = L₂ * C * (Qᵀ * Q) * Cᴴ := by rw [pauliMatrix_transpose_mul_self]
            _ = (L₂ * C * Qᵀ) * Q * Cᴴ := by simp [Matrix.mul_assoc]
            _ = C * Q * Cᴴ := by rw [h2]
        rw [h1', h2']
      have hPeq : U * pauliMatrix (fun _ => false) b₁ * star U =
          U * pauliMatrix (fun _ => false) b₂ * star U := by
        rw [hcad b₁, hcad b₂, pauliMatrix_eq_kron, pauliMatrix_eq_kron,
          ← kronOp_smul_left, ← kronOp_smul_left]
        change kronOp L₁ Q = kronOp L₂ (pauliMatrix (secondHalf (a b₂)) (secondHalf (d b₂)))
        rw [hL, show Q = pauliMatrix (secondHalf (a b₂)) (secondHalf (d b₂)) by simp [Q, ha2, hd2]]
      have hZeq : pauliMatrix (fun _ => false) b₁ = pauliMatrix (fun _ => false) b₂ := by
        have := congrArg (fun M => Uᴴ * M * U) hPeq
        simp only [Matrix.star_eq_conjTranspose] at this
        calc pauliMatrix (fun _ => false) b₁
            = 1 * pauliMatrix (fun _ => false) b₁ * 1 := by simp
          _ = (Uᴴ * U) * pauliMatrix (fun _ => false) b₁ * (Uᴴ * U) := by rw [hUHU]
          _ = Uᴴ * (U * pauliMatrix (fun _ => false) b₁ * Uᴴ) * U := by simp [Matrix.mul_assoc]
          _ = Uᴴ * (U * pauliMatrix (fun _ => false) b₂ * Uᴴ) * U := this
          _ = (Uᴴ * U) * pauliMatrix (fun _ => false) b₂ * (Uᴴ * U) := by simp [Matrix.mul_assoc]
          _ = pauliMatrix (fun _ => false) b₂ := by rw [hUHU]; simp
      exact pauliMatrix_zero_inj hZeq
    have hcard : Fintype.card (Bits (n + n)) = Fintype.card (Bits n × Bits n) :=
      Fintype.card_congr (bitsAddEquiv n)
    have hφ_surj : Function.Surjective φ :=
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, hcard⟩).2
    refine ⟨C, ⟨hCU, ?_⟩, hwC⟩
    intro P hP
    rcases hP with ⟨k, a₂, d₂, rfl⟩
    rw [Matrix.mul_smul, Matrix.smul_mul]
    apply I_pow_smul_mem_pauliGroupSet k.val
    rcases hφ_surj (a₂, d₂) with ⟨b, hb⟩
    have ha2 : secondHalf (a b) = a₂ := congrArg Prod.fst hb
    have hd2 : secondHalf (d b) = d₂ := congrArg Prod.snd hb
    let L := Complex.I ^ (c b : ℕ) • pauliMatrix (firstHalf (a b)) (firstHalf (d b))
    have h1 : L * C * (pauliMatrix a₂ d₂)ᵀ = C := by
      simpa [L, ha2, hd2, Matrix.smul_mul] using hfix b
    have hconj : C * pauliMatrix a₂ d₂ * star C = L := by
      rw [Matrix.star_eq_conjTranspose]
      calc C * pauliMatrix a₂ d₂ * Cᴴ
          = (L * C * (pauliMatrix a₂ d₂)ᵀ) * pauliMatrix a₂ d₂ * Cᴴ := by rw [h1]
        _ = L * C * ((pauliMatrix a₂ d₂)ᵀ * pauliMatrix a₂ d₂) * Cᴴ := by simp [Matrix.mul_assoc]
        _ = L * (C * Cᴴ) := by rw [pauliMatrix_transpose_mul_self]; simp [Matrix.mul_assoc]
        _ = L := by rw [hCU_mul, Matrix.mul_one]
    rw [hconj]
    exact ⟨c b, firstHalf (a b), firstHalf (d b), rfl⟩
  · rintro ⟨C, hC, rfl⟩
    refine ⟨?_, ?_⟩
    · refine ⟨kronOp C 1 * (cnotLR n * kronOp (hadamardAll n) 1),
        isCliffordUnitary_mul' (isCliffordUnitary_kron_left hC)
          (isCliffordUnitary_mul' (cnotLR_isClifford n)
            (isCliffordUnitary_kron_left (hadamardAll_isClifford n))), ?_⟩
      rw [← Matrix.mulVec_mulVec, cnotLR_hadamard_zeroState, kronOp_mulVec_choi,
        Matrix.mul_one, Matrix.transpose_one, Matrix.mul_one]
    · simp only [IsMaxEntangled, cutMatrix_choi, Matrix.conjTranspose_smul, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul]
      have hCU : C * Cᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hC.1
      rw [hCU]
      congr 1
      simp only [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, sqrt2n_sq_complex]

/-- Section 4.1, eq. (4.3) (arXiv:2610.06819v1, p. 14). The stabilizer states on `2n` qubits that
are maximally entangled across the first `n` versus the last `n` qubits are exactly the Clifford
Choi states `|C⟩⟩`, `C` a Clifford unitary; and `Λ_M(|A⟩⟩) = Λ_C(A)` for every operator `A`. -/
theorem section_4_1_eq_4_3 (n : ℕ) :
    (∀ w : QState (n + n), IsMaxEntStab w ↔ ∃ C : Op n, IsCliffordUnitary C ∧ w = choi C) ∧
    (∀ A : Op n, lamM (choi A) = lamC A) := by
  refine ⟨fun w => isMaxEntStab_iff_choi_clifford w, fun A => ?_⟩
  simp only [lamM, lamC]
  congr 1
  ext r
  constructor
  · rintro ⟨m, c, s, hs, hsum, hr⟩
    have hC : ∀ j, ∃ C : Op n, IsCliffordUnitary C ∧ s j = choi C :=
      fun j => (isMaxEntStab_iff_choi_clifford (s j)).mp (hs j)
    choose C hCu hCs using hC
    refine ⟨m, c, C, hCu, ?_, hr⟩
    apply choi_injective
    rw [choi_sum]
    simp_rw [choi_smul, ← hCs]
    exact hsum
  · rintro ⟨m, c, C, hCu, hsum, hr⟩
    refine ⟨m, c, fun j => choi (C j),
      fun j => (isMaxEntStab_iff_choi_clifford (choi (C j))).mpr ⟨C j, hCu j, rfl⟩,
      ?_, hr⟩
    rw [hsum, choi_sum]
    simp_rw [choi_smul]

end Sec4Eq43

end StabExtentRank

theorem solution (n : ℕ) :
    (∀ w : StabilizerRank.QState (n + n), StabExtentRank.IsMaxEntStab w ↔
      ∃ C : StabExtentRank.Op n, StabilizerRank.IsCliffordUnitary C ∧ w = StabExtentRank.choi C) ∧
    (∀ A : StabExtentRank.Op n, StabExtentRank.lamM (StabExtentRank.choi A) = StabExtentRank.lamC A) :=
  StabExtentRank.section_4_1_eq_4_3 n
