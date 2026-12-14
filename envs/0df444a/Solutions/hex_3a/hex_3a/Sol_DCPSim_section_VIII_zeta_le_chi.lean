-- Prove2me | solution 1 for DCPSim.section_VIII_zeta_le_chi
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:58:53.891251+00:00
-- url     : https://prove2.me/submissions/4ad4ac6c-c408-48cf-8c1b-3ce0e1292c48

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace P2M_3a3a5e97

open DCPSim
open scoped Matrix

variable {n : ℕ}

/-! ### Scalars and generator units -/

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma add_self_bits (a : Bits n) : a + a = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  rcases zmod2_cases (a i) with h | h <;> rw [h] <;> decide

lemma pow_mod_of_pow_eq_one {x : ℂ} {k : ℕ} (hx : x ^ k = 1) (m : ℕ) :
    x ^ (m % k) = x ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m k, pow_add, pow_mul, hx, one_pow, mul_one]

lemma ω8_sq : ω8 ^ 2 = Complex.I := by
  unfold ω8
  rw [← Complex.exp_nat_mul]
  have h : ((2 : ℕ) : ℂ) * (↑Real.pi / 4 * Complex.I) = ↑Real.pi / 2 * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_pi_div_two_mul_I]

lemma ω8_pow_eight : ω8 ^ 8 = 1 := by
  rw [show 8 = 2 * 4 by norm_num, pow_mul, ω8_sq, Complex.I_pow_four]

lemma Sq_pow_four (j : Fin n) : Sq j ^ 4 = 1 := by
  unfold Sq
  rw [Matrix.diagonal_pow, ← Matrix.diagonal_one]
  congr 1
  funext y
  simp only [Pi.pow_apply]
  split_ifs
  · rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; norm_num
  · simp

lemma w_pow_eight : (ω8 • (1 : Mat n)) ^ 8 = 1 := by
  rw [smul_pow, ω8_pow_eight, one_pow, one_smul]

noncomputable def sUnit (j : Fin n) : (Mat n)ˣ :=
  Units.ofPowEqOne (Sq j) 4 (Sq_pow_four j) (by norm_num)

noncomputable def wUnit (n : ℕ) : (Mat n)ˣ :=
  Units.ofPowEqOne (ω8 • (1 : Mat n)) 8 w_pow_eight (by norm_num)

lemma sUnit_mem (j : Fin n) : sUnit j ∈ DCPGroup n := by
  apply Subgroup.subset_closure
  show ((sUnit j : (Mat n)ˣ) : Mat n) ∈ dcpGens n
  simp only [sUnit, Units.val_ofPowEqOne]
  exact Or.inr (Or.inr (Or.inl ⟨j, rfl⟩))

lemma wUnit_mem (n : ℕ) : wUnit n ∈ DCPGroup n := by
  apply Subgroup.subset_closure
  show ((wUnit n : (Mat n)ˣ) : Mat n) ∈ dcpGens n
  simp only [wUnit, Units.val_ofPowEqOne]
  exact Or.inl rfl

lemma Sq_sq (j : Fin n) :
    Sq j ^ 2 = Matrix.diagonal fun y : Bits n => if y j = 1 then (-1 : ℂ) else 1 := by
  unfold Sq
  rw [Matrix.diagonal_pow]
  congr 1
  funext y
  simp only [Pi.pow_apply]
  split_ifs
  · exact Complex.I_sq
  · simp

/-! ### `X` and `Z` strings lie in `D_n` -/

lemma Xs_zero : (Xs (0 : Bits n)) = 1 := by
  ext y x; simp [Xs, Matrix.one_apply]

lemma Xs_mul_Xs (a b : Bits n) : Xs a * Xs b = Xs (a + b) := by
  ext y x
  simp only [Xs, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  rw [add_assoc, add_comm b a]

def XU (a : Bits n) : (Mat n)ˣ where
  val := Xs a
  inv := Xs a
  val_inv := by rw [Xs_mul_Xs, add_self_bits, Xs_zero]
  inv_val := by rw [Xs_mul_Xs, add_self_bits, Xs_zero]

lemma XU_mem (a : Bits n) : XU a ∈ DCPGroup n := by
  refine Pi.single_induction (fun a => XU a ∈ DCPGroup n) a ?_ ?_ ?_
  · have : XU (0 : Bits n) = 1 := Units.ext Xs_zero
    rw [this]; exact one_mem _
  · intro f g hf hg
    have : XU (f + g) = XU f * XU g := Units.ext (Xs_mul_Xs f g).symm
    rw [this]; exact mul_mem hf hg
  · intro i m
    rcases zmod2_cases m with rfl | rfl
    · have : XU (Pi.single i (0 : ZMod 2) : Bits n) = 1 :=
        Units.ext (by simp only [Pi.single_zero]; exact Xs_zero)
      rw [this]; exact one_mem _
    · apply Subgroup.subset_closure
      show Xs (Pi.single i 1) ∈ dcpGens n
      right; left
      exact ⟨i, rfl⟩

lemma dot_add (u u' x : Bits n) : dot (u + u') x = dot u x + dot u' x := by
  unfold dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [add_mul]

lemma dot_single (a : Fin n) (x : Bits n) : dot (Pi.single a 1) x = x a := by
  unfold dot
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma neg_one_pow_val_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;>
    simp [h11, ZMod.val_one]

lemma Zs_zero : Zs (0 : Bits n) = 1 := by
  unfold Zs
  have : ∀ x : Bits n, dot 0 x = 0 := fun x => by simp [dot]
  simp [this]

lemma Zs_mul_Zs (a b : Bits n) : Zs a * Zs b = Zs (a + b) := by
  unfold Zs
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext x
  rw [dot_add, neg_one_pow_val_add]

noncomputable def ZU (a : Bits n) : (Mat n)ˣ where
  val := Zs a
  inv := Zs a
  val_inv := by rw [Zs_mul_Zs, add_self_bits, Zs_zero]
  inv_val := by rw [Zs_mul_Zs, add_self_bits, Zs_zero]

lemma Zs_single (i : Fin n) : Zs (Pi.single i (1 : ZMod 2)) = Sq i ^ 2 := by
  rw [Sq_sq]
  unfold Zs
  congr 1; funext y
  rw [dot_single]
  rcases zmod2_cases (y i) with h | h <;> simp [h, ZMod.val_one]

lemma ZU_mem (a : Bits n) : ZU a ∈ DCPGroup n := by
  refine Pi.single_induction (fun a => ZU a ∈ DCPGroup n) a ?_ ?_ ?_
  · have : ZU (0 : Bits n) = 1 := Units.ext Zs_zero
    rw [this]; exact one_mem _
  · intro f g hf hg
    have : ZU (f + g) = ZU f * ZU g := Units.ext (Zs_mul_Zs f g).symm
    rw [this]; exact mul_mem hf hg
  · intro i m
    rcases zmod2_cases m with rfl | rfl
    · have : ZU (Pi.single i (0 : ZMod 2) : Bits n) = 1 :=
        Units.ext (by simp only [Pi.single_zero]; exact Zs_zero)
      rw [this]; exact one_mem _
    · have : ZU (Pi.single i (1 : ZMod 2) : Bits n) = sUnit i ^ 2 := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, sUnit, Units.val_ofPowEqOne]
        exact Zs_single i
      rw [this]; exact pow_mem (sUnit_mem i) 2

/-- Every Pauli operator `i^c X(a) Z(b)` is an element of `D_n`. -/
lemma pauli_dcp (c : ℕ) (a b : Bits n) :
    ∃ g ∈ DCPGroup n, (g : Mat n) = Complex.I ^ c • (Xs a * Zs b) := by
  refine ⟨wUnit n ^ (2 * c) * XU a * ZU b,
    mul_mem (mul_mem (pow_mem (wUnit_mem n) _) (XU_mem a)) (ZU_mem b), ?_⟩
  rw [Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val, wUnit, Units.val_ofPowEqOne]
  show (ω8 • (1 : Mat n)) ^ (2 * c) * Xs a * Zs b = _
  rw [smul_pow, one_pow, pow_mul, ω8_sq, smul_mul_assoc, one_mul, smul_mul_assoc]

/-! ### Boolean versus `𝔽₂` bit strings -/

def toB (y : Bits n) : Fin n → Bool := fun i => decide (y i = 1)

lemma toZ2_toB (y : Bits n) : toZ2Bits (toB y) = y := by
  funext i
  simp only [toZ2Bits, toB]
  rcases zmod2_cases (y i) with h | h <;> simp [h]

lemma toB_toZ2 (b : Fin n → Bool) : toB (toZ2Bits b) = b := by
  funext i
  simp only [toZ2Bits, toB]
  rcases Bool.eq_false_or_eq_true (b i) with h | h <;> simp [h]

def e2 (n : ℕ) : Bits n ≃ (Fin n → Bool) where
  toFun := toB
  invFun := toZ2Bits
  left_inv := toZ2_toB
  right_inv := toB_toZ2

lemma reindex_mulVec (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (v : Bits n → ℂ) :
    (M.submatrix toB toB) *ᵥ v = (M *ᵥ (fun b => v (toZ2Bits b))) ∘ toB :=
  Matrix.submatrix_mulVec_equiv M v toB (e2 n)

lemma neg_one_pow_card (p : Fin n → Bool) :
    (-1 : ℂ) ^ (Finset.univ.filter (fun i => p i = true)).card =
      ∏ i, (if p i = true then (-1 : ℂ) else 1) := by
  rw [Finset.card_filter, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases p i <;> simp

lemma neg_one_pow_val_sum {ι : Type*} (s : Finset ι) (t : ι → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, t i).val = ∏ i ∈ s, (-1 : ℂ) ^ (t i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, neg_one_pow_val_add, ih]

lemma pauli_reindex (a d : Fin n → Bool) :
    (StabilizerRank.pauliMatrix a d).submatrix toB toB = Xs (toZ2Bits a) * Zs (toZ2Bits d) := by
  ext y x
  rw [Matrix.submatrix_apply, Zs, Matrix.mul_diagonal]
  simp only [StabilizerRank.pauliMatrix, Matrix.of_apply, Xs]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  have hcond : (toB y = fun i => xor (a i) (toB x i)) ↔ y = x + toZ2Bits a := by
    rw [funext_iff, funext_iff]
    apply forall_congr'
    intro i
    simp only [toB, toZ2Bits, Pi.add_apply]
    rcases zmod2_cases (y i) with h1 | h1 <;> rcases zmod2_cases (x i) with h2 | h2 <;>
      cases a i <;> simp [h1, h2, h11]
  have hsign : (-1 : ℂ) ^ (Finset.univ.filter (fun i => (d i && toB x i) = true)).card =
      (-1 : ℂ) ^ (dot (toZ2Bits d) x).val := by
    rw [neg_one_pow_card, dot, neg_one_pow_val_sum]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [toB, toZ2Bits]
    rcases zmod2_cases (x i) with h | h <;> cases d i <;> simp [h, ZMod.val_one]
  by_cases hc : y = x + toZ2Bits a
  · rw [if_pos (hcond.mpr hc), if_pos hc, hsign, one_mul]
  · rw [if_neg (fun h => hc (hcond.mp h)), if_neg hc, zero_mul]

/-! ### Boolean Pauli operators `Z_j` and `X(b)` -/

/-- `Z_j` on Boolean strings. -/
noncomputable def Zb (j : Fin n) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  StabilizerRank.pauliMatrix (fun _ => false) (Pi.single j true)

lemma Zb_eq (j : Fin n) :
    Zb j = Matrix.diagonal (fun x : Fin n → Bool => if x j = true then (-1 : ℂ) else 1) := by
  ext y x
  simp only [Zb, StabilizerRank.pauliMatrix, Matrix.of_apply, Matrix.diagonal_apply,
    Bool.false_xor]
  by_cases h : y = x
  · subst h
    rw [if_pos rfl, if_pos rfl, neg_one_pow_card]
    rw [Finset.prod_eq_single j]
    · cases y j <;> simp
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_univ j) h
  · have h' : ¬ (y = fun i => x i) := h
    rw [if_neg h', if_neg h]

lemma Zb_mem (j : Fin n) : Zb j ∈ StabilizerRank.pauliGroupSet n :=
  ⟨0, fun _ => false, Pi.single j true, by simp [Zb]⟩

lemma Zb_z0 (j : Fin n) : Zb j *ᵥ StabilizerRank.zeroState n = StabilizerRank.zeroState n := by
  rw [Zb_eq]
  funext x
  rw [Matrix.mulVec_diagonal]
  by_cases hx : x = fun _ => false
  · subst hx; simp [StabilizerRank.zeroState]
  · simp [StabilizerRank.zeroState, hx]

def xorB (b x : Fin n → Bool) : Fin n → Bool := fun i => xor (b i) (x i)

lemma xorB_xorB (b x : Fin n → Bool) : xorB b (xorB b x) = x := by
  funext i; simp [xorB]

/-- `X(b)` on Boolean strings. -/
noncomputable def Xb (b : Fin n → Bool) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  StabilizerRank.pauliMatrix b (fun _ => false)

lemma Xb_apply (b y x : Fin n → Bool) : Xb b y x = if y = xorB b x then 1 else 0 := by
  have e : Xb b y x = if y = (fun i => xor (b i) (x i)) then
      (-1 : ℂ) ^ (Finset.univ.filter
        (fun i => ((fun _ => false : Fin n → Bool) i && x i) = true)).card else 0 := rfl
  rw [e]
  have h0 : (Finset.univ.filter
      (fun i => ((fun _ => false : Fin n → Bool) i && x i) = true)).card = 0 := by
    simp
  rw [h0, pow_zero]
  rfl

lemma Xb_mul_apply (b : Fin n → Bool) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y w : Fin n → Bool) : (Xb b * M) y w = M (xorB b y) w := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (xorB b y)]
  · rw [Xb_apply, if_pos (xorB_xorB b y).symm, one_mul]
  · intro x _ hx
    rw [Xb_apply, if_neg, zero_mul]
    intro h; apply hx; rw [h, xorB_xorB]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma mul_starXb_apply (b : Fin n → Bool) (M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (y w : Fin n → Bool) : (M * star (Xb b)) y w = M y (xorB b w) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (xorB b w)]
  · rw [Matrix.star_apply, Xb_apply, if_pos (xorB_xorB b w).symm, star_one, mul_one]
  · intro x _ hx
    rw [Matrix.star_apply, Xb_apply, if_neg, star_zero, mul_zero]
    intro h; apply hx; rw [h, xorB_xorB]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma Xb_unitary (b : Fin n → Bool) : Xb b ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext y w
  rw [mul_starXb_apply, Xb_apply, Matrix.one_apply, xorB_xorB]

lemma bool_cond (p q r s : Bool) : (xor p q = xor r (xor p s)) ↔ (q = xor r s) := by
  revert p q r s; decide

lemma bool_sign (d b w : Bool) :
    (if (d && xor b w) = true then (-1 : ℂ) else 1) =
      (if (d && b) = true then -1 else 1) * (if (d && w) = true then -1 else 1) := by
  cases d <;> cases b <;> cases w <;> simp

lemma Xb_conj (b : Fin n → Bool) (P : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hP : P ∈ StabilizerRank.pauliGroupSet n) :
    Xb b * P * star (Xb b) ∈ StabilizerRank.pauliGroupSet n := by
  obtain ⟨c, a, d, rfl⟩ := hP
  set m := (Finset.univ.filter (fun i => (d i && b i) = true)).card with hm
  refine ⟨⟨(c.val + 2 * m) % 4, Nat.mod_lt _ (by norm_num)⟩, a, d, ?_⟩
  ext y w
  rw [mul_starXb_apply, Xb_mul_apply]
  simp only [Matrix.smul_apply, smul_eq_mul, StabilizerRank.pauliMatrix, Matrix.of_apply]
  have hcond : (xorB b y = fun i => xor (a i) (xorB b w i)) ↔ (y = fun i => xor (a i) (w i)) := by
    simp only [funext_iff, xorB]
    apply forall_congr'; intro i
    exact bool_cond (b i) (y i) (a i) (w i)
  have hsign : (-1 : ℂ) ^ (Finset.univ.filter (fun i => (d i && xorB b w i) = true)).card =
      (-1) ^ m * (-1) ^ (Finset.univ.filter (fun i => (d i && w i) = true)).card := by
    rw [hm, neg_one_pow_card, neg_one_pow_card, neg_one_pow_card, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    simp only [xorB]
    exact bool_sign (d i) (b i) (w i)
  have hI : Complex.I ^ ((c.val + 2 * m) % 4) = Complex.I ^ c.val * (-1) ^ m := by
    rw [pow_mod_of_pow_eq_one Complex.I_pow_four, pow_add, pow_mul, Complex.I_sq]
  show Complex.I ^ (c : ℕ) * (if xorB b y = (fun i => xor (a i) (xorB b w i)) then
      (-1 : ℂ) ^ (Finset.univ.filter (fun i => (d i && xorB b w i) = true)).card else 0) =
    Complex.I ^ ((c.val + 2 * m) % 4) * (if y = (fun i => xor (a i) (w i)) then
      (-1 : ℂ) ^ (Finset.univ.filter (fun i => (d i && w i) = true)).card else 0)
  by_cases h : y = fun i => xor (a i) (w i)
  · rw [if_pos (hcond.mpr h), if_pos h, hsign, hI]
    ring
  · rw [if_neg (fun h' => h (hcond.mp h')), if_neg h, mul_zero, mul_zero]

lemma Xb_clifford (b : Fin n → Bool) : StabilizerRank.IsCliffordUnitary (Xb b) :=
  ⟨Xb_unitary b, fun P hP => Xb_conj b P hP⟩

/-- Computational basis states are stabilizer states. -/
lemma basis_stab (b : Fin n → Bool) :
    StabilizerRank.IsStabilizerState (fun x : Fin n → Bool => if x = b then (1 : ℂ) else 0) := by
  refine ⟨Xb b, Xb_clifford b, ?_⟩
  funext y
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (fun _ => false)]
  · rw [Xb_apply]
    have : xorB b (fun _ => false) = b := by funext i; simp [xorB]
    rw [this]
    simp [StabilizerRank.zeroState]
  · intro x _ hx
    simp [StabilizerRank.zeroState, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Unitaries preserve the norm -/

lemma unitary_norm (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ) (v : (Fin n → Bool) → ℂ) :
    ∑ x, ‖(U *ᵥ v) x‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  have key : ∀ w : (Fin n → Bool) → ℂ, (∑ x, ‖w x‖ ^ 2 : ℝ) = (star w ⬝ᵥ w).re := by
    intro w
    simp only [dotProduct, Pi.star_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  rw [key, key, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have h1 : Uᴴ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [h1, Matrix.vecMul_one]

lemma zeroState_norm : ∑ x, ‖StabilizerRank.zeroState n x‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single (fun _ => false)]
  · simp [StabilizerRank.zeroState]
  · intro b _ hb; simp [StabilizerRank.zeroState, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma fix_Z (t : (Fin n → Bool) → ℂ) (ht : ∀ j, Zb j *ᵥ t = t) :
    t = t (fun _ => false) • StabilizerRank.zeroState n := by
  funext b
  by_cases hb : b = fun _ => false
  · subst hb; simp [StabilizerRank.zeroState]
  · obtain ⟨j, hj⟩ : ∃ j, b j = true := by
      by_contra h
      apply hb
      funext i
      rcases Bool.eq_false_or_eq_true (b i) with hi | hi
      · exact absurd ⟨i, hi⟩ h
      · simpa using hi
    have := congrFun (ht j) b
    rw [Zb_eq, Matrix.mulVec_diagonal, if_pos hj] at this
    have h0 : t b = 0 := by linear_combination (-1 / 2 : ℂ) * this
    simp [StabilizerRank.zeroState, hb, h0]

/-! ### Stabilizer states are DCP states -/

theorem stab_dcp (φ : (Fin n → Bool) → ℂ) (hφ : StabilizerRank.IsStabilizerState φ) :
    IsDCPState (fun y : Bits n => φ (toB y)) := by
  obtain ⟨U, ⟨hUu, hUP⟩, rfl⟩ := hφ
  set z0 := StabilizerRank.zeroState n with hz0
  set ψ : Bits n → ℂ := fun y => (U *ᵥ z0) (toB y) with hψ
  have hUsU : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hUu
  have hUUs : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hUu
  have hunit : IsUnitVec ψ := by
    unfold IsUnitVec vnorm
    rw [Real.sqrt_eq_one]
    have : ∑ x : Bits n, ‖ψ x‖ ^ 2 = ∑ b : Fin n → Bool, ‖(U *ᵥ z0) b‖ ^ 2 :=
      Equiv.sum_comp (e2 n) (fun b => ‖(U *ᵥ z0) b‖ ^ 2)
    rw [this, unitary_norm U hUu, zeroState_norm]
  have hne : ψ ≠ 0 := by
    intro h
    unfold IsUnitVec vnorm at hunit
    rw [h] at hunit
    simp at hunit
  refine ⟨hunit, ?_⟩
  have hψb : (fun b => ψ (toZ2Bits b)) = U *ᵥ z0 := by
    funext b; simp only [hψ, toB_toZ2]
  have hfix : FixG (Dstab ψ) = Submodule.span ℂ {ψ} := by
    apply le_antisymm
    · intro v hv
      set w : (Fin n → Bool) → ℂ := fun b => v (toZ2Bits b) with hw
      have hZ : ∀ j : Fin n, Zb j *ᵥ (star U *ᵥ w) = star U *ᵥ w := by
        intro j
        obtain ⟨c, a, d, hcad⟩ := hUP _ (Zb_mem j)
        have hM : (U * Zb j * star U).submatrix toB toB =
            Complex.I ^ (c : ℕ) • (Xs (toZ2Bits a) * Zs (toZ2Bits d)) := by
          rw [hcad, ← pauli_reindex]
          rfl
        obtain ⟨g, hg, hgM⟩ := pauli_dcp (c : ℕ) (toZ2Bits a) (toZ2Bits d)
        have hgψ : (g : Mat n) *ᵥ ψ = ψ := by
          rw [hgM, ← hM, reindex_mulVec, hψb, Matrix.mulVec_mulVec]
          have : U * Zb j * star U * U = U * Zb j := by
            rw [Matrix.mul_assoc, hUsU, Matrix.mul_one]
          rw [this, ← Matrix.mulVec_mulVec, Zb_z0]
          rfl
        have hg' : g ∈ Dstab ψ := by
          refine Subgroup.mem_inf.mpr ⟨hg, ?_⟩
          intro v' hv'
          rw [Set.mem_singleton_iff] at hv'
          subst hv'
          exact hgψ
        have hgv : (g : Mat n) *ᵥ v = v := hv (g : Mat n) ⟨g, hg', rfl⟩
        rw [hgM, ← hM, reindex_mulVec] at hgv
        have hw' : (U * Zb j * star U) *ᵥ w = w := by
          funext b
          have := congrFun hgv (toZ2Bits b)
          simp only [Function.comp_apply, toB_toZ2] at this
          exact this
        calc Zb j *ᵥ (star U *ᵥ w) = (star U * (U * Zb j * star U)) *ᵥ w := by
              rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUsU, Matrix.one_mul,
                Matrix.mulVec_mulVec]
          _ = star U *ᵥ ((U * Zb j * star U) *ᵥ w) := by rw [Matrix.mulVec_mulVec]
          _ = star U *ᵥ w := by rw [hw']
      have ht := fix_Z (star U *ᵥ w) hZ
      set t0 := (star U *ᵥ w) (fun _ => false)
      have hwU : w = t0 • (U *ᵥ z0) := by
        have h1 : w = U *ᵥ (star U *ᵥ w) := by
          rw [Matrix.mulVec_mulVec, hUUs, Matrix.one_mulVec]
        rw [h1, ht, Matrix.mulVec_smul]
      rw [Submodule.mem_span_singleton]
      refine ⟨t0, ?_⟩
      funext y
      have := congrFun hwU (toB y)
      simp only [hw, toZ2_toB, Pi.smul_apply, smul_eq_mul] at this
      simp only [Pi.smul_apply, smul_eq_mul, hψ]
      exact this.symm
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      intro M hM
      obtain ⟨g, hg, rfl⟩ := hM
      exact (Subgroup.mem_inf.mp hg).2 ψ rfl
  rw [hfix, finrank_span_singleton hne]

theorem main (ψ : Bits n → ℂ) :
    dcpRank ψ ≤ StabilizerRank.stabRank (fun b : Fin n → Bool => ψ (toZ2Bits b)) := by
  set ψ' := (fun b : Fin n → Bool => ψ (toZ2Bits b)) with hψ'
  have hne : {r : ℕ | ∃ (c : Fin r → ℂ) (φ : Fin r → StabilizerRank.QState n),
      (∀ j, StabilizerRank.IsStabilizerState (φ j)) ∧ ∀ x, ψ' x = ∑ j, c j * φ j x}.Nonempty := by
    let e := (Fintype.equivFin (Fin n → Bool)).symm
    refine ⟨Fintype.card (Fin n → Bool), fun j => ψ' (e j),
      fun j => fun x => if x = e j then 1 else 0, fun j => basis_stab (e j), fun x => ?_⟩
    rw [Finset.sum_eq_single (e.symm x)]
    · simp
    · intro j _ hj
      have : x ≠ e j := by intro h; apply hj; rw [h, Equiv.symm_apply_apply]
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  obtain ⟨c, φ, hφ, hsum⟩ := Nat.sInf_mem hne
  apply Nat.sInf_le
  refine ⟨c, fun j y => φ j (toB y), fun j => stab_dcp _ (hφ j), ?_⟩
  funext y
  have := hsum (toB y)
  simp only [hψ', toZ2_toB] at this
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  exact this

end P2M_3a3a5e97

open DCPSim

theorem solution {n : ℕ} (ψ : Bits n → ℂ) :
    dcpRank ψ ≤ StabilizerRank.stabRank (fun b : Fin n → Bool => ψ (toZ2Bits b)) :=
  P2M_3a3a5e97.main ψ
