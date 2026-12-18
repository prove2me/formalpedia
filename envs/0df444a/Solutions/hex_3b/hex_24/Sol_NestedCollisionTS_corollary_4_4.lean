-- Prove2me | solution 1 for NestedCollisionTS.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:22:21.523488+00:00
-- url     : https://prove2.me/submissions/8f069688-63cc-429e-be46-5ef13cf59c01

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed

set_option autoImplicit false

open NestedCollisionTS

namespace N49

open Matrix

section walsh
variable {k : ℕ}

lemma bxor_val (a b : Fin (2 ^ k)) : (bxor a b).val = a.val ^^^ b.val := by
  simp [bxor]

lemma testBit_bxor (a b : Fin (2 ^ k)) (i : ℕ) :
    (bxor a b).val.testBit i = (a.val.testBit i ^^ b.val.testBit i) := by
  rw [bxor_val, Nat.testBit_xor]

/-- The number of common one-bits. -/
def bcount (a z : Fin (2 ^ k)) : ℕ :=
  ∑ i : Fin k, (if (a.val.testBit i.val && z.val.testBit i.val) then 1 else 0)

lemma bdot_eq (a z : Fin (2 ^ k)) : bdot a z = bcount a z % 2 := rfl

lemma bcount_add (u v z : Fin (2 ^ k)) :
    bcount u z + bcount v z = bcount (bxor v u) z +
      2 * ∑ i : Fin k, (if (u.val.testBit i.val && v.val.testBit i.val && z.val.testBit i.val)
        then 1 else 0) := by
  unfold bcount
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [testBit_bxor]
  cases u.val.testBit i.val <;> cases v.val.testBit i.val <;> cases z.val.testBit i.val <;> simp

lemma neg_one_pow_mod2 (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2, pow_add, pow_mul]
  simp

lemma sgn_mul_left (u v z : Fin (2 ^ k)) : sgn u z * sgn v z = sgn (bxor v u) z := by
  unfold sgn
  rw [← pow_add, bdot_eq, bdot_eq, bdot_eq, neg_one_pow_mod2 (bcount u z % 2 + bcount v z % 2)]
  congr 1
  have := bcount_add u v z
  omega

lemma bdot_comm (a b : Fin (2 ^ k)) : bdot a b = bdot b a := by
  unfold bdot
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Bool.and_comm]

lemma sgn_comm (a b : Fin (2 ^ k)) : sgn a b = sgn b a := by
  unfold sgn; rw [bdot_comm]

lemma sgn_mul_right (w z e : Fin (2 ^ k)) : sgn w z * sgn w e = sgn w (bxor z e) := by
  rw [sgn_comm w z, sgn_comm w e, sgn_comm w (bxor z e), mul_comm, sgn_mul_left]

lemma sgn_zero_left (z : Fin (2 ^ k)) : sgn (0 : Fin (2 ^ k)) z = 1 := by
  unfold sgn bdot
  simp

lemma star_sgn (a b : Fin (2 ^ k)) : star (sgn a b) = sgn a b := by
  unfold sgn
  simp

lemma walsh_sum (w : Fin (2 ^ k)) :
    ∑ z : Fin (2 ^ k), sgn w z = if w = 0 then ((2 : ℂ) ^ k) else 0 := by
  by_cases hw : w = 0
  · subst hw
    simp [sgn_zero_left]
  · rw [if_neg hw]
    have hwv : w.val ≠ 0 := by
      intro h; apply hw; exact Fin.ext (by simpa using h)
    obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero hwv
    have hik : i < k := by
      by_contra h
      push_neg at h
      have : w.val < 2 ^ i := lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by norm_num) h)
      rw [Nat.testBit_lt_two_pow this] at hi
      exact absurd hi (by simp)
    let e : Fin (2 ^ k) := ⟨2 ^ i, Nat.pow_lt_pow_right (by norm_num) hik⟩
    have hse : sgn w e = -1 := by
      unfold sgn bdot
      have : ∑ j : Fin k, (if (w.val.testBit j.val && e.val.testBit j.val) then 1 else 0) = 1 := by
        rw [Finset.sum_eq_single ⟨i, hik⟩]
        · simp [e, Nat.testBit_two_pow, hi]
        · intro j _ hj
          have hij : i ≠ j.val := by
            intro h; apply hj; exact Fin.ext h.symm
          simp [e, Nat.testBit_two_pow, hij]
        · simp
      rw [this]; norm_num
    have hinv : Function.Involutive (fun z : Fin (2 ^ k) => bxor z e) := by
      intro z; apply Fin.ext; simp only [bxor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    have key : ∑ z, sgn w z = ∑ z, sgn w (bxor z e) :=
      (Equiv.sum_comp hinv.toPerm (sgn w)).symm
    have key2 : ∑ z, sgn w (bxor z e) = -∑ z, sgn w z := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro z _
      rw [← sgn_mul_right, hse]; ring
    have h3 := key.trans key2
    linear_combination h3 / 2

end walsh

section entry
variable {k : ℕ}

lemma c_sq : invSqrtPow k * invSqrtPow k * (2 : ℂ) ^ k = 1 := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  push_cast
  field_simp

lemma star_c : star (invSqrtPow k) = invSqrtPow k := by
  unfold invSqrtPow; rw [Complex.star_def, Complex.conj_ofReal]

lemma inv_two_pow_eq : (((((2 : ℝ) ^ k)⁻¹ : ℝ)) : ℂ) = invSqrtPow k * invSqrtPow k := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

/-- The isometry `V` on one entry: `|0̂⟩ ↦ |⊥⟩`, `|v̂⟩ ↦ |χ_v⟩` for `v ≠ 0`. -/
noncomputable def colV (v : Fin (2 ^ k)) : Option (Fin (2 ^ k)) → ℂ := fun o =>
  match o with
  | none => if v = 0 then 1 else 0
  | some y => if v = 0 then 0 else sgn v y * invSqrtPow k

/-- `|χ_v⟩ = 2^{-k/2} ∑_y (-1)^{⟨v,y⟩} |y⟩`. -/
noncomputable def chi (v : Fin (2 ^ k)) : Option (Fin (2 ^ k)) → ℂ := fun o =>
  match o with
  | none => 0
  | some y => sgn v y * invSqrtPow k

/-- The phase of `CPhO'` on one entry. -/
noncomputable def phaseV (u : Fin (2 ^ k)) (o : Option (Fin (2 ^ k))) : ℂ :=
  match o with
  | none => 1
  | some v => sgn u v

lemma E1 (v : Fin (2 ^ k)) : sdMat k *ᵥ colV v = chi v := by
  funext o
  simp only [mulVec, dotProduct, Fintype.sum_option]
  rcases o with _ | z
  · simp only [sdMat, Matrix.of_apply, colV, chi, zero_mul, zero_add]
    by_cases hv : v = 0
    · simp [hv]
    · simp only [hv, if_false]
      have : ∑ y : Fin (2 ^ k), invSqrtPow k * (sgn v y * invSqrtPow k) =
          invSqrtPow k * invSqrtPow k * ∑ y, sgn v y := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
      rw [this, walsh_sum, if_neg hv, mul_zero]
  · simp only [sdMat, Matrix.of_apply, colV, chi]
    by_cases hv : v = 0
    · subst hv
      simp [sgn_zero_left]
    · simp only [hv, if_false, mul_zero, zero_add]
      have : ∑ y : Fin (2 ^ k), ((if z = y then (1 : ℂ) else 0) - ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)) *
          (sgn v y * invSqrtPow k) =
          sgn v z * invSqrtPow k - (((2 : ℝ) ^ k)⁻¹ : ℝ) * invSqrtPow k * ∑ y, sgn v y := by
        simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl; intro y _; ring
      rw [this, walsh_sum, if_neg hv, mul_zero, sub_zero]

lemma E2 (u v : Fin (2 ^ k)) : (fun o => phaseV u o * chi v o) = chi (bxor v u) := by
  funext o
  rcases o with _ | z
  · simp [phaseV, chi]
  · simp only [phaseV, chi]
    rw [← mul_assoc, sgn_mul_left]

lemma E3 (w : Fin (2 ^ k)) : sdMat k *ᵥ chi w = colV w := by
  funext o
  simp only [mulVec, dotProduct, Fintype.sum_option]
  have hsum : ∑ y : Fin (2 ^ k), sgn w y = if w = 0 then ((2 : ℂ) ^ k) else 0 := walsh_sum w
  rcases o with _ | z
  · simp only [sdMat, Matrix.of_apply, colV, chi, mul_zero, zero_add]
    have : ∑ y : Fin (2 ^ k), invSqrtPow k * (sgn w y * invSqrtPow k) =
        invSqrtPow k * invSqrtPow k * ∑ y, sgn w y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [this, hsum]
    by_cases hw : w = 0
    · rw [if_pos hw, if_pos hw, c_sq]
    · rw [if_neg hw, if_neg hw, mul_zero]
  · simp only [sdMat, Matrix.of_apply, colV, chi, mul_zero, zero_add]
    have : ∑ y : Fin (2 ^ k), ((if z = y then (1 : ℂ) else 0) - ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ)) *
        (sgn w y * invSqrtPow k) =
        sgn w z * invSqrtPow k - (((2 : ℝ) ^ k)⁻¹ : ℝ) * invSqrtPow k * ∑ y, sgn w y := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl; intro y _; ring
    rw [this, hsum]
    by_cases hw : w = 0
    · subst hw
      rw [if_pos rfl, if_pos rfl, sgn_zero_left, inv_two_pow_eq]
      have := c_sq (k := k)
      linear_combination (-(invSqrtPow k)) * this
    · rw [if_neg hw, if_neg hw, mul_zero, sub_zero]

lemma colV_orth (v v' : Fin (2 ^ k)) :
    ∑ o : Option (Fin (2 ^ k)), star (colV v o) * colV v' o = if v = v' then 1 else 0 := by
  rw [Fintype.sum_option]
  simp only [colV]
  by_cases hv : v = 0 <;> by_cases hv' : v' = 0
  · subst hv; subst hv'; simp
  · subst hv; simp [hv', Ne.symm hv']
  · subst hv'; simp [hv]
  · simp only [hv, hv', if_false, star_zero, zero_mul, zero_add, star_mul', star_sgn, star_c]
    have : ∑ y : Fin (2 ^ k), sgn v y * invSqrtPow k * (sgn v' y * invSqrtPow k) =
        invSqrtPow k * invSqrtPow k * ∑ y, sgn v y * sgn v' y := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro y _; ring
    rw [this]
    simp only [sgn_mul_left]
    rw [walsh_sum]
    by_cases hvv : v = v'
    · have : bxor v' v = 0 := by
        rw [hvv]; apply Fin.ext; simp [bxor_val]
      rw [if_pos this, if_pos hvv, c_sq]
    · have : bxor v' v ≠ 0 := by
        intro h
        apply hvv
        apply Fin.ext
        have h2 : (bxor v' v).val = 0 := by rw [h]; rfl
        rw [bxor_val] at h2
        have h3 : ∀ i, v'.val.testBit i = v.val.testBit i := by
          intro i
          have := congrArg (fun n => Nat.testBit n i) h2
          simp only [Nat.testBit_xor, Nat.zero_testBit] at this
          revert this
          cases v'.val.testBit i <;> cases v.val.testBit i <;> simp
        exact (Nat.eq_of_testBit_eq h3).symm
      rw [if_neg this, if_neg hvv, mul_zero]

end entry

section db
variable {M W R : Type} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W] [Fintype R]
  [DecidableEq R] {k : ℕ}

/-- A product vector `|a⟩ ⊗ ⊗_b f_b` on the algorithm registers and the compressed database. -/
def prodVec (a : AReg M W R k) (f : M → Option (Fin (2 ^ k)) → ℂ) :
    AReg M W R k × CDB M k → ℂ :=
  fun i => if i.1 = a then ∏ b, f b (i.2 b) else 0

lemma sum_agree (x : M) (D : CDB M k) (F : CDB M k → ℂ) :
    ∑ D2 : CDB M k, (if (∀ b, b ≠ x → D b = D2 b) then F D2 else 0) =
      ∑ o : Option (Fin (2 ^ k)), F (Function.update D x o) := by
  rw [← Finset.sum_filter]
  have hli : ∀ D2 ∈ Finset.univ.filter (fun D2 : CDB M k => ∀ b, b ≠ x → D b = D2 b),
      Function.update D x (D2 x) = D2 := by
    intro D2 hD2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hD2
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb]; exact hD2 b hb
  apply Finset.sum_nbij' (fun D2 => D2 x) (fun o => Function.update D x o)
  · intro D2 _; simp
  · intro o _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b hb
    rw [Function.update_of_ne hb]
  · exact hli
  · intro o _; simp
  · intro D2 hD2
    rw [hli D2 hD2]

lemma prod_update_eval (f : M → Option (Fin (2 ^ k)) → ℂ) (D : CDB M k) (x : M)
    (o : Option (Fin (2 ^ k))) :
    ∏ b, f b (Function.update D x o b) = f x o * ∏ b ∈ Finset.univ.erase x, f b (D b) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma prod_update_fun (f : M → Option (Fin (2 ^ k)) → ℂ) (D : CDB M k) (x : M)
    (g : Option (Fin (2 ^ k)) → ℂ) :
    ∏ b, (Function.update f x g) b (D b) = g (D x) * ∏ b ∈ Finset.univ.erase x, f b (D b) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro b hb
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hb)]

lemma SD (a : AReg M W R k) (f : M → Option (Fin (2 ^ k)) → ℂ) :
    stdDecomp (X := M) (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ prodVec a f =
      prodVec a (Function.update f a.1 (sdMat k *ᵥ f a.1)) := by
  funext i
  obtain ⟨a1, D⟩ := i
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  simp only [stdDecomp, prodVec, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · by_cases ha : a1 = a
    · subst ha
      simp only [if_true]
      have h1 : ∀ D2 : CDB M k, (if (∀ b, b ≠ a1.1 → D b = D2 b) then sdMat k (D a1.1) (D2 a1.1)
          else 0) * ∏ b, f b (D2 b) = if (∀ b, b ≠ a1.1 → D b = D2 b) then
            sdMat k (D a1.1) (D2 a1.1) * ∏ b, f b (D2 b) else 0 := by
        intro D2; split_ifs <;> simp
      simp only [h1]
      rw [sum_agree a1.1 D (fun D2 => sdMat k (D a1.1) (D2 a1.1) * ∏ b, f b (D2 b)),
        prod_update_fun]
      simp only [Function.update_self, prod_update_eval, mulVec, dotProduct, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      ring
    · simp [ha]
  · intro a2 _ ha2
    simp [ha2]
  · simp

lemma CP (a : AReg M W R k) (f : M → Option (Fin (2 ^ k)) → ℂ) :
    cphoPrime (X := M) (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ prodVec a f =
      prodVec a (Function.update f a.1 (fun o => phaseV a.2.1 o * f a.1 o)) := by
  funext i
  obtain ⟨a1, D⟩ := i
  rw [cphoPrime, Matrix.mulVec_diagonal]
  unfold prodVec
  dsimp only
  by_cases ha : a1 = a
  · subst ha
    rw [if_pos rfl, if_pos rfl, prod_update_fun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a1.1)]
    rcases hD : D a1.1 with _ | v
    · simp only [phaseV]; ring
    · simp only [phaseV]; ring
  · rw [if_neg ha, if_neg ha, mul_zero]

lemma liftA_apply {Dr : Type} [Fintype Dr] [DecidableEq Dr]
    (U : Matrix (AReg M W R k) (AReg M W R k) ℂ) (φ : AReg M W R k × Dr → ℂ)
    (a : AReg M W R k) (d : Dr) :
    (liftA (Dr := Dr) U *ᵥ φ) (a, d) = ∑ a1, U a a1 * φ (a1, d) := by
  simp only [mulVec, dotProduct, liftA, Matrix.of_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a1 _
  rw [Finset.sum_eq_single d]
  · simp
  · intro d1 _ hd1; simp [Ne.symm hd1]
  · simp

/-- The isometry `I ⊗ (⊗_b col)` for a family of entry columns `col`. -/
noncomputable def Vgen (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ) :
    Matrix (AReg M W R k × CDB M k) (AReg M W R k × SDB M k) ℂ :=
  Matrix.of fun i j => prodVec j.1 (fun b => col (j.2 b)) i

lemma Vgen_apply (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ)
    (φ : AReg M W R k × SDB M k → ℂ) (a : AReg M W R k) (Dc : CDB M k) :
    (Vgen (W := W) (R := R) col *ᵥ φ) (a, Dc) =
      ∑ Dh : SDB M k, (∏ b, col (Dh b) (Dc b)) * φ (a, Dh) := by
  simp only [mulVec, dotProduct, Vgen, prodVec, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a]
  · simp
  · intro a1 _ ha1; simp [Ne.symm ha1]
  · simp

lemma liftA_Vgen (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ)
    (U : Matrix (AReg M W R k) (AReg M W R k) ℂ) (ψ : AReg M W R k × SDB M k → ℂ) :
    liftA (Dr := CDB M k) U *ᵥ (Vgen col *ᵥ ψ) = Vgen col *ᵥ (liftA (Dr := SDB M k) U *ᵥ ψ) := by
  funext i
  obtain ⟨a, Dc⟩ := i
  rw [liftA_apply, Vgen_apply]
  simp only [Vgen_apply, liftA_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro Dh _
  apply Finset.sum_congr rfl; intro a1 _
  ring

lemma liftA_mul {Dr : Type} [Fintype Dr] [DecidableEq Dr]
    (U V : Matrix (AReg M W R k) (AReg M W R k) ℂ) (ψ : AReg M W R k × Dr → ℂ) :
    liftA (Dr := Dr) U *ᵥ (liftA (Dr := Dr) V *ᵥ ψ) = liftA (Dr := Dr) (U * V) *ᵥ ψ := by
  funext i
  obtain ⟨a, d⟩ := i
  simp only [liftA_apply, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro a1 _
  ring

lemma liftA_one {Dr : Type} [Fintype Dr] [DecidableEq Dr] (ψ : AReg M W R k × Dr → ℂ) :
    liftA (Dr := Dr) (1 : Matrix (AReg M W R k) (AReg M W R k) ℂ) *ᵥ ψ = ψ := by
  funext i
  obtain ⟨a, d⟩ := i
  rw [liftA_apply]
  simp [Matrix.one_apply]

lemma Wgen_orth (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ)
    (horth : ∀ v v', ∑ o, star (col v o) * col v' o = if v = v' then 1 else 0)
    (Dh Dh' : SDB M k) :
    ∑ Dc : CDB M k, star (∏ b, col (Dh b) (Dc b)) * ∏ b, col (Dh' b) (Dc b) =
      if Dh = Dh' then 1 else 0 := by
  have h1 : ∀ Dc : CDB M k, star (∏ b, col (Dh b) (Dc b)) * ∏ b, col (Dh' b) (Dc b) =
      ∏ b, (star (col (Dh b) (Dc b)) * col (Dh' b) (Dc b)) := by
    intro Dc
    rw [star_prod, ← Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun b (o : Option (Fin (2 ^ k))) => star (col (Dh b) o) * col (Dh' b) o)]
  simp only [horth]
  rw [Finset.prod_boole]
  by_cases h : Dh = Dh'
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro hall
    apply h
    funext b
    exact hall b (Finset.mem_univ b)

lemma Wgen_iso (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ)
    (horth : ∀ v v', ∑ o, star (col v o) * col v' o = if v = v' then 1 else 0)
    (g : SDB M k → ℂ) :
    ∑ Dc : CDB M k, Complex.normSq (∑ Dh : SDB M k, (∏ b, col (Dh b) (Dc b)) * g Dh) =
      ∑ Dh : SDB M k, Complex.normSq (g Dh) := by
  apply Complex.ofReal_injective
  push_cast
  have hn : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := by
    intro z; rw [Complex.normSq_eq_conj_mul_self]; rfl
  simp only [hn, star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ Dh : SDB M k, ∑ Dc : CDB M k, ∑ Dh' : SDB M k,
      star (∏ b, col (Dh b) (Dc b)) * star (g Dh) * ((∏ b, col (Dh' b) (Dc b)) * g Dh') =
      star (g Dh) * g Dh := by
    intro Dh
    rw [Finset.sum_comm]
    have h3 : ∀ Dh' : SDB M k, ∑ Dc : CDB M k,
        star (∏ b, col (Dh b) (Dc b)) * star (g Dh) * ((∏ b, col (Dh' b) (Dc b)) * g Dh') =
        (star (g Dh) * g Dh') * ∑ Dc : CDB M k,
          star (∏ b, col (Dh b) (Dc b)) * ∏ b, col (Dh' b) (Dc b) := by
      intro Dh'
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro Dc _; ring
    simp only [h3, Wgen_orth col horth, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  exact Finset.sum_congr rfl (fun Dh _ => h2 Dh)

lemma outProb_split {Dr : Type} [Fintype Dr] (ψ : AReg M W R k × Dr → ℂ) (r : R) :
    outProb ψ r = ∑ a : AReg M W R k,
      (if a.2.2.2 = r then ∑ d : Dr, Complex.normSq (ψ (a, d)) else 0) := by
  unfold outProb
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : a.2.2.2 = r
  · simp [h]
  · simp [h]

lemma outProb_Vgen (col : Fin (2 ^ k) → Option (Fin (2 ^ k)) → ℂ)
    (horth : ∀ v v', ∑ o, star (col v o) * col v' o = if v = v' then 1 else 0)
    (ψ : AReg M W R k × SDB M k → ℂ) (r : R) :
    outProb (Vgen col *ᵥ ψ) r = outProb ψ r := by
  rw [outProb_split, outProb_split]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · simp only [Vgen_apply]
    exact Wgen_iso col horth (fun Dh => ψ (a, Dh))
  · rfl

lemma run_zero_eq {T : ℕ} {Dr : Type} [Fintype Dr] [DecidableEq Dr] (A : UAlg M W R k T)
    (O : Matrix (AReg M W R k × Dr) (AReg M W R k × Dr) ℂ) (d0 : Dr) (h : 0 < T + 1) :
    A.run O d0 ⟨0, h⟩ = liftA (A.U 0) *ᵥ (fun z => A.φ0 z.1 * ket d0 z.2) := rfl

lemma run_succ_eq {T : ℕ} {Dr : Type} [Fintype Dr] [DecidableEq Dr] (A : UAlg M W R k T)
    (O : Matrix (AReg M W R k × Dr) (AReg M W R k × Dr) ℂ) (d0 : Dr) (m : ℕ) (h : m + 1 < T + 1) :
    A.run O d0 ⟨m + 1, h⟩ =
      liftA (A.U ⟨min (m + 1) T, by omega⟩) *ᵥ (O *ᵥ A.run O d0 ⟨m, by omega⟩) := rfl

end db

section sd
variable {k : ℕ}

lemma sdMat_symm (o o' : Option (Fin (2 ^ k))) : sdMat k o o' = sdMat k o' o := by
  rcases o with _ | z <;> rcases o' with _ | w <;> simp [sdMat, eq_comm]

lemma sdMat_star (o o' : Option (Fin (2 ^ k))) : star (sdMat k o o') = sdMat k o o' := by
  rcases o with _ | z <;> rcases o' with _ | w <;>
    simp [sdMat, star_c, Complex.star_def, Complex.conj_ofReal, apply_ite]

lemma sdMat_sq (o o' : Option (Fin (2 ^ k))) :
    ∑ o1, sdMat k o o1 * sdMat k o1 o' = if o = o' then 1 else 0 := by
  have hc := c_sq (k := k)
  have h2 := inv_two_pow_eq (k := k)
  rw [Fintype.sum_option]
  rcases o with _ | z <;> rcases o' with _ | w
  · simp only [sdMat, Matrix.of_apply, mul_zero, zero_add, if_true]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linear_combination hc
  · simp only [sdMat, Matrix.of_apply, zero_mul, zero_add, reduceCtorEq, if_false]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, h2]
    push_cast
    linear_combination (-(invSqrtPow k)) * hc
  · simp only [sdMat, Matrix.of_apply, mul_zero, zero_add, reduceCtorEq, if_false]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, h2]
    push_cast
    linear_combination (-(invSqrtPow k)) * hc
  · simp only [sdMat, Matrix.of_apply, Option.some.injEq]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2]
    by_cases hzw : z = w
    · subst hzw; simp only [if_true]; push_cast; linear_combination (invSqrtPow k * invSqrtPow k) * hc
    · simp only [hzw, if_false]; push_cast; linear_combination (invSqrtPow k * invSqrtPow k) * hc

/-- The column `S|y⟩` of `StdDecomp` on one entry. -/
noncomputable def colJ (y : Fin (2 ^ k)) : Option (Fin (2 ^ k)) → ℂ := fun o => sdMat k o (some y)

lemma colJ_orth (y y' : Fin (2 ^ k)) :
    ∑ o, star (colJ y o) * colJ y' o = if y = y' then 1 else 0 := by
  simp only [colJ, sdMat_star]
  have : ∀ o, sdMat k o (some y) * sdMat k o (some y') = sdMat k (some y) o * sdMat k o (some y') := by
    intro o; rw [sdMat_symm o (some y)]
  simp only [this, sdMat_sq, Option.some.injEq]

lemma S_colJ (y : Fin (2 ^ k)) : sdMat k *ᵥ colJ y = ket (some y) := by
  funext o
  simp only [mulVec, dotProduct, colJ, sdMat_sq, ket]

lemma S_ket (y : Fin (2 ^ k)) : sdMat k *ᵥ ket (some y) = colJ y := by
  funext o
  simp only [mulVec, dotProduct, ket, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, colJ]

lemma phase_ket (u y : Fin (2 ^ k)) :
    (fun o => phaseV u o * ket (some y) o) = sgn u y • ket (some y) := by
  funext o
  rcases o with _ | z
  · simp [phaseV, ket]
  · by_cases h : z = y
    · subst h; simp [phaseV, ket]
    · simp [phaseV, ket, h]

lemma S_smul_ket (s : ℂ) (y : Fin (2 ^ k)) : sdMat k *ᵥ (s • ket (some y)) = s • colJ y := by
  rw [Matrix.mulVec_smul, S_ket]

end sd

section db2
variable {M W R : Type} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W] [Fintype R]
  [DecidableEq R] {k : ℕ}

lemma prodVec_update_smul (a : AReg M W R k) (F : M → Option (Fin (2 ^ k)) → ℂ) (x : M) (s : ℂ) :
    prodVec a (Function.update F x (s • F x)) = s • prodVec a F := by
  funext i
  obtain ⟨a1, D⟩ := i
  simp only [prodVec, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [prod_update_fun, ← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  · simp

lemma col_cPhO_J (j : AReg M W R k × SDB M k) :
    cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ prodVec j.1 (fun b => colJ (j.2 b)) =
      sgn j.1.2.1 (j.2 j.1.1) • prodVec j.1 (fun b => colJ (j.2 b)) := by
  rw [cPhO, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, SD, CP, SD]
  rw [← prodVec_update_smul j.1 (fun b => colJ (j.2 b)) j.1.1 (sgn j.1.2.1 (j.2 j.1.1))]
  congr 1
  funext b
  by_cases hb : b = j.1.1
  · subst hb
    simp only [Function.update_self]
    rw [S_colJ, phase_ket, S_smul_ket]
  · simp only [Function.update_of_ne hb]

/-- The phase oracle on standard databases, as a diagonal matrix. -/
noncomputable def phOdiag : Matrix (AReg M W R k × SDB M k) (AReg M W R k × SDB M k) ℂ :=
  Matrix.diagonal fun z => sgn z.1.2.1 (z.2 z.1.1)

lemma cPhO_J (v : AReg M W R k × SDB M k → ℂ) :
    cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ (Vgen colJ *ᵥ v) =
      Vgen colJ *ᵥ (phOdiag *ᵥ v) := by
  funext i
  have lhs : (cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ (Vgen colJ *ᵥ v)) i =
      ∑ j, v j * (cPhO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ
        prodVec j.1 (fun b => colJ (j.2 b))) i := by
    simp only [mulVec, dotProduct, Vgen, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro l _
    ring
  rw [lhs]
  simp only [col_cPhO_J, Pi.smul_apply, smul_eq_mul]
  simp only [mulVec, dotProduct, Vgen, phOdiag, Matrix.diagonal_apply, Matrix.of_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma hadU_sum (g : AReg M W R k → ℂ) (a : AReg M W R k) :
    ∑ a1, hadU (X := M) (W := W) (R := R) (k := k) a a1 * g a1 =
      ∑ u : Fin (2 ^ k), hadMat k a.2.1 u * g (a.1, u, a.2.2) := by
  simp only [hadU, Matrix.of_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  apply Finset.sum_nbij' (fun a1 => a1.2.1) (fun u => (a.1, u, a.2.2))
  · intro a1 _; simp
  · intro u _; simp
  · intro a1 ha1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1
    obtain ⟨h1, h2⟩ := ha1
    rw [h1, h2]
  · intro u _; rfl
  · intro a1 ha1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1
    obtain ⟨h1, h2⟩ := ha1
    rw [h1, h2]

lemma hadMat_sq (u u' : Fin (2 ^ k)) :
    ∑ v, hadMat k u v * hadMat k v u' = if u = u' then 1 else 0 := by
  simp only [hadMat, Matrix.of_apply]
  have : ∀ v, sgn u v * invSqrtPow k * (sgn v u' * invSqrtPow k) =
      invSqrtPow k * invSqrtPow k * sgn (bxor u' u) v := by
    intro v
    rw [sgn_comm v u', ← sgn_mul_left]; ring
  simp only [this, ← Finset.mul_sum, walsh_sum]
  by_cases hu : u = u'
  · have : bxor u' u = 0 := by rw [hu]; apply Fin.ext; simp [bxor_val]
    rw [if_pos this, if_pos hu, c_sq]
  · have : bxor u' u ≠ 0 := by
      intro h
      apply hu
      apply Fin.ext
      have h2 : (bxor u' u).val = 0 := by rw [h]; rfl
      rw [bxor_val] at h2
      have h3 : ∀ i, u'.val.testBit i = u.val.testBit i := by
        intro i
        have := congrArg (fun n => Nat.testBit n i) h2
        simp only [Nat.testBit_xor, Nat.zero_testBit] at this
        revert this
        cases u'.val.testBit i <;> cases u.val.testBit i <;> simp
      exact (Nat.eq_of_testBit_eq h3).symm
    rw [if_neg this, if_neg hu, mul_zero]

lemma hadU_mul_self :
    hadU (X := M) (W := W) (R := R) (k := k) * hadU (X := M) (W := W) (R := R) (k := k) = 1 := by
  ext a a'
  rw [Matrix.mul_apply, hadU_sum (fun a1 => hadU (X := M) (W := W) (R := R) (k := k) a1 a') a]
  simp only [hadU, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a.1 = a'.1 ∧ a.2.2 = a'.2.2
  · simp only [h, and_self, if_true, hadMat_sq]
    by_cases h2 : a.2.1 = a'.2.1
    · rw [if_pos h2, if_pos]
      exact Prod.ext h.1 (Prod.ext h2 h.2)
    · rw [if_neg h2, if_neg]
      intro h3; apply h2; rw [h3]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
    rw [if_neg]
    intro h3; apply h; rw [h3]; exact ⟨rfl, rfl⟩

lemma bxor_bxor_cancel (u h : Fin (2 ^ k)) : bxor (bxor u h) h = u := by
  apply Fin.ext; simp only [bxor_val, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

lemma stepE (v : AReg M W R k × SDB M k → ℂ) :
    phOdiag *ᵥ (liftA (Dr := SDB M k) (hadU (X := M) (W := W) (R := R) (k := k)) *ᵥ v) =
      liftA (Dr := SDB M k) (hadU (X := M) (W := W) (R := R) (k := k)) *ᵥ
        (stO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ v) := by
  funext z
  obtain ⟨a, H⟩ := z
  rw [phOdiag, Matrix.mulVec_diagonal, liftA_apply, liftA_apply, hadU_sum, hadU_sum]
  have hst : ∀ u : Fin (2 ^ k),
      (stO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ v) ((a.1, u, a.2.2), H) =
        v ((a.1, bxor u (H a.1), a.2.2), H) := by
    intro u
    simp only [mulVec, dotProduct, stO, permMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hσ : (stoEquiv (W := W) (R := R) (k := k) (some : M → Option M))
        ((a.1, bxor u (H a.1), a.2.2), H) = ((a.1, u, a.2.2), H) := by
      show ((a.1, bxor (bxor u (H a.1)) (H a.1), a.2.2), H) = ((a.1, u, a.2.2), H)
      rw [bxor_bxor_cancel]
    rw [Finset.sum_eq_single ((a.1, bxor u (H a.1), a.2.2), H)]
    · rw [if_pos hσ.symm]
    · intro j _ hj
      rw [if_neg]
      intro h
      apply hj
      have h2 : j = (stoEquiv (W := W) (R := R) (k := k) (some : M → Option M)).symm
          ((a.1, u, a.2.2), H) := by
        rw [h, Equiv.symm_apply_apply]
      rw [h2]
      rfl
    · simp
  simp only [hst]
  have hinv : Function.Involutive (fun u : Fin (2 ^ k) => bxor u (H a.1)) := by
    intro u; exact bxor_bxor_cancel u (H a.1)
  rw [← Equiv.sum_comp hinv.toPerm (fun u => hadMat k a.2.1 u * v ((a.1, bxor u (H a.1), a.2.2), H))]
  simp only [Function.Involutive.coe_toPerm, bxor_bxor_cancel]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [hadMat, Matrix.of_apply]
  rw [← sgn_mul_right]
  ring

lemma stO_fixed_rel (c : ℂ) (ψ : SDB M k → (AReg M W R k × Unit → ℂ)) (a1 : AReg M W R k)
    (H : SDB M k) :
    (stO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ (fun z => c * ψ z.2 (z.1, ())))
        (a1, H) =
      c * (stOFixed (W := W) (R := R) (k := k) (some : M → Option M) H *ᵥ ψ H) (a1, ()) := by
  have hL : (stO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ
      (fun z => c * ψ z.2 (z.1, ()))) (a1, H) =
      ∑ a2 : AReg M W R k, stO (W := W) (R := R) (k := k) (some : M → Option M) (a1, H) (a2, H) *
        (c * ψ H (a2, ())) := by
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a2 _
    rw [Finset.sum_eq_single H]
    · intro H2 _ hH2
      have : stO (W := W) (R := R) (k := k) (some : M → Option M) (a1, H) (a2, H2) = 0 := by
        simp only [stO, permMat, Matrix.of_apply]
        rw [if_neg]
        intro h
        apply hH2
        have := congrArg Prod.snd h
        exact this.symm
      rw [this, zero_mul]
    · simp
  have hR : (stOFixed (W := W) (R := R) (k := k) (some : M → Option M) H *ᵥ ψ H) (a1, ()) =
      ∑ a2 : AReg M W R k, stO (W := W) (R := R) (k := k) (some : M → Option M) (a1, H) (a2, H) *
        ψ H (a2, ()) := by
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a2 _
    simp [stOFixed]
  rw [hL, hR, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a2 _
  ring

/-- The normalization `N^{-M/2}` of the uniform superposition of oracles. -/
noncomputable def cN : ℂ := (((Real.sqrt (Fintype.card (SDB M k) : ℝ))⁻¹ : ℝ) : ℂ)

/-- The purified run of `A` with the oracle register in uniform superposition. -/
noncomputable def Psi {T : ℕ} (A : UAlg M W R k T) (j : Fin (T + 1)) :
    AReg M W R k × SDB M k → ℂ :=
  fun z => cN (M := M) (k := k) *
    A.run (stOFixed (W := W) (R := R) (k := k) (some : M → Option M) z.2) () j (z.1, ())

lemma Psi_zero {T : ℕ} (A : UAlg M W R k T) (h : 0 < T + 1) :
    Psi A ⟨0, h⟩ = liftA (A.U 0) *ᵥ (fun z => A.φ0 z.1 * cN (M := M) (k := k)) := by
  funext z
  obtain ⟨a, H⟩ := z
  simp only [Psi]
  rw [run_zero_eq, liftA_apply, liftA_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a1 _
  simp [ket]
  ring

lemma Psi_succ {T : ℕ} (A : UAlg M W R k T) (m : ℕ) (h : m + 1 < T + 1) :
    Psi A ⟨m + 1, h⟩ = liftA (A.U ⟨min (m + 1) T, by omega⟩) *ᵥ
      (stO (W := W) (R := R) (k := k) (some : M → Option M) *ᵥ Psi A ⟨m, by omega⟩) := by
  funext z
  obtain ⟨a, H⟩ := z
  unfold Psi
  dsimp only
  rw [run_succ_eq, liftA_apply, liftA_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a1 _
  rw [stO_fixed_rel (cN (M := M) (k := k))
    (fun H' => A.run (stOFixed (W := W) (R := R) (k := k) (some : M → Option M) H') ()
      ⟨m, by omega⟩) a1 H]
  ring

lemma sum_colJ (o : Option (Fin (2 ^ k))) :
    ∑ y : Fin (2 ^ k), colJ y o =
      if o = none then (((Real.sqrt ((2 : ℝ) ^ k)) : ℝ) : ℂ) else 0 := by
  rcases o with _ | z
  · simp only [colJ, sdMat, Matrix.of_apply, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    unfold invSqrtPow
    have hs : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) = 2 ^ k :=
      Real.mul_self_sqrt (by positivity)
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1
    push_cast
    field_simp
    linarith
  · simp only [colJ, sdMat, Matrix.of_apply, reduceCtorEq, if_false, Option.some.injEq]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring

lemma init_J (φ0 : AReg M W R k → ℂ) :
    Vgen (W := W) (R := R) colJ *ᵥ (fun z => φ0 z.1 * cN (M := M) (k := k)) =
      fun z => φ0 z.1 * ket (fun _ => (none : Option (Fin (2 ^ k)))) z.2 := by
  funext z
  obtain ⟨a, Dc⟩ := z
  rw [Vgen_apply]
  have h1 : ∑ Dh : SDB M k, (∏ b, colJ (Dh b) (Dc b)) * (φ0 (a, Dh).1 * cN (M := M) (k := k)) =
      φ0 a * cN (M := M) (k := k) * ∏ b, ∑ y : Fin (2 ^ k), colJ y (Dc b) := by
    rw [Fintype.prod_sum (fun b y => colJ y (Dc b)), Finset.mul_sum]
    apply Finset.sum_congr rfl; intro Dh _; ring
  rw [h1]
  simp only [sum_colJ, ket]
  by_cases h : Dc = fun _ => none
  · subst h
    simp only [if_true, Finset.prod_const, Finset.card_univ]
    -- cN * (√(2^k))^|M| = 1
    have hcard : (Fintype.card (SDB M k) : ℝ) = ((2 : ℝ) ^ k) ^ Fintype.card M := by
      simp [SDB]
    have hsq : Real.sqrt (((2 : ℝ) ^ k) ^ Fintype.card M) =
        Real.sqrt ((2 : ℝ) ^ k) ^ Fintype.card M := by
      rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
        Real.mul_self_sqrt (by positivity)]
    unfold cN
    rw [hcard, hsq]
    have hpos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ k) ^ Fintype.card M := by positivity
    rw [← Complex.ofReal_pow, mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne']
    simp
  · rw [if_neg h]
    have : ∃ b, Dc b ≠ none := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    obtain ⟨b, hb⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ b) (by rw [if_neg hb]), mul_zero, mul_zero]

lemma phaseSim_zero {T : ℕ} (A : UAlg M W R k T) :
    A.phaseSim 0 = (if 0 < T then hadU (X := M) (W := W) (R := R) (k := k) else 1) * A.U 0 := by
  unfold UAlg.phaseSim
  simp only [Fin.val_zero, lt_self_iff_false, if_false, Matrix.mul_one]
  rfl

lemma phaseSim_succ_mul {T : ℕ} (A : UAlg M W R k T) (m : ℕ) (h : m + 1 < T + 1) :
    A.phaseSim ⟨min (m + 1) T, by omega⟩ * hadU (X := M) (W := W) (R := R) (k := k) =
      (if m + 1 < T then hadU (X := M) (W := W) (R := R) (k := k) else 1) *
        A.U ⟨min (m + 1) T, by omega⟩ := by
  unfold UAlg.phaseSim
  have h0 : 0 < min (m + 1) T := by omega
  rw [if_pos h0, Matrix.mul_assoc, hadU_mul_self, Matrix.mul_one]
  congr 2
  have : min (m + 1) T = m + 1 := by omega
  simp only [this]

lemma claim_C {T : ℕ} (A B : UAlg M W R k T) (hB : B.U = A.phaseSim) (hφ : B.φ0 = A.φ0) :
    ∀ (m : ℕ) (hm : m < T + 1),
      B.run (cPhO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => none) ⟨m, hm⟩ =
        Vgen colJ *ᵥ (liftA (Dr := SDB M k)
          (if m < T then hadU (X := M) (W := W) (R := R) (k := k) else 1) *ᵥ Psi A ⟨m, hm⟩) := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [run_zero_eq, Psi_zero, liftA_mul, ← liftA_Vgen, init_J, hB, hφ, phaseSim_zero]
  | succ m ih =>
    intro hm
    rw [run_succ_eq, ih (by omega), if_pos (show m < T by omega), cPhO_J, stepE, liftA_Vgen,
      liftA_mul, hB, phaseSim_succ_mul A m hm, Psi_succ A m hm, liftA_mul]

lemma outProb_Psi {T : ℕ} (A : UAlg M W R k T) (j : Fin (T + 1)) (r : R) :
    outProb (Psi A j) r = avg fun H : SDB M k =>
      outProb (A.run (stOFixed (W := W) (R := R) (k := k) (some : M → Option M) H) () j) r := by
  unfold avg
  simp only [outProb_split, Fintype.sum_unique]
  have hc : ∀ z : ℂ, Complex.normSq (cN (M := M) (k := k) * z) =
      (Fintype.card (SDB M k) : ℝ)⁻¹ * Complex.normSq z := by
    intro z
    unfold cN
    rw [Complex.normSq_mul, Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (by positivity)]
  simp only [Psi, hc]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  split_ifs
  · rfl
  · simp

end db2

end N49

open N49

theorem solution {M W R : Type} [Fintype M] [DecidableEq M] [Fintype W] [DecidableEq W]
    [Fintype R] [DecidableEq R] {k T : ℕ} (A B : UAlg M W R k T) (hB : B.U = A.phaseSim)
    (hφ : B.φ0 = A.φ0) (r : R) :
    A.randomOracleOut (some : M → Option M) r =
      outProb (B.final (cPhO (W := W) (R := R) (k := k) (some : M → Option M)) (fun _ => none))
        r := by
  unfold UAlg.randomOracleOut UAlg.final
  rw [show Fin.last T = ⟨T, by omega⟩ from rfl, claim_C A B hB hφ T (by omega),
    if_neg (lt_irrefl T), liftA_one, outProb_Vgen colJ colJ_orth, outProb_Psi]
