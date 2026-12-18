-- Prove2me | solution 1 for NestedCollisionTS.lemma_5_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T11:25:35.634839+00:00
-- url     : https://prove2.me/submissions/a1ef915a-86e3-4fa0-81fc-2876da3fbb03

import Mathlib
import Definitions.hex_72.hex_d2.Def_NestedCollisionTS_Basic
import Definitions.hex_cf.hex_84.Def_NestedCollisionTS_Compressed
import Theorems.hex_99.hex_bb.Thm_NestedCollisionTS_proposition_5_5

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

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

open Matrix

namespace NestedCollisionTS

section Sgn

private lemma sgn_zero_left {n : ℕ} (y : Fin (2 ^ n)) : sgn (0 : Fin (2 ^ n)) y = 1 := by
  unfold sgn bdot
  simp

private lemma cnt_split {n : ℕ} (i : Fin n) (f : Fin n → ℕ) :
    ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j := by
  rw [Finset.add_sum_erase _ _ (Finset.mem_univ i)]

private lemma sum_sgn {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) : ∑ y : Fin (2 ^ n), sgn u y = 0 := by
  obtain ⟨j, hj, -⟩ := Nat.exists_most_significant_bit (show u.val ≠ 0 from fun h => hu (Fin.ext h))
  have hjn : j < n := by
    by_contra hc
    push Not at hc
    have : u.val < 2 ^ j := lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right (by norm_num) hc)
    rw [Nat.testBit_eq_false_of_lt this] at hj
    exact absurd hj (by simp)
  set i : Fin n := ⟨j, hjn⟩
  have hlt : 2 ^ j < 2 ^ n := Nat.pow_lt_pow_right (by norm_num) hjn
  let fl : Fin (2 ^ n) → Fin (2 ^ n) := fun y => ⟨y.val ^^^ 2 ^ j, Nat.xor_lt_two_pow y.isLt hlt⟩
  have hinv : Function.Involutive fl := by
    intro y; apply Fin.ext; simp [fl, Nat.xor_assoc]
  have hflip : ∀ y, sgn u (fl y) = - sgn u y := by
    intro y
    unfold sgn bdot
    rw [← neg_one_pow_eq_pow_mod_two, ← neg_one_pow_eq_pow_mod_two]
    set c : Fin n → Fin (2 ^ n) → ℕ := fun k z => if (u.val.testBit k.val && z.val.testBit k.val) then 1 else 0
    have h1 := cnt_split i (fun k => c k (fl y))
    have h2 := cnt_split i (fun k => c k y)
    have hrest : ∑ k ∈ Finset.univ.erase i, c k (fl y) = ∑ k ∈ Finset.univ.erase i, c k y := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hki : k.val ≠ j := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
      simp only [c, fl, Nat.testBit_xor, Nat.testBit_two_pow, Bool.xor_false]
      simp [Ne.symm hki]
    have hi : c i (fl y) + c i y = 1 := by
      simp only [c, fl, Nat.testBit_xor, Nat.testBit_two_pow]
      simp only [i, hj, decide_true, Bool.true_and]
      cases y.val.testBit j <;> simp
    show (-1 : ℂ) ^ (∑ k, c k (fl y)) = -(-1 : ℂ) ^ (∑ k, c k y)
    rw [h1, h2, hrest]
    have : c i (fl y) = 1 - c i y := by omega
    have hc01 : c i y = 0 ∨ c i y = 1 := by simp only [c]; split_ifs <;> simp
    rcases hc01 with h0 | h0
    · rw [this, h0]; simp [pow_add]
    · rw [this, h0]; simp [pow_add]
  have hsum : ∑ y, sgn u (fl y) = ∑ y, sgn u y :=
    Fintype.sum_bijective fl hinv.bijective _ _ (fun _ => rfl)
  simp only [hflip, Finset.sum_neg_distrib] at hsum
  have : (2 : ℂ) * ∑ y, sgn u y = 0 := by linear_combination -hsum
  simpa using this

private lemma sgn_sq' {n : ℕ} (u y : Fin (2 ^ n)) : sgn u y * sgn u y = 1 := by
  unfold sgn; rw [← pow_add, ← two_mul, pow_mul]; simp

private lemma norm_sgn {n : ℕ} (u y : Fin (2 ^ n)) : ‖sgn u y‖ = 1 := by
  unfold sgn; simp

end Sgn

section Unit

private lemma invSqrtPow_sq (k : ℕ) : invSqrtPow k * invSqrtPow k = (((2 : ℝ) ^ k)⁻¹ : ℝ) := by
  unfold invSqrtPow
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by positivity)]

private lemma invSqrtPow_star (k : ℕ) : star (invSqrtPow k) = invSqrtPow k := by
  unfold invSqrtPow; simp [Complex.conj_ofReal]

private lemma sdMat_herm (k : ℕ) : (sdMat k)ᴴ = sdMat k := by
  ext o o'
  rcases o with _ | z <;> rcases o' with _ | w <;>
    simp [sdMat, conjTranspose_apply, invSqrtPow_star, Complex.conj_ofReal, eq_comm]

private lemma sdMat_sq (k : ℕ) : sdMat k * sdMat k = 1 := by
  have hN : ((Fintype.card (Fin (2 ^ k)) : ℝ)) = (2 : ℝ) ^ k := by simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hs := invSqrtPow_sq k
  ext o o'
  rcases o with _ | z <;> rcases o' with _ | w
  · simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, one_apply_eq]
    rw [mul_zero, zero_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hs]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one]
  · rw [one_apply_ne (by simp)]
    simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, zero_mul, zero_add]
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [mul_comm (((2 : ℝ) ^ k : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one, mul_one, sub_self]
  · rw [one_apply_ne (by simp)]
    simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply, mul_zero, zero_add]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hpos.ne', Complex.ofReal_one, one_mul, sub_self]
  · simp only [mul_apply, Fintype.sum_option, sdMat, Matrix.of_apply]
    rw [hs]
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show ((Fintype.card (Fin (2 ^ k)) : ℂ)) = (((2 : ℝ) ^ k : ℝ) : ℂ) by rw [← hN]; push_cast; rfl]
    by_cases hzw : z = w
    · subst hzw; simp only [if_true, one_apply_eq]
      push_cast
      field_simp
      ring
    · rw [if_neg hzw, one_apply_ne (fun h => hzw (Option.some_injective _ h))]
      push_cast
      field_simp
      ring

private lemma sum_update {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (d : α → β) (x : α) [inst : ∀ d' : α → β, Decidable (∀ b, b ≠ x → d b = d' b)] (g : (α → β) → ℂ) :
    ∑ d' : α → β, (if ∀ b, b ≠ x → d b = d' b then g d' else 0) = ∑ o : β, g (Function.update d x o) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d' => d' x) (fun o => Function.update d x o) ?_ ?_ ?_ ?_ ?_
  · intro d' _; exact Finset.mem_univ _
  · intro o _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro b hb; rw [Function.update_of_ne hb]
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter, Set.mem_setOf_eq] at hd'
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb, hd' b hb]
  · intro o _; simp
  · intro d' hd'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd'
    congr 1
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · rw [Function.update_of_ne hb, hd' b hb]


private lemma lift_unitary {Wk T : Type} [Fintype Wk] [DecidableEq Wk] [Fintype T] [DecidableEq T]
    (U : Matrix Wk Wk ℂ) (hU : Uᴴ * U = 1) :
    (Matrix.of fun (i j : Wk × T) => if i.2 = j.2 then U i.1 j.1 else 0)ᴴ *
      (Matrix.of fun (i j : Wk × T) => if i.2 = j.2 then U i.1 j.1 else 0) = 1 := by
  ext ⟨w, r⟩ ⟨w', r'⟩
  rw [mul_apply, Fintype.sum_prod_type]
  simp only [conjTranspose_apply, Matrix.of_apply]
  have h := congrFun (congrFun hU w) w'
  rw [mul_apply] at h
  simp only [conjTranspose_apply] at h
  by_cases hr : r = r'
  · subst hr
    rw [Finset.sum_comm, Finset.sum_eq_single r]
    · simp only [if_true]
      rw [h, one_apply, one_apply]
      by_cases hw : w = w' <;> simp [hw]
    · intro r2 _ hr2; simp [hr2]
    · intro h'; exact absurd (Finset.mem_univ _) h'
  · rw [one_apply_ne (fun h' => hr (Prod.ext_iff.mp h').2)]
    refine Finset.sum_eq_zero (fun w2 _ => Finset.sum_eq_zero (fun r2 _ => ?_))
    by_cases h1 : r2 = r
    · subst h1; simp [Ne.symm hr, hr]
    · simp [h1]

end Unit

section CPhO

private noncomputable def phiU {n : ℕ} (u : Fin (2 ^ n)) : Option (Fin (2 ^ n)) → ℂ := fun o =>
  match o with
  | none => 1
  | some v => sgn u v

private noncomputable def Cu {n : ℕ} (u : Fin (2 ^ n)) : Matrix (Option (Fin (2 ^ n))) (Option (Fin (2 ^ n))) ℂ :=
  sdMat n * diagonal (phiU u) * sdMat n

private lemma Cu_apply {n : ℕ} (u : Fin (2 ^ n)) (a c : Option (Fin (2 ^ n))) :
    Cu u a c = ∑ o, sdMat n a o * phiU u o * sdMat n o c := by
  unfold Cu
  simp only [mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private lemma Cu_zero {n : ℕ} : Cu (0 : Fin (2 ^ n)) = 1 := by
  unfold Cu
  have : phiU (0 : Fin (2 ^ n)) = fun _ => 1 := by
    funext o; rcases o with _ | v
    · rfl
    · exact sgn_zero_left v
  rw [this, diagonal_one, Matrix.mul_one, sdMat_sq]

private lemma Cu_some_none {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 : Fin (2 ^ n)) :
    Cu u (some y0) none = sgn u y0 * invSqrtPow n := by
  rw [Cu_apply, Fintype.sum_option]
  simp only [sdMat, Matrix.of_apply, phiU, mul_one, zero_mul, mul_zero, zero_add]
  simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_sgn u hu]
  ring

private lemma Cu_some_some {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 y : Fin (2 ^ n)) (hy : y ≠ y0) :
    Cu u (some y0) (some y) = (((2 : ℝ) ^ n)⁻¹ : ℝ) * (1 - sgn u y0 - sgn u y) := by
  rw [Cu_apply, Fintype.sum_option]
  simp only [sdMat, Matrix.of_apply, phiU, mul_one]
  rw [invSqrtPow_sq]
  have hs := sum_sgn u hu
  simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [if_neg (Ne.symm hy)]
  have e1 : ∑ x : Fin (2 ^ n), (((2 : ℝ) ^ n)⁻¹ : ℝ) * sgn u x * (((2 : ℝ) ^ n)⁻¹ : ℝ) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hs]; ring
  rw [e1]
  ring

private lemma norm_Cu_some_some {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 y : Fin (2 ^ n)) (hy : y ≠ y0) :
    ‖Cu u (some y0) (some y)‖ ≤ 3 / (2 : ℝ) ^ n := by
  rw [Cu_some_some u hu y0 y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have h1 : ‖(1 : ℂ) - sgn u y0 - sgn u y‖ ≤ 3 := by
    calc ‖(1 : ℂ) - sgn u y0 - sgn u y‖ ≤ ‖(1 : ℂ) - sgn u y0‖ + ‖sgn u y‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖sgn u y0‖) + ‖sgn u y‖ := by gcongr; exact norm_sub_le _ _
      _ = 3 := by rw [norm_sgn, norm_sgn, norm_one]; norm_num
  rw [div_eq_inv_mul]
  gcongr

private lemma norm_Cu_some_none {n : ℕ} (u : Fin (2 ^ n)) (hu : u ≠ 0) (y0 : Fin (2 ^ n)) :
    ‖Cu u (some y0) none‖ = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
  rw [Cu_some_none u hu, norm_mul, norm_sgn, one_mul]
  unfold invSqrtPow
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]

variable {M n0 : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

private def Ctl {A D : Type} [DecidableEq A] (G : A → Matrix D D ℂ) : Matrix (A × D) (A × D) ℂ :=
  Matrix.of fun i j => if i.1 = j.1 then G i.1 i.2 j.2 else 0

private lemma Ctl_mul {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] (G H : A → Matrix D D ℂ) :
    Ctl G * Ctl H = Ctl (fun a => G a * H a) := by
  ext i j
  rw [mul_apply, Fintype.sum_prod_type, Fintype.sum_eq_single i.1]
  · simp only [Ctl, Matrix.of_apply, if_true]
    by_cases h : i.1 = j.1
    · simp only [h, if_true, mul_apply]
    · simp only [h, if_false, mul_zero, Finset.sum_const_zero]
  · intro a ha
    refine Finset.sum_eq_zero (fun d _ => ?_)
    simp only [Ctl, Matrix.of_apply]
    rw [if_neg (fun h => ha h.symm), zero_mul]

private noncomputable def sdAt {M n : ℕ} (x : Fin M) : Matrix (CDB (Fin M) n) (CDB (Fin M) n) ℂ :=
  fun d d' => if ∀ b, b ≠ x → d b = d' b then sdMat n (d x) (d' x) else 0

private lemma stdDecomp_eq :
    stdDecomp (X := Fin M) (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)) =
      Ctl (fun A => sdAt A.1) := by
  ext i j
  simp only [stdDecomp, Ctl, Matrix.of_apply, sdAt]
  by_cases h : i.1 = j.1
  · simp only [h, if_true]
    split_ifs <;> rfl
  · simp only [h, if_false]

private lemma cphoPrime_eq :
    cphoPrime (X := Fin M) (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)) =
      Ctl (fun A => diagonal (fun D : CDB (Fin M) n0 => phiU A.2.1 (D A.1))) := by
  ext i j
  simp only [cphoPrime, Ctl, Matrix.of_apply, diagonal_apply]
  by_cases h : i = j
  · subst h
    simp only [if_true]
    rcases i.2 i.1.1 with _ | v <;> rfl
  · rw [if_neg h]
    by_cases h1 : i.1 = j.1
    · rw [if_pos h1, if_neg (fun h2 => h (Prod.ext h1 h2))]
    · rw [if_neg h1]

private lemma core_mat (x : Fin M) (u : Fin (2 ^ n0)) :
    sdAt (n := n0) x * diagonal (fun D : CDB (Fin M) n0 => phiU u (D x)) * sdAt x =
      Matrix.of fun d d'' => if ∀ b, b ≠ x → d b = d'' b then Cu u (d x) (d'' x) else 0 := by
  ext d d''
  rw [mul_apply, Matrix.of_apply]
  simp only [Matrix.mul_diagonal, sdAt, ite_mul, zero_mul]
  refine Eq.trans (sum_update d x (fun d' => sdMat n0 (d x) (d' x) * phiU u (d' x) *
    (if ∀ b, b ≠ x → d' b = d'' b then sdMat n0 (d' x) (d'' x) else 0))) ?_
  simp only [Function.update_self]
  have hcond : ∀ o : Option (Fin (2 ^ n0)), (∀ b, b ≠ x → Function.update d x o b = d'' b) ↔
      (∀ b, b ≠ x → d b = d'' b) := by
    intro o
    constructor
    · intro h b hb; rw [← h b hb, Function.update_of_ne hb]
    · intro h b hb; rw [Function.update_of_ne hb, h b hb]
  simp only [hcond]
  by_cases h : ∀ b, b ≠ x → d b = d'' b
  · have h' : (∀ b, b ≠ x → d b = d'' b) = True := propext ⟨fun _ => trivial, fun _ => h⟩
    simp only [h', if_true]
    rw [Cu_apply]
  · have h' : (∀ b, b ≠ x → d b = d'' b) = False := propext ⟨fun h2 => h h2, fun h2 => h2.elim⟩
    simp only [h', if_false, mul_zero, Finset.sum_const_zero]

private lemma cPhO_apply (i j : AReg (Fin M) W R n0 × CDB (Fin M) n0) :
    cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)) i j =
      if i.1 = j.1 then (if ∀ b, b ≠ i.1.1 → i.2 b = j.2 b then Cu i.1.2.1 (i.2 i.1.1) (j.2 i.1.1) else 0)
      else 0 := by
  unfold cPhO
  rw [stdDecomp_eq, cphoPrime_eq, Ctl_mul, Ctl_mul]
  simp only [Ctl, Matrix.of_apply]
  by_cases h : i.1 = j.1
  · rw [if_pos h, if_pos h, core_mat, Matrix.of_apply]
  · rw [if_neg h, if_neg h]

private lemma cPhO_mulVec (ξ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) (i : AReg (Fin M) W R n0 × CDB (Fin M) n0) :
    (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M))).mulVec ξ i =
      ∑ o, Cu i.1.2.1 (i.2 i.1.1) o * ξ (i.1, Function.update i.2 i.1.1 o) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_eq_single i.1]
  · simp only [cPhO_apply, if_true, ite_mul, zero_mul]
    refine Eq.trans (sum_update i.2 i.1.1 (fun d' => Cu i.1.2.1 (i.2 i.1.1) (d' i.1.1) * ξ (i.1, d'))) ?_
    simp only [Function.update_self]
  · intro a ha
    refine Finset.sum_eq_zero (fun d _ => ?_)
    rw [cPhO_apply, if_neg (fun h => ha h.symm), zero_mul]

end CPhO

section CPhOU
variable {M n0 : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]

private lemma Ctl_ct {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] (G : A → Matrix D D ℂ) :
    (Ctl G)ᴴ = Ctl (fun a => (G a)ᴴ) := by
  ext i j
  simp only [Ctl, conjTranspose_apply, Matrix.of_apply]
  by_cases h : i.1 = j.1
  · rw [if_pos h.symm, if_pos h, h]
  · rw [if_neg (Ne.symm h), if_neg h, star_zero]

private lemma Ctl_one {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D] :
    Ctl (fun _ : A => (1 : Matrix D D ℂ)) = 1 := by
  ext i j
  simp only [Ctl, Matrix.of_apply, Matrix.one_apply, Prod.ext_iff]
  by_cases h : i.1 = j.1 <;> simp [h]

private lemma sdAt_ct (x : Fin M) : (sdAt (n := n0) x)ᴴ = sdAt x := by
  ext d d'
  simp only [sdAt, conjTranspose_apply]
  have hsym : (∀ b, b ≠ x → d' b = d b) ↔ (∀ b, b ≠ x → d b = d' b) :=
    ⟨fun h b hb => (h b hb).symm, fun h b hb => (h b hb).symm⟩
  by_cases h : ∀ b, b ≠ x → d b = d' b
  · rw [if_pos (hsym.mpr h), if_pos h]
    have := congrFun (congrFun (sdMat_herm n0) (d x)) (d' x)
    rw [conjTranspose_apply] at this
    exact this
  · rw [if_neg (fun h' => h (hsym.mp h')), if_neg h, star_zero]

private lemma sdAt_sq (x : Fin M) : sdAt (n := n0) x * sdAt x = 1 := by
  ext d d''
  rw [mul_apply]
  simp only [sdAt, ite_mul, zero_mul]
  rw [sum_update d x (fun d' => sdMat n0 (d x) (d' x) *
    (if ∀ b, b ≠ x → d' b = d'' b then sdMat n0 (d' x) (d'' x) else 0))]
  simp only [Function.update_self]
  have hcond : ∀ o : Option (Fin (2 ^ n0)), (∀ b, b ≠ x → Function.update d x o b = d'' b) ↔
      (∀ b, b ≠ x → d b = d'' b) := by
    intro o
    constructor
    · intro h b hb; rw [← h b hb, Function.update_of_ne hb]
    · intro h b hb; rw [Function.update_of_ne hb, h b hb]
  simp only [hcond]
  by_cases h : ∀ b, b ≠ x → d b = d'' b
  · simp only [if_pos h]
    have := congrFun (congrFun (sdMat_sq n0) (d x)) (d'' x)
    rw [mul_apply] at this
    rw [this]
    by_cases hx : d x = d'' x
    · have hdd : d = d'' := funext fun b => by
        by_cases hb : b = x
        · subst hb; exact hx
        · exact h b hb
      subst hdd; simp
    · rw [one_apply_ne hx, one_apply_ne (fun h' => hx (congrFun h' x))]
  · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
    rw [one_apply_ne (fun h' => h (fun b _ => congrFun h' b))]

private lemma phiU_unit {n : ℕ} (u : Fin (2 ^ n)) (o : Option (Fin (2 ^ n))) :
    star (phiU u o) * phiU u o = 1 := by
  rcases o with _ | v
  · simp [phiU]
  · simp only [phiU]
    have hs : star (sgn u v) = sgn u v := by
      unfold sgn; rw [star_pow, star_neg, star_one]
    rw [hs, sgn_sq']

lemma cPhO_unitary :
    (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))ᴴ *
      cPhO (some : Fin M → Option (Fin M)) = 1 := by
  unfold cPhO
  rw [stdDecomp_eq, cphoPrime_eq, Ctl_mul, Ctl_mul, Ctl_ct, Ctl_mul, ← Ctl_one]
  congr 1
  funext a
  set S := sdAt (n := n0) a.1
  set Dg := diagonal (fun D : CDB (Fin M) n0 => phiU a.2.1 (D a.1))
  have hSS : ∀ X : Matrix (CDB (Fin M) n0) (CDB (Fin M) n0) ℂ, S * (S * X) = X := by
    intro X; rw [← Matrix.mul_assoc, sdAt_sq, Matrix.one_mul]
  have hDD : ∀ X : Matrix (CDB (Fin M) n0) (CDB (Fin M) n0) ℂ, Dgᴴ * (Dg * X) = X := by
    intro X
    rw [← Matrix.mul_assoc, diagonal_conjTranspose, diagonal_mul_diagonal]
    have : (diagonal fun i => (star fun D : CDB (Fin M) n0 => phiU a.2.1 (D a.1)) i *
        phiU a.2.1 (i a.1)) = 1 := by
      rw [← diagonal_one]
      congr 1
      funext D
      exact phiU_unit _ _
    rw [this, Matrix.one_mul]
  rw [conjTranspose_mul, conjTranspose_mul, sdAt_ct]
  simp only [Matrix.mul_assoc]
  rw [hSS, hDD, sdAt_sq]

lemma iso_of_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (ξ : ι → ℂ) : vnorm (U.mulVec ξ) = vnorm ξ := by
  unfold vnorm
  congr 1
  have key : ∀ z : ι → ℂ, ((∑ i, Complex.normSq (z i) : ℝ) : ℂ) = star z ⬝ᵥ z := by
    intro z
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
    rfl
  have h2 : star (U.mulVec ξ) ⬝ᵥ U.mulVec ξ = star ξ ⬝ᵥ ξ := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU, one_mulVec]
  exact_mod_cast (key _).trans (h2.trans (key ξ).symm)

lemma liftA_unitary' {X : Type} [Fintype X] [DecidableEq X] {Dr : Type} [Fintype Dr]
    [DecidableEq Dr] {k : ℕ} (U : Matrix (AReg X W R k) (AReg X W R k) ℂ) (hU : Uᴴ * U = 1) :
    (liftA (Dr := Dr) U)ᴴ * liftA (Dr := Dr) U = 1 :=
  lift_unitary U hU

end CPhOU

end NestedCollisionTS

namespace L56

open Matrix

/-! ### Norm tools -/

lemma vnorm_sq {J : Type} [Fintype J] (u : J → ℂ) : vnorm u ^ 2 = ∑ j, Complex.normSq (u j) :=
  Real.sq_sqrt (Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)

lemma vnorm_nn {J : Type} [Fintype J] (u : J → ℂ) : 0 ≤ vnorm u := Real.sqrt_nonneg _

lemma mink {J : Type} [Fintype J] (u v : J → ℂ) :
    vnorm (fun j => u j + v j) ≤ vnorm u + vnorm v := by
  unfold vnorm
  set A := ∑ j, Complex.normSq (u j)
  set B := ∑ j, Complex.normSq (v j)
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hcs : ∑ j, ‖u j‖ * ‖v j‖ ≤ Real.sqrt A * Real.sqrt B := by
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun j => ‖u j‖) (fun j => ‖v j‖)
    simp only [Complex.sq_norm] at this
    exact this
  have hre : ∀ j, (u j * (starRingEnd ℂ) (v j)).re ≤ ‖u j‖ * ‖v j‖ := by
    intro j
    calc (u j * (starRingEnd ℂ) (v j)).re ≤ ‖u j * (starRingEnd ℂ) (v j)‖ := Complex.re_le_norm _
      _ = ‖u j‖ * ‖v j‖ := by rw [norm_mul, Complex.norm_conj]
  have hsum : ∑ j, Complex.normSq (u j + v j) ≤ (Real.sqrt A + Real.sqrt B) ^ 2 := by
    simp_rw [Complex.normSq_add]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : ∑ j, (u j * (starRingEnd ℂ) (v j)).re ≤ ∑ j, ‖u j‖ * ‖v j‖ :=
      Finset.sum_le_sum fun j _ => hre j
    have e : (Real.sqrt A + Real.sqrt B) ^ 2 = A + B + 2 * (Real.sqrt A * Real.sqrt B) := by
      rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]; ring
    rw [e]
    linarith
  calc Real.sqrt (∑ j, Complex.normSq (u j + v j)) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B) ^ 2) :=
        Real.sqrt_le_sqrt hsum
    _ = Real.sqrt A + Real.sqrt B := Real.sqrt_sq (by positivity)

lemma mink_sub {J : Type} [Fintype J] (u v : J → ℂ) :
    vnorm (fun j => u j - v j) ≤ vnorm u + vnorm v := by
  have h := mink u (fun j => -v j)
  have e : vnorm (fun j => -v j) = vnorm v := by
    unfold vnorm; simp_rw [Complex.normSq_neg]
  simp only [← sub_eq_add_neg] at h
  rw [e] at h
  exact h

lemma vnorm_mul {J : Type} [Fintype J] (c : ℂ) (u : J → ℂ) :
    vnorm (fun j => c * u j) = ‖c‖ * vnorm u := by
  unfold vnorm
  simp_rw [Complex.normSq_mul]
  rw [← Finset.mul_sum, Real.sqrt_mul (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

lemma normSq_sum_le {J : Type} [Fintype J] (f : J → ℂ) :
    Complex.normSq (∑ j, f j) ≤ (Fintype.card J : ℝ) * ∑ j, Complex.normSq (f j) := by
  rw [Complex.normSq_eq_norm_sq]
  have h1 : ‖∑ j, f j‖ ≤ ∑ j, ‖f j‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset J)) (f := fun j => ‖f j‖)
  simp only [Finset.card_univ] at h2
  calc ‖∑ j, f j‖ ^ 2 ≤ (∑ j, ‖f j‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (Fintype.card J : ℝ) * ∑ j, ‖f j‖ ^ 2 := h2
    _ = (Fintype.card J : ℝ) * ∑ j, Complex.normSq (f j) := by
        simp_rw [Complex.normSq_eq_norm_sq]

lemma vnorm_const {J : Type} [Fintype J] (m : ℂ) :
    vnorm (fun _ : J => m) = Real.sqrt (Fintype.card J) * ‖m‖ := by
  unfold vnorm
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
    Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]

lemma norm_sum_le_vnorm {J : Type} [Fintype J] (f : J → ℂ) :
    ‖∑ j, f j‖ ≤ Real.sqrt (Fintype.card J) * vnorm f := by
  have h := normSq_sum_le f
  rw [Complex.normSq_eq_norm_sq] at h
  unfold vnorm
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  calc ‖∑ j, f j‖ = |‖∑ j, f j‖| := (abs_of_nonneg (norm_nonneg _)).symm
    _ ≤ _ := Real.abs_le_sqrt h

/-! ### Two database entries -/

section two
variable {k : ℕ}

/-- `⟨y| StdDecomp |o⟩`. -/
noncomputable def S (k : ℕ) (y : Fin (2 ^ k)) (o : Option (Fin (2 ^ k))) : ℂ := sdMat k o (some y)

noncomputable def eN (k : ℕ) : ℂ := (((2 : ℝ) ^ k)⁻¹ : ℝ)

lemma S_none (y : Fin (2 ^ k)) : S k y none = invSqrtPow k := rfl

lemma S_some (y v : Fin (2 ^ k)) : S k y (some v) = (if v = y then 1 else 0) - eN k := rfl

noncomputable def X2 (φ : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → ℂ) (y : Fin (2 ^ k)) : ℂ :=
  ∑ o, ∑ o', S k y o * S k y o' * φ o o'

lemma S_sum (f : Fin (2 ^ k) → ℂ) (y : Fin (2 ^ k)) :
    ∑ v, S k y (some v) * f v = f y - eN k * ∑ v, f v := by
  simp only [S_some, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.mul_sum]

lemma rN_pos : (0 : ℝ) < Real.sqrt ((2 : ℝ) ^ k) := Real.sqrt_pos.mpr (by positivity)

lemma rN_sq : Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k) = 2 ^ k :=
  Real.mul_self_sqrt (by positivity)

lemma norm_eN : ‖eN k‖ = ((2 : ℝ) ^ k)⁻¹ := by
  unfold eN; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

lemma norm_c : ‖invSqrtPow k‖ = (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  unfold invSqrtPow
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr rN_pos)]

lemma card_fin2 : (Fintype.card (Fin (2 ^ k)) : ℝ) = 2 ^ k := by
  rw [Fintype.card_fin]; push_cast; ring

lemma bound_lin (f : Fin (2 ^ k) → ℂ) :
    vnorm (fun y => ∑ v, S k y (some v) * f v) ≤ 2 * vnorm f := by
  simp_rw [S_sum]
  refine le_trans (mink_sub f (fun _ => eN k * ∑ v, f v)) ?_
  rw [vnorm_const, card_fin2, norm_mul, norm_eN]
  have hs := norm_sum_le_vnorm f
  rw [card_fin2] at hs
  have hr := rN_pos (k := k)
  have hrr := rN_sq (k := k)
  have : Real.sqrt ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k)⁻¹ * ‖∑ v, f v‖) ≤ vnorm f := by
    calc Real.sqrt ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k)⁻¹ * ‖∑ v, f v‖)
        ≤ Real.sqrt ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k)⁻¹ * (Real.sqrt ((2 : ℝ) ^ k) * vnorm f)) := by
          gcongr
      _ = ((2 : ℝ) ^ k)⁻¹ * (Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt ((2 : ℝ) ^ k)) * vnorm f := by
          ring
      _ = vnorm f := by rw [hrr, inv_mul_cancel₀ (by positivity), one_mul]
  linarith

lemma hinv_r : ((2 : ℝ) ^ k)⁻¹ * Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  rw [inv_mul_eq_div, Real.sqrt_div_self', one_div]

lemma rows_bound (γ : Fin (2 ^ k) → Fin (2 ^ k) → ℂ) :
    vnorm (fun y => ∑ v', γ y v') ≤
      Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ v, ∑ v', Complex.normSq (γ v v')) := by
  unfold vnorm
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have := normSq_sum_le (γ y)
  rwa [card_fin2] at this

lemma cols_bound (γ : Fin (2 ^ k) → Fin (2 ^ k) → ℂ) :
    vnorm (fun y => ∑ v, γ v y) ≤
      Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt (∑ v, ∑ v', Complex.normSq (γ v v')) := by
  have h := rows_bound (fun a b => γ b a)
  have e : ∑ v, ∑ v', Complex.normSq (γ v' v) = ∑ v, ∑ v', Complex.normSq (γ v v') :=
    Finset.sum_comm
  rw [e] at h
  exact h

lemma total_bound (γ : Fin (2 ^ k) → Fin (2 ^ k) → ℂ) :
    ‖∑ v, ∑ v', γ v v'‖ ≤ (2 : ℝ) ^ k * Real.sqrt (∑ v, ∑ v', Complex.normSq (γ v v')) := by
  have h1 := norm_sum_le_vnorm (fun v => ∑ v', γ v v')
  rw [card_fin2] at h1
  have h2 := rows_bound γ
  calc ‖∑ v, ∑ v', γ v v'‖ ≤ Real.sqrt ((2 : ℝ) ^ k) * vnorm (fun v => ∑ v', γ v v') := h1
    _ ≤ Real.sqrt ((2 : ℝ) ^ k) * (Real.sqrt ((2 : ℝ) ^ k) *
          Real.sqrt (∑ v, ∑ v', Complex.normSq (γ v v'))) := by
        gcongr
    _ = _ := by rw [← mul_assoc, rN_sq]

lemma C_eq (γ : Fin (2 ^ k) → Fin (2 ^ k) → ℂ) (hγ : ∀ v, γ v v = 0) (y : Fin (2 ^ k)) :
    ∑ v, ∑ v', S k y (some v) * S k y (some v') * γ v v' =
      -(eN k * ∑ v', γ y v') - eN k * ∑ v, γ v y + eN k * eN k * ∑ v, ∑ v', γ v v' := by
  have h1 : ∀ v, ∑ v', S k y (some v) * S k y (some v') * γ v v' =
      S k y (some v) * (γ v y - eN k * ∑ v', γ v v') := by
    intro v
    rw [← S_sum (fun v' => γ v v') y, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v' _ => by ring
  simp_rw [h1]
  rw [S_sum (fun v => γ v y - eN k * ∑ v', γ v v') y, hγ y, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

lemma bound_C (γ : Fin (2 ^ k) → Fin (2 ^ k) → ℂ) (hγ : ∀ v, γ v v = 0) :
    vnorm (fun y => ∑ v, ∑ v', S k y (some v) * S k y (some v') * γ v v') ≤
      3 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * Real.sqrt (∑ v, ∑ v', Complex.normSq (γ v v')) := by
  simp_rw [C_eq γ hγ]
  set g := Real.sqrt (∑ v, ∑ v', Complex.normSq (γ v v')) with hg
  have hr := rN_pos (k := k)
  have h1 := mink (fun y => -(eN k * ∑ v', γ y v') - eN k * ∑ v, γ v y)
    (fun _ => eN k * eN k * ∑ v, ∑ v', γ v v')
  have h2 := mink_sub (fun y => -(eN k * ∑ v', γ y v')) (fun y => eN k * ∑ v, γ v y)
  have e3 : vnorm (fun y => -(eN k * ∑ v', γ y v')) = ‖eN k‖ * vnorm (fun y => ∑ v', γ y v') := by
    rw [← vnorm_mul]; unfold vnorm; simp_rw [Complex.normSq_neg]
  have e4 : vnorm (fun y => eN k * ∑ v, γ v y) = ‖eN k‖ * vnorm (fun y => ∑ v, γ v y) :=
    vnorm_mul _ _
  rw [e3, e4] at h2
  rw [vnorm_const, card_fin2, norm_mul, norm_mul, norm_eN] at h1
  rw [norm_eN] at h2
  have hR := rows_bound γ
  have hC := cols_bound γ
  have hT := total_bound γ
  rw [← hg] at hR hC hT
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hN : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hNi : 0 ≤ ((2 : ℝ) ^ k)⁻¹ := by positivity
  calc vnorm (fun y => -(eN k * ∑ v', γ y v') - eN k * ∑ v, γ v y + eN k * eN k * ∑ v, ∑ v', γ v v')
      ≤ ((2 : ℝ) ^ k)⁻¹ * vnorm (fun y => ∑ v', γ y v') + ((2 : ℝ) ^ k)⁻¹ * vnorm (fun y => ∑ v, γ v y)
        + Real.sqrt ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ‖∑ v, ∑ v', γ v v'‖) := by
        linarith
    _ ≤ ((2 : ℝ) ^ k)⁻¹ * (Real.sqrt ((2 : ℝ) ^ k) * g) + ((2 : ℝ) ^ k)⁻¹ * (Real.sqrt ((2 : ℝ) ^ k) * g)
        + Real.sqrt ((2 : ℝ) ^ k) * (((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k)⁻¹ * ((2 : ℝ) ^ k * g)) := by
        gcongr
    _ = 3 * (((2 : ℝ) ^ k)⁻¹ * Real.sqrt ((2 : ℝ) ^ k)) * g := by
        field_simp
        ring
    _ = 3 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * g := by rw [hinv_r]

lemma X2_eq (φ : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → ℂ) (h0 : φ none none = 0)
    (y : Fin (2 ^ k)) :
    X2 φ y = invSqrtPow k * ∑ v', S k y (some v') * φ none (some v') +
      invSqrtPow k * ∑ v, S k y (some v) * φ (some v) none +
      ∑ v, ∑ v', S k y (some v) * S k y (some v') * φ (some v) (some v') := by
  unfold X2
  simp only [Fintype.sum_option, S_none, h0, mul_zero, zero_add, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  have e1 : ∑ v', invSqrtPow k * S k y (some v') * φ none (some v') =
      ∑ v', invSqrtPow k * (S k y (some v') * φ none (some v')) :=
    Finset.sum_congr rfl fun _ _ => by ring
  have e2 : ∑ v, S k y (some v) * invSqrtPow k * φ (some v) none =
      ∑ v, invSqrtPow k * (S k y (some v) * φ (some v) none) :=
    Finset.sum_congr rfl fun _ _ => by ring
  rw [e1, e2]
  ring

lemma X2_norm (φ : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → ℂ)
    (h0 : φ none none = 0) (hd : ∀ v, φ (some v) (some v) = 0) :
    vnorm (X2 φ) ≤ (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (2 * vnorm (fun v' => φ none (some v')) +
      2 * vnorm (fun v => φ (some v) none) +
      3 * Real.sqrt (∑ v, ∑ v', Complex.normSq (φ (some v) (some v')))) := by
  have e : X2 φ = fun y => (invSqrtPow k * ∑ v', S k y (some v') * φ none (some v') +
      invSqrtPow k * ∑ v, S k y (some v) * φ (some v) none) +
      ∑ v, ∑ v', S k y (some v) * S k y (some v') * φ (some v) (some v') := by
    funext y; exact X2_eq φ h0 y
  rw [e]
  have h1 := bound_lin (fun v' => φ none (some v'))
  have h2 := bound_lin (fun v => φ (some v) none)
  have h3 := bound_C (fun v v' => φ (some v) (some v')) hd
  have hi : 0 ≤ (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by positivity
  have hm1 := mink (fun y => invSqrtPow k * ∑ v', S k y (some v') * φ none (some v') +
        invSqrtPow k * ∑ v, S k y (some v) * φ (some v) none)
    (fun y => ∑ v, ∑ v', S k y (some v) * S k y (some v') * φ (some v) (some v'))
  have hm2 := mink (fun y => invSqrtPow k * ∑ v', S k y (some v') * φ none (some v'))
    (fun y => invSqrtPow k * ∑ v, S k y (some v) * φ (some v) none)
  beta_reduce at hm1 hm2
  calc _ ≤ vnorm (fun y => invSqrtPow k * ∑ v', S k y (some v') * φ none (some v') +
        invSqrtPow k * ∑ v, S k y (some v) * φ (some v) none) +
        vnorm (fun y => ∑ v, ∑ v', S k y (some v) * S k y (some v') * φ (some v) (some v')) :=
        hm1
    _ ≤ (vnorm (fun y => invSqrtPow k * ∑ v', S k y (some v') * φ none (some v')) +
        vnorm (fun y => invSqrtPow k * ∑ v, S k y (some v) * φ (some v) none)) +
        vnorm (fun y => ∑ v, ∑ v', S k y (some v) * S k y (some v') * φ (some v) (some v')) :=
        add_le_add hm2 le_rfl
    _ = (‖invSqrtPow k‖ * vnorm (fun y => ∑ v', S k y (some v') * φ none (some v')) +
        ‖invSqrtPow k‖ * vnorm (fun y => ∑ v, S k y (some v) * φ (some v) none)) +
        vnorm (fun y => ∑ v, ∑ v', S k y (some v) * S k y (some v') * φ (some v) (some v')) := by
        rw [vnorm_mul, vnorm_mul]
    _ ≤ ((Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (2 * vnorm (fun v' => φ none (some v'))) +
        (Real.sqrt ((2 : ℝ) ^ k))⁻¹ * (2 * vnorm (fun v => φ (some v) none))) +
        3 * (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
          Real.sqrt (∑ v, ∑ v', Complex.normSq (φ (some v) (some v'))) := by
        rw [norm_c]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h1 hi)
          (mul_le_mul_of_nonneg_left h2 hi)) h3
    _ = _ := by ring

theorem rest_bound (φ : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → ℂ)
    (h0 : φ none none = 0) (hd : ∀ v, φ (some v) (some v) = 0) :
    ∑ y, Complex.normSq (X2 φ y) ≤ 17 / 2 ^ k * ∑ o, ∑ o', Complex.normSq (φ o o') := by
  have hX := X2_norm φ h0 hd
  generalize ha : vnorm (fun v' => φ none (some v')) = a at hX
  generalize hb : vnorm (fun v => φ (some v) none) = b at hX
  generalize hg : Real.sqrt (∑ v, ∑ v', Complex.normSq (φ (some v) (some v'))) = g at hX
  have hr := rN_pos (k := k)
  have hsq : a ^ 2 + b ^ 2 + g ^ 2 = ∑ o, ∑ o', Complex.normSq (φ o o') := by
    rw [← ha, ← hb, ← hg, vnorm_sq, vnorm_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)]
    simp only [Fintype.sum_option, h0, Complex.normSq_zero, zero_add, Finset.sum_add_distrib]
    ring
  have ha0 : 0 ≤ a := by rw [← ha]; exact vnorm_nn _
  have hb0 : 0 ≤ b := by rw [← hb]; exact vnorm_nn _
  have hg0 : 0 ≤ g := by rw [← hg]; exact Real.sqrt_nonneg _
  have hcs : (2 * a + 2 * b + 3 * g) ^ 2 ≤ 17 * (a ^ 2 + b ^ 2 + g ^ 2) := by
    nlinarith [sq_nonneg (a - b), sq_nonneg (3 * a - 2 * g), sq_nonneg (3 * b - 2 * g)]
  rw [← vnorm_sq, ← hsq]
  have hX0 : 0 ≤ vnorm (X2 φ) := vnorm_nn _
  have hsq2 := pow_le_pow_left₀ hX0 hX 2
  refine le_trans hsq2 ?_
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  rw [div_mul_eq_mul_div, le_div_iff₀ hN]
  calc ((2 : ℝ) ^ k)⁻¹ * (2 * a + 2 * b + 3 * g) ^ 2 * 2 ^ k = (2 * a + 2 * b + 3 * g) ^ 2 := by
        field_simp
    _ ≤ 17 * (a ^ 2 + b ^ 2 + g ^ 2) := hcs

theorem bb_bound (φ : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → ℂ)
    (h : ∀ o o', ¬(o = none ∧ o' = none) → φ o o' = 0) :
    ∑ y, Complex.normSq (X2 φ y) ≤ ((2 : ℝ) ^ k)⁻¹ * ∑ o, ∑ o', Complex.normSq (φ o o') := by
  have h1 : ∀ v', φ none (some v') = 0 := fun v' => h _ _ (by simp)
  have h2 : ∀ v o', φ (some v) o' = 0 := fun v o' => h _ _ (by simp)
  have hX : ∀ y, X2 φ y = invSqrtPow k * invSqrtPow k * φ none none := by
    intro y
    unfold X2
    simp [Fintype.sum_option, S_none, h1, h2]
  simp_rw [hX]
  simp only [Fintype.sum_option, h1, h2, Complex.normSq_zero, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Complex.normSq_mul]
  have hc : Complex.normSq (invSqrtPow k) = ((2 : ℝ) ^ k)⁻¹ := by
    rw [Complex.normSq_eq_norm_sq, norm_c, inv_pow, Real.sq_sqrt (by positivity)]
  rw [hc, card_fin2]
  have hN : (0 : ℝ) < 2 ^ k := by positivity
  field_simp
  rfl

end two

/-! ### The adjoint of the decompression isometry, and splitting off two entries -/

section contr
variable {k : ℕ} {β : Type} [Fintype β] [DecidableEq β]

lemma S_star (y : Fin (2 ^ k)) (o : Option (Fin (2 ^ k))) : star (S k y o) = S k y o :=
  N49.sdMat_star _ _

lemma S_orth (y y' : Fin (2 ^ k)) :
    ∑ o, star (S k y o) * S k y' o = if y = y' then 1 else 0 := N49.colJ_orth y y'

/-- `J† v` on standard databases. -/
noncomputable def Jd (v : CDB β k → ℂ) (h : SDB β k) : ℂ := ∑ g, (∏ r, S k (h r) (g r)) * v g

lemma contr (v : CDB β k → ℂ) : ∑ h, Complex.normSq (Jd v h) ≤ ∑ g, Complex.normSq (v g) := by
  have hiso := N49.Wgen_iso (M := β) (k := k) (fun y o => S k y o) S_orth (Jd v)
  set Ju : CDB β k → ℂ := fun g => ∑ h, (∏ b, S k (h b) (g b)) * Jd v h with hJu
  have e1 : ((∑ h, Complex.normSq (Jd v h) : ℝ) : ℂ) = ∑ g, v g * star (Ju g) := by
    push_cast
    have hn : ∀ z : ℂ, (Complex.normSq z : ℂ) = star z * z := by
      intro z; rw [Complex.normSq_eq_conj_mul_self]; rfl
    simp_rw [hn]
    have e2 : ∀ h : SDB β k, star (Jd v h) * Jd v h =
        ∑ g, v g * ((∏ b, S k (h b) (g b)) * star (Jd v h)) := by
      intro h
      calc star (Jd v h) * Jd v h = star (Jd v h) * ∑ g, (∏ r, S k (h r) (g r)) * v g := rfl
        _ = _ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun g _ => by ring
    simp_rw [e2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [← Finset.mul_sum, hJu]
    congr 1
    rw [star_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [star_mul', star_prod]
    simp_rw [S_star]
  have e3 : (∑ h, Complex.normSq (Jd v h)) = (∑ g, v g * star (Ju g)).re := by
    rw [← e1, Complex.ofReal_re]
  have hcs : (∑ g, v g * star (Ju g)).re ≤ vnorm v * vnorm Ju := by
    rw [Complex.re_sum]
    have h1 : ∀ g, (v g * star (Ju g)).re ≤ ‖v g‖ * ‖Ju g‖ := by
      intro g
      calc (v g * star (Ju g)).re ≤ ‖v g * star (Ju g)‖ := Complex.re_le_norm _
        _ = ‖v g‖ * ‖Ju g‖ := by rw [norm_mul, norm_star]
    refine le_trans (Finset.sum_le_sum fun g _ => h1 g) ?_
    have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun g => ‖v g‖) (fun g => ‖Ju g‖)
    simp only [Complex.sq_norm] at this
    exact this
  have hJ : vnorm Ju = vnorm (Jd v) := by
    unfold vnorm; rw [hJu]; exact congrArg Real.sqrt hiso
  rw [hJ] at hcs
  rw [← vnorm_sq] at e3
  rw [← vnorm_sq, ← vnorm_sq]
  have h0 := vnorm_nn (Jd v)
  have h0' := vnorm_nn v
  have hle : vnorm (Jd v) ≤ vnorm v := by
    by_cases hz : vnorm (Jd v) = 0
    · rw [hz]; exact h0'
    · have hpos : 0 < vnorm (Jd v) := lt_of_le_of_ne h0 (Ne.symm hz)
      have : vnorm (Jd v) ^ 2 ≤ vnorm v * vnorm (Jd v) := by rw [e3]; exact hcs
      nlinarith
  exact pow_le_pow_left₀ h0 hle 2

end contr

section split
variable {k : ℕ} {α : Type} [DecidableEq α]

abbrev Rst (x x' : α) := {b : α // b ≠ x ∧ b ≠ x'}

/-- Splitting off the entries at `x` and `x'`. -/
def split2 (x x' : α) (hxx : x ≠ x') (γ : Type) : (α → γ) ≃ (γ × γ) × (Rst x x' → γ) where
  toFun f := ((f x, f x'), fun r => f r.1)
  invFun p := fun b => if hb : b = x then p.1.1 else if hb' : b = x' then p.1.2 else p.2 ⟨b, hb, hb'⟩
  left_inv f := by
    funext b
    by_cases hb : b = x
    · subst hb; simp
    · by_cases hb' : b = x'
      · subst hb'; simp [hb]
      · simp [hb, hb']
  right_inv p := by
    obtain ⟨⟨a, a'⟩, g⟩ := p
    simp only [Prod.mk.injEq]
    refine ⟨⟨by simp, by simp [Ne.symm hxx]⟩, ?_⟩
    funext r
    simp [r.2.1, r.2.2]

lemma split2_x (x x' : α) (hxx : x ≠ x') (γ : Type) (p : (γ × γ) × (Rst x x' → γ)) :
    (split2 x x' hxx γ).symm p x = p.1.1 := by
  simp [split2]

lemma split2_x' (x x' : α) (hxx : x ≠ x') (γ : Type) (p : (γ × γ) × (Rst x x' → γ)) :
    (split2 x x' hxx γ).symm p x' = p.1.2 := by
  simp [split2, Ne.symm hxx]

lemma split2_r (x x' : α) (hxx : x ≠ x') (γ : Type) (p : (γ × γ) × (Rst x x' → γ))
    (r : Rst x x') : (split2 x x' hxx γ).symm p r.1 = p.2 r := by
  simp [split2, r.2.1, r.2.2]

lemma prod_split [Fintype α] (x x' : α) (hxx : x ≠ x') (f : α → ℂ) :
    ∏ b, f b = f x * f x' * ∏ r : Rst x x', f r.1 := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ x)]
  rw [← Finset.mul_prod_erase (Finset.univ.erase x) f
    (Finset.mem_erase.mpr ⟨Ne.symm hxx, Finset.mem_univ x'⟩)]
  rw [mul_assoc]
  congr 2
  rw [Finset.prod_subtype ((Finset.univ.erase x).erase x') (p := fun b => b ≠ x ∧ b ≠ x')
    (fun b => by simp [and_comm])]

end split

section pair
variable {k : ℕ} {α : Type} [Fintype α] [DecidableEq α]

theorem pair_bound (x x' : α) (hxx : x ≠ x') (w : CDB α k → ℂ) (κ : ℝ) (hκ : 0 ≤ κ)
    (C : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → Prop)
    (h2 : ∀ φ : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → ℂ,
      (∀ o o', ¬ C o o' → φ o o' = 0) →
      ∑ y, Complex.normSq (X2 φ y) ≤ κ * ∑ o, ∑ o', Complex.normSq (φ o o'))
    (hw : ∀ D : CDB α k, ¬ C (D x) (D x') → w D = 0) :
    ∑ H : SDB α k, (if H x = H x' then Complex.normSq (Jd w H) else 0) ≤
      κ * ∑ D, Complex.normSq (w D) := by
  set eC := split2 x x' hxx (Option (Fin (2 ^ k))) with heC
  set eS := split2 x x' hxx (Fin (2 ^ k)) with heS
  set G : Option (Fin (2 ^ k)) → Option (Fin (2 ^ k)) → (Rst x x' → Fin (2 ^ k)) → ℂ :=
    fun o o' h => Jd (fun g => w (eC.symm ((o, o'), g))) h with hG
  have cx : ∀ p, eC.symm p x = p.1.1 := fun p => split2_x x x' hxx _ p
  have cx' : ∀ p, eC.symm p x' = p.1.2 := fun p => split2_x' x x' hxx _ p
  have cr : ∀ p (r : Rst x x'), eC.symm p r.1 = p.2 r := fun p r => split2_r x x' hxx _ p r
  have sx : ∀ p, eS.symm p x = p.1.1 := fun p => split2_x x x' hxx _ p
  have sx' : ∀ p, eS.symm p x' = p.1.2 := fun p => split2_x' x x' hxx _ p
  have sr : ∀ p (r : Rst x x'), eS.symm p r.1 = p.2 r := fun p r => split2_r x x' hxx _ p r
  have hJ : ∀ H : SDB α k, Jd w H =
      ∑ o, ∑ o', S k (H x) o * S k (H x') o' * G o o' (fun r => H r.1) := by
    intro H
    unfold Jd
    rw [← Equiv.sum_comp eC.symm, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => ?_
    rw [hG]
    simp only [Jd]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [prod_split x x' hxx, cx, cx']
    simp only [cr]
    ring
  have hsum : ∑ H : SDB α k, (if H x = H x' then Complex.normSq (Jd w H) else 0) =
      ∑ h : Rst x x' → Fin (2 ^ k), ∑ y, Complex.normSq (X2 (fun o o' => G o o' h) y) := by
    rw [← Equiv.sum_comp eS.symm, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single y]
    · simp only [sx, sx', if_true]
      rw [hJ]
      simp only [sx, sx', sr]
      rfl
    · intro y' _ hy'
      simp only [sx, sx']
      rw [if_neg (Ne.symm hy')]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hsupp : ∀ h o o', ¬ C o o' → G o o' h = 0 := by
    intro h o o' hc
    rw [hG]
    simp only [Jd]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [hw _ (by rw [cx, cx']; exact hc), mul_zero]
  rw [hsum]
  calc ∑ h : Rst x x' → Fin (2 ^ k), ∑ y, Complex.normSq (X2 (fun o o' => G o o' h) y)
      ≤ ∑ h : Rst x x' → Fin (2 ^ k), κ * ∑ o, ∑ o', Complex.normSq (G o o' h) :=
        Finset.sum_le_sum fun h _ => h2 _ (fun o o' hc => hsupp h o o' hc)
    _ = κ * ∑ o, ∑ o', ∑ h : Rst x x' → Fin (2 ^ k), Complex.normSq (G o o' h) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun o _ => ?_
        rw [Finset.sum_comm]
    _ ≤ κ * ∑ o, ∑ o', ∑ g : Rst x x' → Option (Fin (2 ^ k)),
          Complex.normSq (w (eC.symm ((o, o'), g))) := by
        apply mul_le_mul_of_nonneg_left _ hκ
        refine Finset.sum_le_sum fun o _ => Finset.sum_le_sum fun o' _ => ?_
        exact contr _
    _ = κ * ∑ D, Complex.normSq (w D) := by
        rw [← Equiv.sum_comp eC.symm (fun D => Complex.normSq (w D)), Fintype.sum_prod_type,
          Fintype.sum_prod_type]

end pair

/-! ### The collision chain (Proposition 5.5 summed over the queries) -/

section chain
variable {M N n0 T : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
variable (Lbl : Fin M → Fin N) (ystar : Fin N)

/-- `∑_v v ‖Π_v ψ‖²`. -/
noncomputable def Vof (ψ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) : ℝ :=
  ∑ v ∈ Finset.range (Fintype.card (Fin M) + 1),
    (v : ℝ) * ∑ z, Complex.normSq ((piV (W := W) (R := R) Lbl ystar v).mulVec ψ z)

lemma coll_count (D : CDB (Fin M) n0) (h : HasLblCollision Lbl ystar D) :
    1 ≤ lblCount Lbl ystar D := by
  obtain ⟨a, a', _, _, hn, hl, _⟩ := h
  unfold lblCount
  apply Finset.card_pos.mpr
  exact ⟨a, by simp [hn, hl]⟩

lemma count_le (D : CDB (Fin M) n0) : lblCount Lbl ystar D < Fintype.card (Fin M) + 1 := by
  unfold lblCount
  exact Nat.lt_succ_of_le (Finset.card_le_univ _)

lemma pc_split (X : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    ∑ z, Complex.normSq ((pColl (W := W) (R := R) Lbl ystar).mulVec X z) =
      ∑ v ∈ Finset.range (Fintype.card (Fin M) + 1),
        ∑ z, Complex.normSq ((pV (W := W) (R := R) Lbl ystar v).mulVec X z) := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold pV piV pColl
  simp only [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal]
  rw [Finset.sum_eq_single (lblCount Lbl ystar z.2)]
  · rw [if_pos rfl, one_mul]
  · intro v _ hv
    rw [if_neg (Ne.symm hv), zero_mul, zero_mul, Complex.normSq_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (count_le Lbl ystar z.2)) h

lemma pV_zero (X : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    (pV (W := W) (R := R) Lbl ystar 0).mulVec X = 0 := by
  classical
  funext z
  unfold pV piV pColl
  simp only [Matrix.diagonal_mul_diagonal, Matrix.mulVec_diagonal, Pi.zero_apply]
  by_cases h : HasLblCollision Lbl ystar z.2
  · have := coll_count Lbl ystar z.2 h
    rw [if_neg (by omega), zero_mul, zero_mul]
  · rw [if_neg h, mul_zero, zero_mul]

lemma step_bound (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (AReg (Fin M) W R n0) ℂ)
    (ψ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    ∑ z, Complex.normSq (((pColl (W := W) (R := R) Lbl ystar *
        cPhO (some : Fin M → Option (Fin M)) * liftA U * (1 - pColl Lbl ystar)).mulVec ψ) z) ≤
      20 / 2 ^ n0 * Vof Lbl ystar ψ := by
  set Y := cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)) * liftA U *
    (1 - pColl Lbl ystar) with hY
  have e1 : pColl (W := W) (R := R) Lbl ystar * cPhO (some : Fin M → Option (Fin M)) *
      liftA U * (1 - pColl Lbl ystar) = pColl Lbl ystar * Y := by
    rw [hY]; simp only [Matrix.mul_assoc]
  rw [e1, ← Matrix.mulVec_mulVec, pc_split]
  set p : ℕ → ℝ := fun v => ∑ z, Complex.normSq ((piV (W := W) (R := R) Lbl ystar v).mulVec ψ z)
    with hp
  have hp0 : ∀ v, 0 ≤ p v := fun v => Finset.sum_nonneg fun z _ => Complex.normSq_nonneg _
  have hVof : Vof Lbl ystar ψ = ∑ v ∈ Finset.range (Fintype.card (Fin M) + 1), (v : ℝ) * p v := rfl
  have ht : ∀ u : ℕ, ∑ z, Complex.normSq ((pV (W := W) (R := R) Lbl ystar (u + 1)).mulVec
      (Y.mulVec ψ) z) ≤ 18 * u / 2 ^ n0 * p (u + 1) + 2 * u / 2 ^ n0 * p u := by
    intro u
    have h55 := proposition_5_5 (W := W) (R := R) Lbl ystar ψ U hU (u + 1) (Nat.succ_pos u)
    rw [hY, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have hu : (((u + 1 : ℕ) : ℝ) - 1) = u := by push_cast; ring
    rw [hu, show u + 1 - 1 = u from rfl] at h55
    set a := vnorm ((pV (W := W) (R := R) Lbl ystar (u + 1) * cPhO (some : Fin M → Option (Fin M)) *
      liftA U * (1 - pColl Lbl ystar)).mulVec ψ) with ha
    have hsq : ∑ z, Complex.normSq ((pV (W := W) (R := R) Lbl ystar (u + 1) *
        cPhO (some : Fin M → Option (Fin M)) * liftA U * (1 - pColl Lbl ystar)).mulVec ψ z) =
        a ^ 2 := (vnorm_sq _).symm
    rw [hsq]
    have hq1 : vnorm ((piV (W := W) (R := R) Lbl ystar (u + 1)).mulVec ψ) ^ 2 = p (u + 1) :=
      vnorm_sq _
    have hq0 : vnorm ((piV (W := W) (R := R) Lbl ystar u).mulVec ψ) ^ 2 = p u := vnorm_sq _
    set q1 := vnorm ((piV (W := W) (R := R) Lbl ystar (u + 1)).mulVec ψ)
    set q0 := vnorm ((piV (W := W) (R := R) Lbl ystar u).mulVec ψ)
    set r := Real.sqrt ((u : ℝ) / 2 ^ n0)
    have hr : r ^ 2 = u / 2 ^ n0 := Real.sq_sqrt (by positivity)
    have ha0 : 0 ≤ a := vnorm_nn _
    have hq10 : 0 ≤ q1 := vnorm_nn _
    have hq00 : 0 ≤ q0 := vnorm_nn _
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have h1 : a ^ 2 ≤ (3 * r * q1 + r * q0) ^ 2 := pow_le_pow_left₀ ha0 h55 2
    have h2 : (3 * r * q1 + r * q0) ^ 2 ≤ 18 * (r ^ 2 * q1 ^ 2) + 2 * (r ^ 2 * q0 ^ 2) := by
      nlinarith [sq_nonneg (3 * r * q1 - r * q0)]
    rw [← hq1, ← hq0]
    have e : 18 * (u : ℝ) / 2 ^ n0 * q1 ^ 2 + 2 * u / 2 ^ n0 * q0 ^ 2 =
        18 * (r ^ 2 * q1 ^ 2) + 2 * (r ^ 2 * q0 ^ 2) := by rw [hr]; ring
    rw [e]
    linarith
  rw [Finset.sum_range_succ', pV_zero]
  simp only [Pi.zero_apply, Complex.normSq_zero, Finset.sum_const_zero, add_zero]
  have hb1 : ∑ u ∈ Finset.range (Fintype.card (Fin M)), (u + 1 : ℝ) * p (u + 1) ≤
      Vof Lbl ystar ψ := by
    rw [hVof, Finset.sum_range_succ' (fun v => (v : ℝ) * p v)]
    push_cast
    simp
  have hb2 : ∑ u ∈ Finset.range (Fintype.card (Fin M)), (u : ℝ) * p u ≤ Vof Lbl ystar ψ := by
    rw [hVof, Finset.sum_range_succ]
    have : 0 ≤ ((Fintype.card (Fin M) : ℕ) : ℝ) * p (Fintype.card (Fin M)) :=
      mul_nonneg (Nat.cast_nonneg _) (hp0 _)
    linarith
  have hb3 : ∑ u ∈ Finset.range (Fintype.card (Fin M)), (18 * (u : ℝ) / 2 ^ n0 * p (u + 1) +
      2 * u / 2 ^ n0 * p u) ≤ 18 / 2 ^ n0 * ∑ u ∈ Finset.range (Fintype.card (Fin M)),
        (u + 1 : ℝ) * p (u + 1) + 2 / 2 ^ n0 * ∑ u ∈ Finset.range (Fintype.card (Fin M)),
          (u : ℝ) * p u := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u _ => ?_
    have := hp0 (u + 1)
    have hN : (0 : ℝ) < 2 ^ n0 := by positivity
    have : 18 * (u : ℝ) / 2 ^ n0 * p (u + 1) ≤ 18 / 2 ^ n0 * ((u + 1) * p (u + 1)) := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN]
      nlinarith
    have e2 : 2 * (u : ℝ) / 2 ^ n0 * p u = 2 / 2 ^ n0 * (u * p u) := by ring
    linarith
  calc ∑ u ∈ Finset.range (Fintype.card (Fin M)), ∑ z, Complex.normSq
        ((pV (W := W) (R := R) Lbl ystar (u + 1)).mulVec (Y.mulVec ψ) z)
      ≤ ∑ u ∈ Finset.range (Fintype.card (Fin M)), (18 * (u : ℝ) / 2 ^ n0 * p (u + 1) +
          2 * u / 2 ^ n0 * p u) := Finset.sum_le_sum fun u _ => ht u
    _ ≤ _ := hb3
    _ ≤ 18 / 2 ^ n0 * Vof Lbl ystar ψ + 2 / 2 ^ n0 * Vof Lbl ystar ψ := by
        gcongr
    _ = 20 / 2 ^ n0 * Vof Lbl ystar ψ := by ring

lemma liftA_pColl (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ)
    (X : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    (liftA (Dr := CDB (Fin M) n0) U).mulVec ((pColl (W := W) (R := R) Lbl ystar).mulVec X) =
      (pColl (W := W) (R := R) Lbl ystar).mulVec ((liftA U).mulVec X) := by
  classical
  funext z
  obtain ⟨a, d⟩ := z
  unfold pColl
  simp only [N49.liftA_apply, Matrix.mulVec_diagonal]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a1 _ => by ring

lemma liftA_piV (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ) (v : ℕ)
    (X : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    (liftA (Dr := CDB (Fin M) n0) U).mulVec ((piV (W := W) (R := R) Lbl ystar v).mulVec X) =
      (piV (W := W) (R := R) Lbl ystar v).mulVec ((liftA U).mulVec X) := by
  funext z
  obtain ⟨a, d⟩ := z
  unfold piV
  simp only [N49.liftA_apply, Matrix.mulVec_diagonal]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a1 _ => by ring

lemma unit_of_mem {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᴴ * U = 1 := by
  simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU

lemma Vof_lift (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (AReg (Fin M) W R n0) ℂ)
    (X : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    Vof Lbl ystar ((liftA (Dr := CDB (Fin M) n0) U).mulVec X) = Vof Lbl ystar X := by
  unfold Vof
  refine Finset.sum_congr rfl fun v _ => ?_
  congr 1
  rw [← liftA_piV, ← vnorm_sq, ← vnorm_sq, iso_of_unitary _ (liftA_unitary' U (unit_of_mem U hU))]

lemma pColl_contr (X : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    vnorm ((pColl (W := W) (R := R) Lbl ystar).mulVec X) ≤ vnorm X := by
  classical
  unfold vnorm
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun z _ => ?_
  unfold pColl
  rw [Matrix.mulVec_diagonal, Complex.normSq_mul]
  split_ifs
  · simp
  · simp [Complex.normSq_nonneg]

lemma chain_step (U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (AReg (Fin M) W R n0) ℂ)
    (ξ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    vnorm ((pColl (W := W) (R := R) Lbl ystar).mulVec
        ((cPhO (some : Fin M → Option (Fin M))).mulVec ((liftA U).mulVec ξ))) ≤
      vnorm ((pColl (W := W) (R := R) Lbl ystar).mulVec ((liftA U).mulVec ξ)) +
        Real.sqrt (20 / 2 ^ n0 * Vof Lbl ystar ((liftA (Dr := CDB (Fin M) n0) U).mulVec ξ)) := by
  have hL := liftA_unitary' (Dr := CDB (Fin M) n0) U (unit_of_mem U hU)
  have hC := cPhO_unitary (M := M) (n0 := n0) (W := W) (R := R)
  set P := pColl (X := Fin M) (W := W) (R := R) (k := n0) Lbl ystar
  set C := cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M))
  set L := liftA (Dr := CDB (Fin M) n0) U
  have hsplit : P.mulVec (C.mulVec (L.mulVec ξ)) =
      fun z => P.mulVec (C.mulVec (L.mulVec (P.mulVec ξ))) z +
        ((P * C * L * (1 - P)).mulVec ξ) z := by
    have : ξ = P.mulVec ξ + (1 - P).mulVec ξ := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    conv_lhs => rw [this]
    rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add]
    funext z
    simp only [Pi.add_apply, Matrix.mulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [hsplit]
  refine le_trans (mink _ _) ?_
  have h1 : vnorm (P.mulVec (C.mulVec (L.mulVec (P.mulVec ξ)))) ≤ vnorm (P.mulVec (L.mulVec ξ)) := by
    refine le_trans (pColl_contr Lbl ystar _) ?_
    rw [iso_of_unitary C hC, iso_of_unitary L hL,
      show P.mulVec (L.mulVec ξ) = L.mulVec (P.mulVec ξ) from (liftA_pColl Lbl ystar U ξ).symm,
      iso_of_unitary L hL]
  have h2 : vnorm ((P * C * L * (1 - P)).mulVec ξ) ≤
      Real.sqrt (20 / 2 ^ n0 * Vof Lbl ystar (L.mulVec ξ)) := by
    rw [Vof_lift Lbl ystar U hU]
    exact Real.sqrt_le_sqrt (step_bound Lbl ystar U hU ξ)
  linarith

variable (A : UAlg (Fin M) W R n0 T)

lemma run_form (m : ℕ) (hm : m < T + 1) :
    ∃ U : Matrix (AReg (Fin M) W R n0) (AReg (Fin M) W R n0) ℂ,
      ∃ ξ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ,
        U ∈ Matrix.unitaryGroup (AReg (Fin M) W R n0) ℂ ∧
        A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
          (fun _ => none) ⟨m, hm⟩ = (liftA U).mulVec ξ := by
  cases m with
  | zero => exact ⟨A.U 0, _, A.hU 0, rfl⟩
  | succ m => exact ⟨A.U ⟨min (m + 1) T, by omega⟩, _, A.hU _, rfl⟩

lemma pColl_X0 :
    (pColl (W := W) (R := R) Lbl ystar).mulVec
      (fun z : AReg (Fin M) W R n0 × CDB (Fin M) n0 =>
        A.φ0 z.1 * ket (fun _ => (none : Option (Fin (2 ^ n0)))) z.2) = 0 := by
  classical
  funext z
  obtain ⟨a, D⟩ := z
  unfold pColl
  rw [Matrix.mulVec_diagonal]
  simp only [Pi.zero_apply, ket]
  by_cases hD : D = fun _ => none
  · subst hD
    have : ¬ HasLblCollision Lbl ystar (fun _ : Fin M => (none : Option (Fin (2 ^ n0)))) := by
      rintro ⟨a, a', _, _, hn, _⟩; exact hn rfl
    rw [if_neg this, zero_mul]
  · rw [if_neg hD, mul_zero, mul_zero]

lemma pColl_run0 :
    (pColl (W := W) (R := R) Lbl ystar).mulVec
      (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
        (fun _ => none) ⟨0, by omega⟩) = 0 := by
  rw [N49.run_zero_eq, ← liftA_pColl, pColl_X0, Matrix.mulVec_zero]

lemma Vof_run0 :
    Vof Lbl ystar (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
        (fun _ => none) ⟨0, by omega⟩) = 0 := by
  rw [N49.run_zero_eq, Vof_lift Lbl ystar _ (A.hU 0)]
  unfold Vof
  refine Finset.sum_eq_zero fun v _ => ?_
  rcases Nat.eq_zero_or_pos v with hv | hv
  · subst hv; simp
  · have : ∀ z : AReg (Fin M) W R n0 × CDB (Fin M) n0,
        ((piV (W := W) (R := R) Lbl ystar v).mulVec (fun z : AReg (Fin M) W R n0 × CDB (Fin M) n0 =>
          A.φ0 z.1 * ket (fun _ => (none : Option (Fin (2 ^ n0)))) z.2)) z = 0 := by
      intro z
      obtain ⟨a, D⟩ := z
      unfold piV
      rw [Matrix.mulVec_diagonal]
      simp only [ket]
      by_cases hD : D = fun _ => none
      · subst hD
        have : lblCount Lbl ystar (fun _ : Fin M => (none : Option (Fin (2 ^ n0)))) = 0 := by
          unfold lblCount; simp
        rw [if_neg (by omega), zero_mul]
      · rw [if_neg hD, mul_zero, mul_zero]
    simp [this]

lemma chain (m : ℕ) (hm : m < T + 1) :
    vnorm ((pColl (W := W) (R := R) Lbl ystar).mulVec
      (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
        (fun _ => none) ⟨m, hm⟩)) ≤
      ∑ j ∈ Finset.range m, (if h : j < T + 1 then Real.sqrt (20 / 2 ^ n0 * Vof Lbl ystar
        (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
          (fun _ => none) ⟨j, h⟩)) else 0) := by
  induction m with
  | zero =>
    rw [pColl_run0]
    simp [vnorm]
  | succ m ih =>
    rw [Finset.sum_range_succ, dif_pos (by omega : m < T + 1)]
    obtain ⟨U, ξ, hU, hrun⟩ := run_form A m (by omega)
    have e : A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
        (fun _ => none) ⟨m + 1, hm⟩ = (liftA (A.U ⟨min (m + 1) T, by omega⟩)).mulVec
          ((cPhO (some : Fin M → Option (Fin M))).mulVec
            (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
              (fun _ => none) ⟨m, by omega⟩)) := rfl
    rw [e, ← liftA_pColl, iso_of_unitary _ (liftA_unitary' _ (unit_of_mem _ (A.hU _))), hrun]
    have hs := chain_step Lbl ystar U hU ξ
    have ih' := ih (by omega)
    rw [hrun] at ih'
    linarith

end chain

/-! ### The compressed-oracle correspondence for phase queries -/

section corr
variable {M T n0 : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
variable (A : UAlg (Fin M) W R n0 T)

/-- The purified run with phase queries to a uniformly random oracle. -/
noncomputable def PsiP (j : Fin (T + 1)) : AReg (Fin M) W R n0 × SDB (Fin M) n0 → ℂ :=
  fun z => N49.cN (M := Fin M) (k := n0) *
    A.run (phOFixed (W := W) (R := R) (k := n0) z.2) () j (z.1, ())

lemma PsiP_zero (h : 0 < T + 1) :
    PsiP A ⟨0, h⟩ = liftA (A.U 0) *ᵥ (fun z => A.φ0 z.1 * N49.cN (M := Fin M) (k := n0)) := by
  funext z
  obtain ⟨a, H⟩ := z
  simp only [PsiP]
  rw [N49.run_zero_eq, N49.liftA_apply, N49.liftA_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a1 _
  simp [ket]
  ring

lemma PsiP_succ (m : ℕ) (h : m + 1 < T + 1) :
    PsiP A ⟨m + 1, h⟩ = liftA (A.U ⟨min (m + 1) T, by omega⟩) *ᵥ
      (N49.phOdiag (W := W) (R := R) *ᵥ PsiP A ⟨m, by omega⟩) := by
  funext z
  obtain ⟨a, H⟩ := z
  unfold PsiP
  dsimp only
  rw [N49.run_succ_eq, N49.liftA_apply, N49.liftA_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a1 _
  have hph : ∀ X : AReg (Fin M) W R n0 × Unit → ℂ,
      ((phOFixed (W := W) (R := R) (k := n0) H) *ᵥ X) (a1, ()) = sgn a1.2.1 (H a1.1) * X (a1, ()) :=
    fun X => Matrix.mulVec_diagonal _ _ _
  have hpd : ∀ X : AReg (Fin M) W R n0 × SDB (Fin M) n0 → ℂ,
      ((N49.phOdiag (W := W) (R := R)) *ᵥ X) (a1, H) = sgn a1.2.1 (H a1.1) * X (a1, H) :=
    fun X => Matrix.mulVec_diagonal _ _ _
  rw [hph, hpd]
  ring

lemma corrP : ∀ (m : ℕ) (hm : m < T + 1),
    A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M))) (fun _ => none)
      ⟨m, hm⟩ = N49.Vgen (W := W) (R := R) N49.colJ *ᵥ PsiP A ⟨m, hm⟩ := by
  intro m
  induction m with
  | zero =>
    intro hm
    rw [N49.run_zero_eq, PsiP_zero, ← N49.liftA_Vgen, N49.init_J]
  | succ m ih =>
    intro hm
    rw [N49.run_succ_eq, ih (by omega), N49.cPhO_J, N49.liftA_Vgen, PsiP_succ A m hm]

lemma PsiP_Jd (j : Fin (T + 1)) (a : AReg (Fin M) W R n0) (H : SDB (Fin M) n0) :
    PsiP A j (a, H) =
      Jd (fun D => (N49.Vgen (W := W) (R := R) N49.colJ *ᵥ PsiP A j) (a, D)) H := by
  unfold Jd
  simp only [N49.Vgen_apply]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have horth := N49.Wgen_orth (M := Fin M) (k := n0) N49.colJ N49.colJ_orth H
  have e : ∀ H' : SDB (Fin M) n0, ∑ D : CDB (Fin M) n0, (∏ r, S n0 (H r) (D r)) *
      ((∏ b, N49.colJ (H' b) (D b)) * PsiP A j (a, H')) =
      PsiP A j (a, H') * ∑ D : CDB (Fin M) n0, star (∏ b, N49.colJ (H b) (D b)) *
        ∏ b, N49.colJ (H' b) (D b) := by
    intro H'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [star_prod]
    have : ∀ b, star (N49.colJ (H b) (D b)) = S n0 (H b) (D b) := fun b => S_star _ _
    simp only [this]
    ring
  simp_rw [e, horth]
  simp

lemma normSq_cN : Complex.normSq (N49.cN (M := Fin M) (k := n0)) =
    (Fintype.card (SDB (Fin M) n0) : ℝ)⁻¹ := by
  unfold N49.cN
  rw [Complex.normSq_ofReal, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

lemma ite_sum' {ι : Type} [Fintype ι] (p : Prop) [Decidable p] (f : ι → ℝ) :
    (if p then ∑ i, f i else 0) = ∑ i, (if p then f i else 0) := by
  split_ifs <;> simp

lemma succ_eq {N : ℕ} (Lbl : Fin M → Fin N) (ystar : Fin N) (out : R → Fin M × Fin M) :
    lblCollSuccess A Lbl ystar out = ∑ a : AReg (Fin M) W R n0,
      (if (out a.2.2.2).1 ≠ (out a.2.2.2).2 ∧ Lbl (out a.2.2.2).1 = ystar ∧
          Lbl (out a.2.2.2).2 = ystar then
        ∑ H : SDB (Fin M) n0, (if H (out a.2.2.2).1 = H (out a.2.2.2).2 then
          Complex.normSq (PsiP A (Fin.last T) (a, H)) else 0) else 0) := by
  unfold lblCollSuccess avg outProb
  have hL : ∀ G : SDB (Fin M) n0,
      ∑ r ∈ Finset.univ.filter (fun r : R => (out r).1 ≠ (out r).2 ∧ Lbl (out r).1 = ystar ∧
        Lbl (out r).2 = ystar ∧ G (out r).1 = G (out r).2),
        ∑ i ∈ Finset.univ.filter (fun i : AReg (Fin M) W R n0 × Unit => i.1.2.2.2 = r),
          Complex.normSq (A.final (phOFixed (W := W) (R := R) G) () i) =
      ∑ a : AReg (Fin M) W R n0, (if (out a.2.2.2).1 ≠ (out a.2.2.2).2 ∧
        Lbl (out a.2.2.2).1 = ystar ∧ Lbl (out a.2.2.2).2 = ystar ∧
          G (out a.2.2.2).1 = G (out a.2.2.2).2 then
        Complex.normSq (A.final (phOFixed (W := W) (R := R) G) () (a, ())) else 0) := by
    intro G
    rw [Finset.sum_filter]
    simp_rw [Finset.sum_filter]
    simp_rw [ite_sum']
    rw [Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_unique]
    simp only [ite_and]
    rw [Finset.sum_eq_single a.2.2.2]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  simp_rw [hL]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hg : (out a.2.2.2).1 ≠ (out a.2.2.2).2 ∧ Lbl (out a.2.2.2).1 = ystar ∧
      Lbl (out a.2.2.2).2 = ystar
  · rw [if_pos hg]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases hw : H (out a.2.2.2).1 = H (out a.2.2.2).2
    · rw [if_pos ⟨hg.1, hg.2.1, hg.2.2, hw⟩, if_pos hw]
      simp only [PsiP, Complex.normSq_mul, normSq_cN]
      rfl
    · rw [if_neg (fun h => hw h.2.2.2), if_neg hw, mul_zero]
  · rw [if_neg hg]
    refine Finset.sum_eq_zero fun H _ => ?_
    rw [if_neg (fun h => hg ⟨h.1, h.2.1, h.2.2.1⟩), mul_zero]

end corr

/-! ### One output pair -/

section perA
variable {M n0 : ℕ}

lemma Jd_add3 (w1 w2 w3 : CDB (Fin M) n0 → ℂ) (H : SDB (Fin M) n0) :
    Jd (fun D => w1 D + w2 D + w3 D) H = Jd w1 H + Jd w2 H + Jd w3 H := by
  unfold Jd
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun D _ => by ring

theorem per_a (x x' : Fin M) (hxx : x ≠ x') (w : CDB (Fin M) n0 → ℂ) :
    ∑ H : SDB (Fin M) n0, (if H x = H x' then Complex.normSq (Jd w H) else 0) ≤
      (Real.sqrt (∑ D, if (D x = D x' ∧ D x ≠ none) then Complex.normSq (w D) else 0) +
        Real.sqrt (((2 : ℝ) ^ n0)⁻¹ *
          ∑ D, if (D x = none ∧ D x' = none) then Complex.normSq (w D) else 0) +
        Real.sqrt (17 / 2 ^ n0 * ∑ D, if (¬(D x = D x' ∧ D x ≠ none) ∧
          ¬(D x = none ∧ D x' = none)) then Complex.normSq (w D) else 0)) ^ 2 := by
  classical
  set wc : CDB (Fin M) n0 → ℂ := fun D => if (D x = D x' ∧ D x ≠ none) then w D else 0 with hwc
  set wb : CDB (Fin M) n0 → ℂ := fun D => if (D x = none ∧ D x' = none) then w D else 0 with hwb
  set wr : CDB (Fin M) n0 → ℂ := fun D => if (¬(D x = D x' ∧ D x ≠ none) ∧
    ¬(D x = none ∧ D x' = none)) then w D else 0 with hwr
  have hw : w = fun D => wc D + wb D + wr D := by
    funext D
    simp only [hwc, hwb, hwr]
    by_cases h1 : D x = D x' ∧ D x ≠ none
    · have h2 : ¬(D x = none ∧ D x' = none) := fun h => h1.2 h.1
      have h3 : D x' ≠ none := by rw [← h1.1]; exact h1.2
      rw [if_pos h1, if_neg h2, if_neg (fun h => h.1 h1)]
      ring
    · by_cases h2 : D x = none ∧ D x' = none
      · simp [h1, h2]
      · simp [h1, h2]
  set uc : SDB (Fin M) n0 → ℂ := fun H => if H x = H x' then Jd wc H else 0
  set ub : SDB (Fin M) n0 → ℂ := fun H => if H x = H x' then Jd wb H else 0
  set ur : SDB (Fin M) n0 → ℂ := fun H => if H x = H x' then Jd wr H else 0
  have hsum : ∑ H : SDB (Fin M) n0, (if H x = H x' then Complex.normSq (Jd w H) else 0) =
      vnorm (fun H => uc H + ub H + ur H) ^ 2 := by
    rw [vnorm_sq]
    refine Finset.sum_congr rfl fun H _ => ?_
    by_cases h : H x = H x'
    · simp only [uc, ub, ur, if_pos h]
      rw [hw, Jd_add3]
    · simp [uc, ub, ur, h]
  rw [hsum]
  have hm1 := mink (fun H => uc H + ub H) ur
  have hm2 := mink uc ub
  beta_reduce at hm1 hm2
  have hcN : vnorm uc ≤ Real.sqrt (∑ D, if (D x = D x' ∧ D x ≠ none) then
      Complex.normSq (w D) else 0) := by
    calc vnorm uc ≤ vnorm (Jd wc) := by
          unfold vnorm
          apply Real.sqrt_le_sqrt
          refine Finset.sum_le_sum fun H _ => ?_
          simp only [uc]
          split_ifs
          · exact le_rfl
          · simp [Complex.normSq_nonneg]
      _ ≤ vnorm wc := by
          unfold vnorm
          exact Real.sqrt_le_sqrt (contr wc)
      _ = _ := by
          unfold vnorm
          congr 1
          refine Finset.sum_congr rfl fun D _ => ?_
          simp only [hwc]
          split_ifs <;> simp
  have hbN : vnorm ub ≤ Real.sqrt (((2 : ℝ) ^ n0)⁻¹ *
      ∑ D, if (D x = none ∧ D x' = none) then Complex.normSq (w D) else 0) := by
    unfold vnorm
    apply Real.sqrt_le_sqrt
    have hp := pair_bound x x' hxx wb ((2 : ℝ) ^ n0)⁻¹ (by positivity)
      (fun o o' => o = none ∧ o' = none) (fun φ hφ => bb_bound φ hφ)
      (fun D hD => by simp only [hwb]; rw [if_neg hD])
    have e1 : ∑ H, Complex.normSq (ub H) =
        ∑ H : SDB (Fin M) n0, (if H x = H x' then Complex.normSq (Jd wb H) else 0) := by
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [ub]
      split_ifs <;> simp
    have e2 : ∑ D, Complex.normSq (wb D) =
        ∑ D, if (D x = none ∧ D x' = none) then Complex.normSq (w D) else 0 := by
      refine Finset.sum_congr rfl fun D _ => ?_
      simp only [hwb]
      split_ifs <;> simp
    rw [e1, ← e2]
    exact hp
  have hrN : vnorm ur ≤ Real.sqrt (17 / 2 ^ n0 * ∑ D, if (¬(D x = D x' ∧ D x ≠ none) ∧
      ¬(D x = none ∧ D x' = none)) then Complex.normSq (w D) else 0) := by
    unfold vnorm
    apply Real.sqrt_le_sqrt
    have hp := pair_bound x x' hxx wr (17 / 2 ^ n0) (by positivity)
      (fun o o' => ¬(o = o' ∧ o ≠ none) ∧ ¬(o = none ∧ o' = none))
      (fun φ hφ => rest_bound φ (hφ none none (by simp)) (fun v => hφ (some v) (some v) (by simp)))
      (fun D hD => by simp only [hwr]; rw [if_neg hD])
    have e1 : ∑ H, Complex.normSq (ur H) =
        ∑ H : SDB (Fin M) n0, (if H x = H x' then Complex.normSq (Jd wr H) else 0) := by
      refine Finset.sum_congr rfl fun H _ => ?_
      simp only [ur]
      split_ifs <;> simp
    have e2 : ∑ D, Complex.normSq (wr D) = ∑ D, if (¬(D x = D x' ∧ D x ≠ none) ∧
        ¬(D x = none ∧ D x' = none)) then Complex.normSq (w D) else 0 := by
      refine Finset.sum_congr rfl fun D _ => ?_
      simp only [hwr]
      split_ifs <;> simp
    rw [e1, ← e2]
    exact hp
  have h0 := vnorm_nn (fun H => uc H + ub H + ur H)
  have htot : vnorm (fun H => uc H + ub H + ur H) ≤
      Real.sqrt (∑ D, if (D x = D x' ∧ D x ≠ none) then Complex.normSq (w D) else 0) +
        Real.sqrt (((2 : ℝ) ^ n0)⁻¹ *
          ∑ D, if (D x = none ∧ D x' = none) then Complex.normSq (w D) else 0) +
        Real.sqrt (17 / 2 ^ n0 * ∑ D, if (¬(D x = D x' ∧ D x ≠ none) ∧
          ¬(D x = none ∧ D x' = none)) then Complex.normSq (w D) else 0) := by
    linarith
  exact pow_le_pow_left₀ h0 htot 2

end perA

/-! ### Assembly helpers -/

lemma vnorm_ofReal {ι : Type} [Fintype ι] (f : ι → ℝ) :
    vnorm (fun i => ((f i : ℝ) : ℂ)) = Real.sqrt (∑ i, f i ^ 2) := by
  unfold vnorm
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.normSq_ofReal]; ring

lemma mink3R {ι : Type} [Fintype ι] (f g h : ι → ℝ) :
    Real.sqrt (∑ i, (f i + g i + h i) ^ 2) ≤
      Real.sqrt (∑ i, f i ^ 2) + Real.sqrt (∑ i, g i ^ 2) + Real.sqrt (∑ i, h i ^ 2) := by
  rw [← vnorm_ofReal, ← vnorm_ofReal, ← vnorm_ofReal, ← vnorm_ofReal]
  have hm1 := mink (fun i => ((f i : ℝ) : ℂ) + ((g i : ℝ) : ℂ)) (fun i => ((h i : ℝ) : ℂ))
  have hm2 := mink (fun i => ((f i : ℝ) : ℂ)) (fun i => ((g i : ℝ) : ℂ))
  beta_reduce at hm1 hm2
  have e : (fun i => (((f i + g i + h i : ℝ)) : ℂ)) =
      fun i => ((f i : ℝ) : ℂ) + ((g i : ℝ) : ℂ) + ((h i : ℝ) : ℂ) := by
    funext i; push_cast; ring
  rw [e]
  linarith

section final
variable {M N n0 T : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R] [DecidableEq R]
variable (Lbl : Fin M → Fin N) (ystar : Fin N) (A : UAlg (Fin M) W R n0 T)

lemma norm_run (m : ℕ) (hm : m < T + 1) :
    vnorm (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
      (fun _ => none) ⟨m, hm⟩) = 1 := by
  induction m with
  | zero =>
    rw [N49.run_zero_eq, iso_of_unitary _ (liftA_unitary' _ (unit_of_mem _ (A.hU 0)))]
    unfold vnorm
    rw [Fintype.sum_prod_type]
    have : ∀ a : AReg (Fin M) W R n0, ∑ D : CDB (Fin M) n0,
        Complex.normSq (A.φ0 a * ket (fun _ => (none : Option (Fin (2 ^ n0)))) D) =
          Complex.normSq (A.φ0 a) := by
      intro a
      simp only [Complex.normSq_mul, ket]
      rw [Finset.sum_eq_single (fun _ => none)]
      · simp
      · intro D _ hD; simp [hD]
      · simp
    simp only [this]
    rw [A.hφ0, Real.sqrt_one]
  | succ m ih =>
    have e : A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
        (fun _ => none) ⟨m + 1, hm⟩ = (liftA (A.U ⟨min (m + 1) T, by omega⟩)).mulVec
          ((cPhO (some : Fin M → Option (Fin M))).mulVec
            (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
              (fun _ => none) ⟨m, by omega⟩)) := rfl
    rw [e, iso_of_unitary _ (liftA_unitary' _ (unit_of_mem _ (A.hU _))),
      iso_of_unitary _ cPhO_unitary, ih]

lemma Vof_ge (ψ : AReg (Fin M) W R n0 × CDB (Fin M) n0 → ℂ) :
    ∑ z, (if 1 ≤ lblCount Lbl ystar z.2 then Complex.normSq (ψ z) else 0) ≤ Vof Lbl ystar ψ := by
  unfold Vof piV
  simp only [Matrix.mulVec_diagonal, Complex.normSq_mul]
  have e : ∀ v : ℕ, ∑ z : AReg (Fin M) W R n0 × CDB (Fin M) n0,
      Complex.normSq (if lblCount Lbl ystar z.2 = v then (1 : ℂ) else 0) * Complex.normSq (ψ z) =
      ∑ z, if lblCount Lbl ystar z.2 = v then Complex.normSq (ψ z) else 0 := by
    intro v
    refine Finset.sum_congr rfl fun z _ => ?_
    split_ifs <;> simp
  simp_rw [e, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [mul_ite, mul_zero]
  rw [Finset.sum_ite_eq (Finset.range (Fintype.card (Fin M) + 1)) (lblCount Lbl ystar z.2)]
  rw [if_pos (Finset.mem_range.mpr (count_le Lbl ystar z.2))]
  split_ifs with h
  · have : (1 : ℝ) ≤ (lblCount Lbl ystar z.2 : ℝ) := by exact_mod_cast h
    nlinarith [Complex.normSq_nonneg (ψ z)]
  · exact mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)

theorem main_sqrt (out : R → Fin M × Fin M) :
    Real.sqrt (lblCollSuccess A Lbl ystar out) ≤
      vnorm ((pColl (W := W) (R := R) Lbl ystar).mulVec
        (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
          (fun _ => none) (Fin.last T))) + Real.sqrt (((2 : ℝ) ^ n0)⁻¹) +
      Real.sqrt (17 / 2 ^ n0 * Vof Lbl ystar
        (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
          (fun _ => none) (Fin.last T))) := by
  classical
  set Φ := A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
    (fun _ => none) (Fin.last T) with hΦ
  have hcorr : N49.Vgen (W := W) (R := R) N49.colJ *ᵥ PsiP A (Fin.last T) = Φ :=
    (corrP A T (by omega)).symm
  have hPsi : ∀ a H, PsiP A (Fin.last T) (a, H) = Jd (fun D => Φ (a, D)) H := by
    intro a H
    rw [PsiP_Jd, hcorr]
  rw [succ_eq]
  set good : AReg (Fin M) W R n0 → Prop := fun a => (out a.2.2.2).1 ≠ (out a.2.2.2).2 ∧
    Lbl (out a.2.2.2).1 = ystar ∧ Lbl (out a.2.2.2).2 = ystar with hgood
  set fc : AReg (Fin M) W R n0 → ℝ := fun a => if good a then Real.sqrt (∑ D,
    if (D (out a.2.2.2).1 = D (out a.2.2.2).2 ∧ D (out a.2.2.2).1 ≠ none) then
      Complex.normSq (Φ (a, D)) else 0) else 0 with hfc
  set fd : AReg (Fin M) W R n0 → ℝ := fun a => if good a then Real.sqrt (((2 : ℝ) ^ n0)⁻¹ *
    ∑ D, if (D (out a.2.2.2).1 = none ∧ D (out a.2.2.2).2 = none) then
      Complex.normSq (Φ (a, D)) else 0) else 0 with hfd
  set fe : AReg (Fin M) W R n0 → ℝ := fun a => if good a then Real.sqrt (17 / 2 ^ n0 *
    ∑ D, if (¬(D (out a.2.2.2).1 = D (out a.2.2.2).2 ∧ D (out a.2.2.2).1 ≠ none) ∧
      ¬(D (out a.2.2.2).1 = none ∧ D (out a.2.2.2).2 = none)) then
        Complex.normSq (Φ (a, D)) else 0) else 0 with hfe
  have hterm : ∀ a : AReg (Fin M) W R n0, (if good a then ∑ H : SDB (Fin M) n0,
      (if H (out a.2.2.2).1 = H (out a.2.2.2).2 then
        Complex.normSq (PsiP A (Fin.last T) (a, H)) else 0) else 0) ≤
      (fc a + fd a + fe a) ^ 2 := by
    intro a
    by_cases hg : good a
    · rw [if_pos hg]
      simp only [hfc, hfd, hfe, if_pos hg]
      simp_rw [hPsi]
      exact per_a _ _ hg.1 (fun D => Φ (a, D))
    · rw [if_neg hg]
      positivity
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hterm a
  refine le_trans (Real.sqrt_le_sqrt hsum) ?_
  refine le_trans (mink3R fc fd fe) ?_
  -- the three pieces
  have hc : ∑ a, fc a ^ 2 ≤ vnorm ((pColl (W := W) (R := R) Lbl ystar).mulVec Φ) ^ 2 := by
    rw [vnorm_sq]
    unfold pColl
    simp only [Matrix.mulVec_diagonal, Complex.normSq_mul]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hfc]
    by_cases hg : good a
    · rw [if_pos hg, Real.sq_sqrt (Finset.sum_nonneg fun D _ => by
        split_ifs <;> simp [Complex.normSq_nonneg])]
      refine Finset.sum_le_sum fun D _ => ?_
      by_cases hcol : D (out a.2.2.2).1 = D (out a.2.2.2).2 ∧ D (out a.2.2.2).1 ≠ none
      · have hcoll : HasLblCollision Lbl ystar D :=
          ⟨_, _, hg.1, hcol.1, hcol.2, hg.2.1, hg.2.2⟩
        rw [if_pos hcol, if_pos hcoll]
        simp
      · rw [if_neg hcol]
        exact mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    · rw [if_neg hg]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact Finset.sum_nonneg fun D _ =>
        mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have hd : ∑ a, fd a ^ 2 ≤ ((2 : ℝ) ^ n0)⁻¹ := by
    have h1 : ∀ a, fd a ^ 2 ≤ ((2 : ℝ) ^ n0)⁻¹ * ∑ D, Complex.normSq (Φ (a, D)) := by
      intro a
      simp only [hfd]
      by_cases hg : good a
      · rw [if_pos hg, Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => by
          split_ifs <;> simp [Complex.normSq_nonneg]))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun D _ => ?_
        split_ifs
        · exact le_rfl
        · exact Complex.normSq_nonneg _
      · rw [if_neg hg]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => Complex.normSq_nonneg _)
    refine le_trans (Finset.sum_le_sum fun a _ => h1 a) ?_
    rw [← Finset.mul_sum, ← Fintype.sum_prod_type']
    have hn := norm_run A T (by omega)
    have hn2 : ∑ z, Complex.normSq (Φ z) = 1 := by
      rw [← vnorm_sq]; rw [hΦ]; exact (by rw [show (Fin.last T) = ⟨T, by omega⟩ from rfl, hn]; norm_num)
    have : ∑ x : AReg (Fin M) W R n0 × CDB (Fin M) n0, Complex.normSq (Φ (x.1, x.2)) = 1 := hn2
    rw [this, mul_one]
  have he : ∑ a, fe a ^ 2 ≤ 17 / 2 ^ n0 * Vof Lbl ystar Φ := by
    have h1 : ∀ a, fe a ^ 2 ≤ 17 / 2 ^ n0 * ∑ D, (if 1 ≤ lblCount Lbl ystar D then
        Complex.normSq (Φ (a, D)) else 0) := by
      intro a
      simp only [hfe]
      by_cases hg : good a
      · rw [if_pos hg, Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => by
          split_ifs <;> simp [Complex.normSq_nonneg]))]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum fun D _ => ?_
        by_cases hr : ¬(D (out a.2.2.2).1 = D (out a.2.2.2).2 ∧ D (out a.2.2.2).1 ≠ none) ∧
            ¬(D (out a.2.2.2).1 = none ∧ D (out a.2.2.2).2 = none)
        · have hcnt : 1 ≤ lblCount Lbl ystar D := by
            unfold lblCount
            apply Finset.card_pos.mpr
            by_cases h1 : D (out a.2.2.2).1 = none
            · have h2 : D (out a.2.2.2).2 ≠ none := fun h2 => hr.2 ⟨h1, h2⟩
              exact ⟨(out a.2.2.2).2, by simp [h2, hg.2.2]⟩
            · exact ⟨(out a.2.2.2).1, by simp [h1, hg.2.1]⟩
          rw [if_pos hr, if_pos hcnt]
        · rw [if_neg hr]
          split_ifs
          · exact Complex.normSq_nonneg _
          · exact le_rfl
      · rw [if_neg hg]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun D _ => by
          split_ifs <;> simp [Complex.normSq_nonneg])
    refine le_trans (Finset.sum_le_sum fun a _ => h1 a) ?_
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have := Vof_ge Lbl ystar Φ
    rw [Fintype.sum_prod_type] at this
    exact this
  have hc' := Real.sqrt_le_sqrt hc
  have hd' := Real.sqrt_le_sqrt hd
  have he' := Real.sqrt_le_sqrt he
  rw [Real.sqrt_sq (vnorm_nn _)] at hc'
  linarith

end final

end L56

theorem solution {M N n0 T : ℕ} {W R : Type} [Fintype W] [DecidableEq W] [Fintype R]
    [DecidableEq R] (Lbl : Fin M → Fin N) (ystar : Fin N) (A : UAlg (Fin M) W R n0 T)
    (out : R → Fin M × Fin M) :
    lblCollSuccess A Lbl ystar out ≤
      (Real.sqrt (20 * (T : ℝ) ^ 2 * avgLoad A Lbl ystar / 2 ^ n0) +
        Real.sqrt (2 / 2 ^ n0)) ^ 2 := by
  have hm := L56.main_sqrt Lbl ystar A out
  have hch : vnorm ((pColl (W := W) (R := R) Lbl ystar).mulVec
      (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
        (fun _ => none) (Fin.last T))) ≤
      ∑ j ∈ Finset.range T, (if h : j < T + 1 then Real.sqrt (20 / 2 ^ n0 * L56.Vof Lbl ystar
        (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
          (fun _ => none) ⟨j, h⟩)) else 0) :=
    L56.chain Lbl ystar A T (by omega)
  set g : ℕ → ℝ := fun j => if h : j < T + 1 then L56.Vof Lbl ystar
    (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
      (fun _ => none) ⟨j, h⟩) else 0 with hg
  have hg0 : g 0 = 0 := by
    simp only [hg, dif_pos (show 0 < T + 1 by omega)]
    exact L56.Vof_run0 Lbl ystar A
  have hgnn : ∀ j, 0 ≤ g j := by
    intro j
    simp only [hg]
    split_ifs
    · unfold L56.Vof
      exact Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _)
        (Finset.sum_nonneg fun z _ => Complex.normSq_nonneg _)
    · exact le_rfl
  have hchg : ∑ j ∈ Finset.range T, (if h : j < T + 1 then Real.sqrt (20 / 2 ^ n0 * L56.Vof Lbl ystar
        (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
          (fun _ => none) ⟨j, h⟩)) else 0) =
      ∑ j ∈ Finset.range T, Real.sqrt (20 / 2 ^ n0) * Real.sqrt (g j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < T + 1 := by have := Finset.mem_range.mp hj; omega
    simp only [hg, dif_pos hj']
    rw [Real.sqrt_mul (by positivity)]
  have hgT : g T = L56.Vof Lbl ystar
      (A.run (cPhO (W := W) (R := R) (k := n0) (some : Fin M → Option (Fin M)))
        (fun _ => none) (Fin.last T)) := by
    simp only [hg, dif_pos (show T < T + 1 by omega)]
    rfl
  have havg : avgLoad A Lbl ystar = (T : ℝ)⁻¹ * ∑ j ∈ Finset.range T, g (j + 1) := by
    unfold avgLoad
    congr 1
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.one_ne_zero, Nat.le_zero, if_false, zero_add, Fin.val_succ,
      le_add_iff_nonneg_left, zero_le, if_true]
    rw [← Fin.sum_univ_eq_sum_range (fun j => g (j + 1)) T]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg, dif_pos (show i.val + 1 < T + 1 by omega)]
    rfl
  -- the Cauchy-Schwarz step
  set Sg := ∑ j ∈ Finset.range T, g (j + 1) with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun j _ => hgnn _
  have hcs : ∑ j ∈ Finset.range T, Real.sqrt (g (j + 1)) ≤ Real.sqrt (T * Sg) := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range T) (f := fun j => Real.sqrt (g (j + 1)))
    simp only [Finset.card_range] at h
    have e : ∑ j ∈ Finset.range T, Real.sqrt (g (j + 1)) ^ 2 = Sg := by
      rw [hSg]; exact Finset.sum_congr rfl fun j _ => Real.sq_sqrt (hgnn _)
    rw [e] at h
    exact Real.le_sqrt_of_sq_le h
  have hshift : ∑ j ∈ Finset.range T, Real.sqrt (g j) + Real.sqrt (g T) =
      ∑ j ∈ Finset.range T, Real.sqrt (g (j + 1)) := by
    rw [← Finset.sum_range_succ (fun j => Real.sqrt (g j)) T, Finset.sum_range_succ', hg0,
      Real.sqrt_zero, add_zero]
  have h17 : Real.sqrt (17 / 2 ^ n0 * g T) ≤ Real.sqrt (20 / 2 ^ n0) * Real.sqrt (g T) := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    have := hgnn T
    have hN : (0 : ℝ) < 2 ^ n0 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hN]
    nlinarith
  have hTV : 20 * (T : ℝ) ^ 2 * avgLoad A Lbl ystar / 2 ^ n0 = 20 / 2 ^ n0 * (T * Sg) := by
    rw [havg]
    rcases Nat.eq_zero_or_pos T with hT | hT
    · subst hT; simp
    · have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
      field_simp
  have hmain : Real.sqrt (lblCollSuccess A Lbl ystar out) ≤
      Real.sqrt (20 * (T : ℝ) ^ 2 * avgLoad A Lbl ystar / 2 ^ n0) + Real.sqrt (2 / 2 ^ n0) := by
    rw [hTV, Real.sqrt_mul (by positivity)]
    rw [← hgT] at hm
    have h2 : Real.sqrt (((2 : ℝ) ^ n0)⁻¹) ≤ Real.sqrt (2 / 2 ^ n0) := by
      apply Real.sqrt_le_sqrt
      rw [inv_eq_one_div]
      have hN : (0 : ℝ) < 2 ^ n0 := by positivity
      rw [div_le_div_iff_of_pos_right hN]
      norm_num
    have hr0 : 0 ≤ Real.sqrt (20 / 2 ^ n0) := Real.sqrt_nonneg _
    have hsum2 : Real.sqrt (20 / 2 ^ n0) * ∑ j ∈ Finset.range T, Real.sqrt (g j) +
        Real.sqrt (20 / 2 ^ n0) * Real.sqrt (g T) ≤
        Real.sqrt (20 / 2 ^ n0) * Real.sqrt (T * Sg) := by
      rw [← mul_add, hshift]
      exact mul_le_mul_of_nonneg_left hcs hr0
    rw [hchg, ← Finset.mul_sum] at hch
    linarith
  by_cases hp : 0 ≤ lblCollSuccess A Lbl ystar out
  · calc lblCollSuccess A Lbl ystar out = Real.sqrt (lblCollSuccess A Lbl ystar out) ^ 2 :=
          (Real.sq_sqrt hp).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hmain 2
  · push_neg at hp
    exact le_trans hp.le (sq_nonneg _)
