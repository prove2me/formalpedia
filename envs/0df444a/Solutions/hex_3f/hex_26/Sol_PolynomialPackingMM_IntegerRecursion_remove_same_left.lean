-- Prove2me | solution 1 for PolynomialPackingMM.IntegerRecursion.remove_same_left
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:15:01.472774+00:00
-- url     : https://prove2.me/submissions/a3d9c327-2576-4041-8001-e822eb6bda7e

import Definitions.hex_0d.hex_7e.Def_PolynomialPackingMM_IntegerRecursion_PackingOperations

open PolynomialPackingMM.IntegerRecursion
open scoped BigOperators

namespace P2M_3f26d82f

open PolynomialPackingMM.IntegerRecursion Polynomial

/-! ## Order of Laurent polynomials -/

/-- all coefficients below `d` vanish -/
def OrdGe (x : Laurent) (d : ℤ) : Prop := ∀ k : ℤ, k < d → x.coeff k = 0

lemma OrdGe.add {x y : Laurent} {d : ℤ} (hx : OrdGe x d) (hy : OrdGe y d) :
    OrdGe (x + y) d := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx k hk, hy k hk, add_zero]

lemma OrdGe.neg {x : Laurent} {d : ℤ} (hx : OrdGe x d) : OrdGe (-x) d := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hx k hk, neg_zero]

lemma OrdGe.sub {x y : Laurent} {d : ℤ} (hx : OrdGe x d) (hy : OrdGe y d) :
    OrdGe (x - y) d := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma OrdGe.zero (d : ℤ) : OrdGe 0 d := by
  intro k _; rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

lemma OrdGe.mono {x : Laurent} {d d' : ℤ} (hx : OrdGe x d) (h : d' ≤ d) : OrdGe x d' :=
  fun k hk => hx k (lt_of_lt_of_le hk h)

lemma OrdGe.sum {ι : Type*} (s : Finset ι) (f : ι → Laurent) (d : ℤ)
    (h : ∀ i ∈ s, OrdGe (f i) d) : OrdGe (∑ i ∈ s, f i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using OrdGe.zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma OrdGe.mul {x y : Laurent} {a b : ℤ} (hx : OrdGe x a) (hy : OrdGe y b) :
    OrdGe (x * y) (a + b) := by
  classical
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul]
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro m₁ hm₁
  apply Finset.sum_eq_zero
  intro m₂ hm₂
  rw [Finsupp.mem_support_iff] at hm₁ hm₂
  have h1 : a ≤ m₁ := by
    by_contra hc; exact hm₁ (hx m₁ (by omega))
  have h2 : b ≤ m₂ := by
    by_contra hc; exact hm₂ (hy m₂ (by omega))
  dsimp only
  rw [if_neg (by omega)]

lemma ordGe_single (n : ℤ) (c : ℚ) : OrdGe (AddMonoidAlgebra.single n c) n := by
  intro k hk
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_neg (by omega)]

lemma OrdGe.prod {ι : Type*} (s : Finset ι) (f : ι → Laurent) (d : ℤ)
    (h : ∀ i ∈ s, OrdGe (f i) d) : OrdGe (∏ i ∈ s, f i) (s.card * d) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ordGe_single 0 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have := (h a (Finset.mem_insert_self a s)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))
    have e : ((s.card + 1 : ℕ) : ℤ) * d = d + s.card * d := by push_cast; ring
    rw [e]; exact this

lemma rat_eq (q : ℚ) : rationalLaurent q = algebraMap ℚ Laurent q := rfl

lemma ordGe_rat (q : ℚ) : OrdGe (rationalLaurent q) 0 := ordGe_single 0 q

lemma ordGe_algebraMap (q : ℚ) : OrdGe (algebraMap ℚ Laurent q) 0 := ordGe_single 0 q

lemma ordGe_one : OrdGe (1 : Laurent) 0 := ordGe_single 0 1

lemma OrdGe.pow {x : Laurent} (hx : OrdGe x 0) (n : ℕ) : OrdGe (x ^ n) 0 := by
  induction n with
  | zero => rw [pow_zero]; exact ordGe_one
  | succ n ih =>
    rw [pow_succ]
    simpa using ih.mul hx

lemma positiveError_iff (x : Laurent) : PositiveError x ↔ OrdGe x 1 := by
  constructor
  · intro h k hk; exact h k (by omega)
  · intro h k hk; exact h k (by omega)

/-! ## The substitution `ε ↦ ε^w` -/

/-- the ring endomorphism `ε ↦ ε^w` -/
noncomputable def σw (w : ℕ) : Laurent →+* Laurent :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (AddMonoidHom.mulLeft (w : ℤ))

lemma σw_rat (w : ℕ) (q : ℚ) : σw w (rationalLaurent q) = rationalLaurent q := by
  unfold σw rationalLaurent
  rw [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  simp only [AddMonoidHom.coe_mulLeft, mul_zero]

lemma σw_ordGe (w : ℕ) (hw : 1 ≤ w) (x : Laurent) (hx : PositiveError x) :
    OrdGe (σw w x) w := by
  intro k hk
  have hinj : Function.Injective (AddMonoidHom.mulLeft (w : ℤ)) := by
    intro a b hab
    simp only [AddMonoidHom.coe_mulLeft] at hab
    exact mul_left_cancel₀ (by positivity) hab
  have e : (σw w x).coeff = Finsupp.mapDomain (AddMonoidHom.mulLeft (w : ℤ)) x.coeff := rfl
  rw [e]
  by_cases hk' : ∃ n, (AddMonoidHom.mulLeft (w : ℤ)) n = k
  · obtain ⟨n, rfl⟩ := hk'
    rw [Finsupp.mapDomain_apply hinj]
    apply hx
    simp only [AddMonoidHom.coe_mulLeft] at hk
    by_contra hc
    push Not at hc
    have : (w : ℤ) * 1 ≤ (w : ℤ) * n := by
      apply mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  · rw [Finsupp.mapDomain_of_notMem_range]
    rintro ⟨n, hn⟩
    exact hk' ⟨n, hn⟩

/-! ## Lagrange interpolation -/

/-- Lagrange basis on the nodes `0, …, N-1` -/
noncomputable def lag (N k : ℕ) : ℚ[X] :=
  Lagrange.basis (Finset.range N) (fun n : ℕ => (n : ℚ)) k

lemma lag_inj (N : ℕ) : Set.InjOn (fun n : ℕ => (n : ℚ)) (Finset.range N : Set ℕ) := by
  intro a _ b _ hab
  exact Nat.cast_injective hab

lemma natDegree_lag (N k : ℕ) (hk : k < N) : (lag N k).natDegree = N - 1 := by
  unfold lag
  rw [Lagrange.natDegree_basis (lag_inj N) (Finset.mem_range.mpr hk), Finset.card_range]

lemma eval_lag (N k n : ℕ) (hk : k < N) (hn : n < N) :
    (lag N k).eval (n : ℚ) = if n = k then 1 else 0 := by
  unfold lag
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self (lag_inj N) (Finset.mem_range.mpr hk)
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_range.mpr hn)

lemma interp {R : Type*} [CommRing R] [Algebra ℚ R] (N : ℕ) (h : R[X]) (hN : h.natDegree < N)
    (ξ₀ : R) :
    ∑ k ∈ Finset.range N, aeval ξ₀ (lag N k) * h.eval (k : R) = h.eval ξ₀ := by
  have hX : ∀ m < N, (X ^ m : ℚ[X]) = ∑ k ∈ Finset.range N, C ((k : ℚ) ^ m) * lag N k := by
    intro m hm
    have := Lagrange.eq_interpolate (s := Finset.range N) (v := fun n : ℕ => (n : ℚ))
      (f := X ^ m) (lag_inj N) (by
        rw [degree_X_pow, Finset.card_range]; exact_mod_cast hm)
    rw [this, Lagrange.interpolate_apply]
    simp [lag]
  have hξ : ∀ m < N, ξ₀ ^ m = ∑ k ∈ Finset.range N, (k : R) ^ m * aeval ξ₀ (lag N k) := by
    intro m hm
    have := congrArg (aeval ξ₀) (hX m hm)
    simpa [map_sum] using this
  rw [eval_eq_sum_range' hN]
  simp_rw [eval_eq_sum_range' hN]
  calc ∑ k ∈ Finset.range N, aeval ξ₀ (lag N k) * ∑ m ∈ Finset.range N, h.coeff m * (k : R) ^ m
      = ∑ m ∈ Finset.range N, h.coeff m *
          ∑ k ∈ Finset.range N, (k : R) ^ m * aeval ξ₀ (lag N k) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro k _; ring
    _ = ∑ m ∈ Finset.range N, h.coeff m * ξ₀ ^ m := by
        apply Finset.sum_congr rfl; intro m hm; rw [hξ m (Finset.mem_range.mp hm)]

/-! ## The `ε`-Lagrange basis -/

noncomputable def εL : Laurent := AddMonoidAlgebra.single 1 1

noncomputable def εinv : Laurent := AddMonoidAlgebra.single (-1) 1

lemma εinv_mul_εL : εinv * εL = 1 := by
  rw [εinv, εL, AddMonoidAlgebra.single_mul_single]
  norm_num

/-- node `i + ε j` -/
noncomputable def node (i j : ℕ) : Laurent := rationalLaurent i + εL * rationalLaurent j

/-- Lagrange basis polynomial (in `ξ`) for the nodes `i + ε j'`, `j' < w`, at `j` -/
noncomputable def Lpoly (w i j : ℕ) : Laurent[X] :=
  ∏ j' ∈ (Finset.range w).erase j,
    (C (εinv * rationalLaurent (1 / ((j : ℚ) - j'))) * (X - C (node i j')))

lemma natDegree_Lpoly (w i j : ℕ) (hj : j < w) : (Lpoly w i j).natDegree ≤ w - 1 := by
  unfold Lpoly
  refine (natDegree_prod_le _ _).trans ?_
  have : ∀ j' ∈ (Finset.range w).erase j,
      (C (εinv * rationalLaurent (1 / ((j : ℚ) - j'))) * (X - C (node i j'))).natDegree ≤ 1 := by
    intro j' _
    exact (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le _)
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_range.mpr hj),
    Finset.card_range]

lemma rat_sub (a b : ℚ) : rationalLaurent a - rationalLaurent b = rationalLaurent (a - b) := by
  simp only [rat_eq, map_sub]

lemma rat_mul (a b : ℚ) : rationalLaurent a * rationalLaurent b = rationalLaurent (a * b) := by
  simp only [rat_eq, map_mul]

lemma eval_Lpoly (w i j j₀ : ℕ) (hj : j < w) (hj₀ : j₀ < w) :
    (Lpoly w i j).eval (node i j₀) = if j₀ = j then 1 else 0 := by
  unfold Lpoly
  rw [eval_prod]
  split_ifs with h
  · subst h
    apply Finset.prod_eq_one
    intro j' hj'
    have hne : (j₀ : ℚ) - j' ≠ 0 := by
      have := Finset.ne_of_mem_erase hj'
      intro hc; apply this; exact_mod_cast (sub_eq_zero.mp hc).symm
    rw [eval_mul, eval_C, eval_sub, eval_X, eval_C, node, node]
    calc εinv * rationalLaurent (1 / ((j₀ : ℚ) - j')) *
          (rationalLaurent i + εL * rationalLaurent j₀ - (rationalLaurent i + εL * rationalLaurent j'))
        = (εinv * εL) * (rationalLaurent (1 / ((j₀ : ℚ) - j')) *
            (rationalLaurent j₀ - rationalLaurent j')) := by ring
      _ = 1 := by
        rw [εinv_mul_εL, rat_sub, rat_mul, one_div, inv_mul_cancel₀ hne, one_mul]
        rfl
  · apply Finset.prod_eq_zero (i := j₀)
    · exact Finset.mem_erase.mpr ⟨h, Finset.mem_range.mpr hj₀⟩
    · simp only [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]

lemma ordGe_εL : OrdGe εL 1 := ordGe_single 1 1

lemma ordGe_node (i j : ℕ) : OrdGe (node i j) 0 := by
  unfold node
  exact (ordGe_rat _).add ((ordGe_εL.mul (ordGe_rat _)).mono (by norm_num))

lemma ordGe_eval_Lpoly (w i j : ℕ) (x : Laurent) (hx : OrdGe x 0) (hj : j < w) :
    OrdGe ((Lpoly w i j).eval x) (-((w : ℤ) - 1)) := by
  unfold Lpoly
  rw [eval_prod]
  have := OrdGe.prod ((Finset.range w).erase j)
    (fun j' => eval x (C (εinv * rationalLaurent (1 / ((j : ℚ) - j'))) * (X - C (node i j'))))
    (-1) (fun j' _ => by
    simp only [eval_mul, eval_C, eval_sub, eval_X]
    have h1 : OrdGe (εinv * rationalLaurent (1 / ((j : ℚ) - j'))) (-1 + 0) :=
      (ordGe_single (-1) 1).mul (ordGe_rat _)
    have h2 : OrdGe (x - node i j') 0 := hx.sub (ordGe_node i j')
    simpa using h1.mul h2)
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hj), Finset.card_range] at this
  have e : ((w - 1 : ℕ) : ℤ) * (-1) = -((w : ℤ) - 1) := by
    have : 1 ≤ w := by omega
    push_cast [Nat.cast_sub this]; ring
  rw [e] at this
  exact this

lemma ordGe_pow_sub (c y : Laurent) (hc : OrdGe c 0) (hy : OrdGe y 1) (n : ℕ) :
    OrdGe ((c + y) ^ n - c ^ n) 1 := by
  induction n with
  | zero => simpa using OrdGe.zero 1
  | succ n ih =>
    have e : (c + y) ^ (n + 1) - c ^ (n + 1) = (c + y) * ((c + y) ^ n - c ^ n) + y * c ^ n := by
      ring
    rw [e]
    have h1 : OrdGe ((c + y) * ((c + y) ^ n - c ^ n)) (0 + 1) :=
      (hc.add (hy.mono (by norm_num))).mul ih
    have h2 : OrdGe (y * c ^ n) (1 + 0) := hy.mul (hc.pow n)
    simp only [zero_add, add_zero] at h1 h2
    exact h1.add h2

lemma ordGe_aeval (p : ℚ[X]) (x : Laurent) (hx : OrdGe x 0) : OrdGe (aeval x p) 0 := by
  rw [aeval_eq_sum_range]
  apply OrdGe.sum
  intro m _
  rw [Algebra.smul_def]
  simpa using (ordGe_algebraMap _).mul (hx.pow m)

lemma ordGe_aeval_sub (p : ℚ[X]) (c y : Laurent) (hc : OrdGe c 0) (hy : OrdGe y 1) :
    OrdGe (aeval (c + y) p - aeval c p) 1 := by
  rw [aeval_eq_sum_range, aeval_eq_sum_range, ← Finset.sum_sub_distrib]
  apply OrdGe.sum
  intro m _
  rw [← smul_sub, Algebra.smul_def]
  simpa using (ordGe_algebraMap _).mul (ordGe_pow_sub c y hc hy m)

/-- `ℓ_j(i + ε m) = δ_{ij} + O(ε)` -/
lemma theta_spec (w i j m : ℕ) (hi : i < w) (hj : j < w) :
    OrdGe (aeval (node i m) (lag w j) - rationalLaurent (if i = j then 1 else 0)) 1 := by
  have h := ordGe_aeval_sub (lag w j) (rationalLaurent i) (εL * rationalLaurent m) (ordGe_rat _)
    (by simpa using ordGe_εL.mul (ordGe_rat m))
  have e : aeval (rationalLaurent (i : ℚ)) (lag w j) = rationalLaurent (if i = j then 1 else 0) := by
    rw [rat_eq, aeval_algebraMap_apply_eq_algebraMap_eval, eval_lag w j i hj hi]
    rfl
  rw [e] at h
  exact h

lemma ordGe_theta (w i j m : ℕ) : OrdGe (aeval (node i m) (lag w j)) 0 :=
  ordGe_aeval _ _ (ordGe_node i m)

end P2M_3f26d82f

namespace P2M_3f26d82f

open PolynomialPackingMM.IntegerRecursion Polynomial

/-! ## Keys -/

def red (r : ℕ) (k : Key) : Key := (k.1, k.2.1, k.2.2 % r)
def blk (r : ℕ) (k : Key) : ℕ := k.2.2 / r
def lift (r m : ℕ) (k : Key) : Key := (k.1, k.2.1, m * r + k.2.2)

lemma mem_coefficientKeys {n : ℕ} (I : Finset (Exponent n)) (p q : ℕ) (k : Key) :
    k ∈ coefficientKeys I p q ↔ (∃ e ∈ I, List.ofFn e = k.1) ∧ k.2.1 < p ∧ k.2.2 < q := by
  obtain ⟨k1, k2, k3⟩ := k
  unfold coefficientKeys
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨e, i, j, ⟨⟨he, hi⟩, hj⟩, h1, h2, h3⟩
    subst h1 h2 h3
    exact ⟨⟨e, he, rfl⟩, hi, hj⟩
  · rintro ⟨⟨e, he, h1⟩, hi, hj⟩
    exact ⟨e, k2, k3, ⟨⟨he, hi⟩, hj⟩, h1, rfl, rfl⟩

lemma red_mem {n : ℕ} (I : Finset (Exponent n)) (p N r : ℕ) (hr : 0 < r) (k : Key)
    (hk : k ∈ coefficientKeys I p (N * r)) : red r k ∈ coefficientKeys I p r := by
  rw [mem_coefficientKeys] at hk ⊢
  exact ⟨hk.1, hk.2.1, Nat.mod_lt _ hr⟩

lemma blk_lt {n : ℕ} (I : Finset (Exponent n)) (p N r : ℕ) (k : Key)
    (hk : k ∈ coefficientKeys I p (N * r)) : blk r k < N := by
  rw [mem_coefficientKeys] at hk
  unfold blk
  exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hk.2.2)

lemma lift_mem {n : ℕ} (I : Finset (Exponent n)) (p N r m : ℕ) (k : Key) (hm : m < N)
    (hk : k ∈ coefficientKeys I p r) : lift r m k ∈ coefficientKeys I p (N * r) := by
  rw [mem_coefficientKeys] at hk ⊢
  refine ⟨hk.1, hk.2.1, ?_⟩
  show m * r + k.2.2 < N * r
  have h1 := hk.2.2
  have h2 : (m + 1) * r ≤ N * r := Nat.mul_le_mul_right _ hm
  nlinarith

lemma red_lift (r m : ℕ) (k : Key) (hk : k.2.2 < r) : red r (lift r m k) = k := by
  obtain ⟨a, b, c⟩ := k
  simp only [red, lift] at *
  rw [Nat.mul_add_mod_of_lt hk]

lemma blk_lift (r m : ℕ) (k : Key) (hk : k.2.2 < r) : blk r (lift r m k) = m := by
  obtain ⟨a, b, c⟩ := k
  simp only [blk, lift] at *
  have hr : 0 < r := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hk, zero_add]

lemma lift_red (r : ℕ) (k : Key) : lift r (blk r k) (red r k) = k := by
  obtain ⟨a, b, c⟩ := k
  simp only [blk, lift, red]
  rw [Nat.mul_comm, Nat.div_add_mod]

lemma sum_keys_split {M : Type*} [AddCommMonoid M] {n : ℕ} (I : Finset (Exponent n)) (p N r : ℕ)
    (hr : 0 < r) (G : Key → M) :
    ∑ k ∈ coefficientKeys I p (N * r), G k =
      ∑ m ∈ Finset.range N, ∑ k ∈ coefficientKeys I p r, G (lift r m k) := by
  rw [← Finset.sum_product']
  apply Finset.sum_nbij' (fun k => (blk r k, red r k)) (fun x => lift r x.1 x.2)
  · intro k hk
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨blk_lt I p N r k hk, red_mem I p N r hr k hk⟩
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    exact lift_mem I p N r x.1 x.2 hx.1 hx.2
  · intro k _
    exact lift_red r k
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have h2 : x.2.2.2 < r := ((mem_coefficientKeys I p r x.2).mp hx.2).2.2
    exact Prod.ext (blk_lift r x.1 x.2 h2) (red_lift r x.1 x.2 h2)
  · intro k _
    simp only [lift_red]

lemma lc_split (r : ℕ) (o a b : Key) :
    localCoefficient o a b =
      if blk r o = blk r b then localCoefficient (red r o) a (red r b) else 0 := by
  obtain ⟨o1, o2, o3⟩ := o
  obtain ⟨b1, b2, b3⟩ := b
  unfold localCoefficient blk red
  simp only
  have key : o3 = b3 ↔ (o3 / r = b3 / r ∧ o3 % r = b3 % r) := by
    constructor
    · intro h; rw [h]; exact ⟨rfl, rfl⟩
    · rintro ⟨h1, h2⟩; rw [← Nat.div_add_mod o3 r, ← Nat.div_add_mod b3 r, h1, h2]
  by_cases h1 : o3 / r = b3 / r
  · rw [if_pos h1]
    have : o3 = b3 ↔ o3 % r = b3 % r := by rw [key]; simp [h1]
    simp only [this]
  · rw [if_neg h1]
    have : ¬ o3 = b3 := fun h => h1 (key.mp h).1
    simp [this]

/-! ## Extension of functions on indices -/

noncomputable def extO {T : Tasks} {M : Type*} [Zero M] (f : OutputIndex T → M) (i : ℕ) (k : Key) :
    M :=
  if h : i < T.length then
    (if hk : k ∈ (T.get ⟨i, h⟩).outputKeys then f ⟨⟨i, h⟩, ⟨k, hk⟩⟩ else 0) else 0

lemma extO_apply {T : Tasks} {M : Type*} [Zero M] (f : OutputIndex T → M) (o : OutputIndex T) :
    extO f o.1.val o.2.val = f o := by
  unfold extO
  rw [dif_pos o.1.isLt, dif_pos o.2.property]

noncomputable def extR {T : Tasks} {M : Type*} [Zero M] (f : RightIndex T → M) (i : ℕ) (k : Key) :
    M :=
  if h : i < T.length then
    (if hk : k ∈ (T.get ⟨i, h⟩).rightKeys then f ⟨⟨i, h⟩, ⟨k, hk⟩⟩ else 0) else 0

lemma extR_apply {T : Tasks} {M : Type*} [Zero M] (f : RightIndex T → M) (y : RightIndex T) :
    extR f y.1.val y.2.val = f y := by
  unfold extR
  rw [dif_pos y.1.isLt, dif_pos y.2.property]

/-! ## Sums over indices -/

lemma sum_out' {T : Tasks} {M : Type*} [AddCommMonoid M] (G : ℕ → Key → M) :
    ∑ c : OutputIndex T, G c.1.val c.2.val =
      ∑ i : Fin T.length, ∑ k ∈ (T.get i).outputKeys, G i.val k := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort ((T.get i).outputKeys) (fun k => G i.val k)

lemma sum_right' {T : Tasks} {M : Type*} [AddCommMonoid M] (G : ℕ → Key → M) :
    ∑ c : RightIndex T, G c.1.val c.2.val =
      ∑ i : Fin T.length, ∑ k ∈ (T.get i).rightKeys, G i.val k := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort ((T.get i).rightKeys) (fun k => G i.val k)

lemma sum_left' {T : Tasks} {M : Type*} [AddCommMonoid M] (G : ℕ → Key → M) :
    ∑ c : LeftIndex T, G c.1.val c.2.val =
      ∑ i : Fin T.length, ∑ k ∈ (T.get i).leftKeys, G i.val k := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_coe_sort ((T.get i).leftKeys) (fun k => G i.val k)

lemma get_copies (n : ℕ) (P : SelectedProduct) (i : Fin (copies n P).length) :
    (copies n P).get i = P :=
  List.eq_of_mem_replicate (List.get_mem _ _)

lemma length_copies (n : ℕ) (P : SelectedProduct) : (copies n P).length = n := by
  unfold copies; simp

lemma sum_out_rep (n : ℕ) (P : SelectedProduct) {M : Type*} [AddCommMonoid M]
    (G : ℕ → Key → M) :
    ∑ c : OutputIndex (copies n P), G c.1.val c.2.val =
      ∑ t ∈ Finset.range n, ∑ k ∈ P.outputKeys, G t k := by
  rw [sum_out']
  simp only [get_copies]
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ k ∈ P.outputKeys, G t k), length_copies]

lemma sum_right_rep (n : ℕ) (P : SelectedProduct) {M : Type*} [AddCommMonoid M]
    (G : ℕ → Key → M) :
    ∑ c : RightIndex (copies n P), G c.1.val c.2.val =
      ∑ t ∈ Finset.range n, ∑ k ∈ P.rightKeys, G t k := by
  rw [sum_right']
  simp only [get_copies]
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ k ∈ P.rightKeys, G t k), length_copies]

lemma sum_left_rep (n : ℕ) (P : SelectedProduct) {M : Type*} [AddCommMonoid M]
    (G : ℕ → Key → M) :
    ∑ c : LeftIndex (copies n P), G c.1.val c.2.val =
      ∑ t ∈ Finset.range n, ∑ k ∈ P.leftKeys, G t k := by
  rw [sum_left']
  simp only [get_copies]
  rw [Fin.sum_univ_eq_sum_range (fun t => ∑ k ∈ P.leftKeys, G t k), length_copies]

lemma sum_diag_rep (n : ℕ) (P : SelectedProduct) {M : Type*} [AddCommMonoid M]
    (g : ℕ → Key → Key → M) :
    ∑ c : OutputIndex (copies n P), ∑ y : RightIndex (copies n P),
      (if c.1.val = y.1.val then g c.1.val c.2.val y.2.val else 0) =
    ∑ t ∈ Finset.range n, ∑ ck ∈ P.outputKeys, ∑ yk ∈ P.rightKeys, g t ck yk := by
  rw [Finset.sum_congr rfl (fun (c : OutputIndex (copies n P)) _ =>
    sum_right_rep n P (fun t' yk => if c.1.val = t' then g c.1.val c.2.val yk else 0))]
  refine (sum_out_rep n P (fun t ck => ∑ t' ∈ Finset.range n, ∑ yk ∈ P.rightKeys,
    if t = t' then g t ck yk else 0)).trans ?_
  apply Finset.sum_congr rfl; intro t ht; apply Finset.sum_congr rfl; intro ck _
  rw [Finset.sum_eq_single t]
  · simp
  · intro t' _ h; apply Finset.sum_eq_zero; intro yk _; rw [if_neg (Ne.symm h)]
  · intro h; exact absurd ht h

lemma tgt_eq (T : Tasks) (o : OutputIndex T) (a : LeftIndex T) (b : RightIndex T) :
    targetCoefficient T o a b =
      if o.1.val = a.1.val ∧ o.1.val = b.1.val then
        localCoefficient o.2.val a.2.val b.2.val else 0 := by
  unfold targetCoefficient
  simp only [Fin.ext_iff]

lemma slt_eq (T : Tasks) (o : OutputIndex T) (a : Key) (b : RightIndex T) :
    sameLeftTarget T o a b =
      if o.1.val = b.1.val ∧ a ∈ (T.get o.1).leftKeys then
        localCoefficient o.2.val a b.2.val else 0 := by
  unfold sameLeftTarget
  rw [Fintype.sum_sigma, Finset.sum_eq_single o.1]
  · have e : ∀ x : {k // k ∈ (T.get o.1).leftKeys},
        (if x.val = a then targetCoefficient T o ⟨o.1, x⟩ b else 0) =
        (fun k => if k = a then (if o.1.val = b.1.val then
          localCoefficient o.2.val k b.2.val else 0) else 0) x.val := by
      intro x
      simp only [tgt_eq, true_and]
    rw [Finset.sum_congr rfl (fun x _ => e x)]
    rw [Finset.sum_coe_sort ((T.get o.1).leftKeys)
      (fun k => if k = a then (if o.1.val = b.1.val then
          localCoefficient o.2.val k b.2.val else 0) else 0)]
    rw [Finset.sum_ite_eq']
    by_cases h1 : o.1.val = b.1.val <;> by_cases h2 : a ∈ (T.get o.1).leftKeys <;> simp [h1]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro x _
    have : ¬ (o.1.val = j.val) := fun h => hj (Fin.ext h).symm
    simp [tgt_eq, this]
  · intro h; exact absurd (Finset.mem_univ _) h

end P2M_3f26d82f

namespace P2M_3f26d82f

open PolynomialPackingMM.IntegerRecursion Polynomial

@[simp] lemma rL_zero : rationalLaurent 0 = 0 := by
  unfold rationalLaurent; exact AddMonoidAlgebra.single_zero _

lemma natCast_eq_rat (t : ℕ) : ((t : ℕ) : Laurent) = rationalLaurent (t : ℚ) := by
  rw [AddMonoidAlgebra.natCast_def]; rfl

lemma aeval_rat (x : ℚ) (p : ℚ[X]) : aeval (rationalLaurent x) p = rationalLaurent (p.eval x) :=
  aeval_algebraMap_apply_eq_algebraMap_eval x p

/-! ## Products: keys and list access -/

lemma leftKeys_product (P' : Shape) (p q r : ℕ+) :
    (product P' p q r).leftKeys = coefficientKeys P'.left (p : ℕ) (q : ℕ) := rfl

lemma rightKeys_product (P' : Shape) (p q r : ℕ+) :
    (product P' p q r).rightKeys = coefficientKeys P'.right (q : ℕ) (r : ℕ) := rfl

lemma outputKeys_product (P' : Shape) (p q r : ℕ+) :
    (product P' p q r).outputKeys = coefficientKeys P'.output (p : ℕ) (r : ℕ) := rfl

lemma get_ofFn_product {n : ℕ} (G : Fin n → Shape) (p q r : ℕ+)
    (i : Fin (List.ofFn (fun i => product (G i) p q r)).length) :
    (List.ofFn (fun i => product (G i) p q r)).get i =
      product (G ⟨i.val, by simpa using i.isLt⟩) p q r := by
  rw [List.get_ofFn]; rfl

lemma mem_left_ofFn {n : ℕ} (G : Fin n → Shape) (p q r : ℕ+)
    (i : Fin (List.ofFn (fun i => product (G i) p q r)).length) (k : Key)
    (hk : k ∈ ((List.ofFn (fun i => product (G i) p q r)).get i).leftKeys) :
    k ∈ coefficientKeys (G ⟨i.val, by simpa using i.isLt⟩).left (p : ℕ) (q : ℕ) := by
  rw [get_ofFn_product] at hk; exact hk

lemma mem_right_ofFn {n : ℕ} (G : Fin n → Shape) (p q r : ℕ+)
    (i : Fin (List.ofFn (fun i => product (G i) p q r)).length) (k : Key)
    (hk : k ∈ ((List.ofFn (fun i => product (G i) p q r)).get i).rightKeys) :
    k ∈ coefficientKeys (G ⟨i.val, by simpa using i.isLt⟩).right (q : ℕ) (r : ℕ) := by
  rw [get_ofFn_product] at hk; exact hk

lemma mem_output_ofFn {n : ℕ} (G : Fin n → Shape) (p q r : ℕ+)
    (i : Fin (List.ofFn (fun i => product (G i) p q r)).length) (k : Key)
    (hk : k ∈ ((List.ofFn (fun i => product (G i) p q r)).get i).outputKeys) :
    k ∈ coefficientKeys (G ⟨i.val, by simpa using i.isLt⟩).output (p : ℕ) (r : ℕ) := by
  rw [get_ofFn_product] at hk; exact hk

/-! ## Interpolation identity for the scalar factor -/

lemma lambda_eq (w i j i' m m' : ℕ) (hw : 1 ≤ w) (hj : j < w) (hm' : m' < w) :
    ∑ t ∈ Finset.range (2 * w - 1), aeval (node i m) (lag (2 * w - 1) t) *
        rationalLaurent ((lag w j).eval (t : ℚ)) *
        (Lpoly w i' m').eval (rationalLaurent (t : ℚ)) =
      aeval (node i m) (lag w j) * (Lpoly w i' m').eval (node i m) := by
  have hdeg : ((lag w j).map (algebraMap ℚ Laurent) * Lpoly w i' m').natDegree < 2 * w - 1 := by
    calc ((lag w j).map (algebraMap ℚ Laurent) * Lpoly w i' m').natDegree
        ≤ ((lag w j).map (algebraMap ℚ Laurent)).natDegree + (Lpoly w i' m').natDegree :=
          natDegree_mul_le
      _ ≤ (w - 1) + (w - 1) :=
          add_le_add (natDegree_map_le.trans (natDegree_lag w j hj).le)
            (natDegree_Lpoly w i' m' hm')
      _ < 2 * w - 1 := by omega
  have := interp (2 * w - 1) _ hdeg (node i m)
  simp only [eval_mul, eval_map_algebraMap] at this
  rw [← this]
  apply Finset.sum_congr rfl
  intro t _
  rw [natCast_eq_rat t, aeval_rat]
  ring

section Construction

variable {u w p q r : ℕ+} {F : Fin (w : ℕ) → Shape} {S : Shape}

/-- raw decoder of the SL data -/
noncomputable def decR
    (D : SLPackingData (List.ofFn (fun i => product (F i) p q r)) (copies u (product S p q r)))
    (i : ℕ) (ok : Key) (m : ℕ) (ck : Key) : Laurent :=
  extO (fun o' => extO (D.decode o') m ck) i ok

/-- raw right encoder of the SL data -/
noncomputable def rightR
    (D : SLPackingData (List.ofFn (fun i => product (F i) p q r)) (copies u (product S p q r)))
    (m : ℕ) (yk : Key) (i : ℕ) (bk : Key) : Laurent :=
  extR (fun y' => extR (D.right y') i bk) m yk

/-- the new packing -/
noncomputable def newData
    (D : SLPackingData (List.ofFn (fun i => product (F i) p q r)) (copies u (product S p q r))) :
    PackingData (List.ofFn (fun i => product (F i) p q (w * r)))
      (copies (2 * (w : ℕ) - 1) (product S p q (u * r))) where
  left x a := if x.2.val = a.2.val then rationalLaurent ((lag w a.1.val).eval (x.1.val : ℚ)) else 0
  right y b := (Lpoly w b.1.val (blk r b.2.val)).eval (rationalLaurent (y.1.val : ℚ)) *
      σw w (rightR D (blk r y.2.val) (red r y.2.val) b.1.val (red r b.2.val))
  decode o c := aeval (node o.1.val (blk r o.2.val)) (lag (2 * w - 1) c.1.val) *
      σw w (decR D o.1.val (red r o.2.val) (blk r c.2.val) (red r c.2.val))

lemma left_sum
    (D : SLPackingData (List.ofFn (fun i => product (F i) p q r)) (copies u (product S p q r)))
    (c : OutputIndex (copies (2 * (w : ℕ) - 1) (product S p q (u * r))))
    (y : RightIndex (copies (2 * (w : ℕ) - 1) (product S p q (u * r))))
    (a : LeftIndex (List.ofFn (fun i => product (F i) p q (w * r))))
    (hak : a.2.val ∈ coefficientKeys S.left (p : ℕ) (q : ℕ)) :
    ∑ x, rationalLaurent (targetCoefficient _ c x y) * (newData D).left x a =
      if c.1.val = y.1.val then rationalLaurent (localCoefficient c.2.val a.2.val y.2.val) *
        rationalLaurent ((lag w a.1.val).eval (c.1.val : ℚ)) else 0 := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Key → Laurent, G = fun t k =>
      rationalLaurent (if c.1.val = t ∧ c.1.val = y.1.val then
          localCoefficient c.2.val k y.2.val else 0) *
        (if k = a.2.val then rationalLaurent ((lag w a.1.val).eval (t : ℚ)) else 0) := ⟨_, rfl⟩
  have e : ∀ x : LeftIndex (copies (2 * (w : ℕ) - 1) (product S p q (u * r))),
      rationalLaurent (targetCoefficient _ c x y) * (newData D).left x a =
      G x.1.val x.2.val := by
    intro x; rw [hG, tgt_eq]; rfl
  have hc : c.1.val ∈ Finset.range (2 * (w : ℕ) - 1) :=
    Finset.mem_range.mpr (lt_of_lt_of_eq c.1.isLt (length_copies _ _))
  calc ∑ x, rationalLaurent (targetCoefficient _ c x y) * (newData D).left x a
      = ∑ x : LeftIndex (copies (2 * (w : ℕ) - 1) (product S p q (u * r))),
          G x.1.val x.2.val := Finset.sum_congr rfl (fun x _ => e x)
    _ = ∑ t ∈ Finset.range (2 * (w : ℕ) - 1), ∑ k ∈ (product S p q (u * r)).leftKeys, G t k :=
          sum_left_rep _ _ G
    _ = _ := by
      rw [Finset.sum_eq_single c.1.val]
      · rw [Finset.sum_eq_single a.2.val]
        · rw [hG]; by_cases h : c.1.val = y.1.val <;> simp [h]
        · intro k _ hk; rw [hG]; simp [hk]
        · intro h; exact absurd hak h
      · intro t _ ht; apply Finset.sum_eq_zero; intro k _
        have : ¬ (c.1.val = t ∧ c.1.val = y.1.val) := fun h => ht h.1.symm
        rw [hG]; simp [this]
      · intro h; exact absurd hc h

lemma coeff_formula
    (D : SLPackingData (List.ofFn (fun i => product (F i) p q r)) (copies u (product S p q r)))
    (o : OutputIndex (List.ofFn (fun i => product (F i) p q (w * r))))
    (a : LeftIndex (List.ofFn (fun i => product (F i) p q (w * r))))
    (b : RightIndex (List.ofFn (fun i => product (F i) p q (w * r))))
    (hak : a.2.val ∈ coefficientKeys S.left (p : ℕ) (q : ℕ)) (hw : 1 ≤ (w : ℕ))
    (hj : a.1.val < w) (hm' : blk r b.2.val < w) :
    (newData D).coefficient o a b =
      (aeval (node o.1.val (blk r o.2.val)) (lag w a.1.val) *
        (Lpoly w b.1.val (blk r b.2.val)).eval (node o.1.val (blk r o.2.val))) *
      σw w (∑ ck ∈ coefficientKeys S.output (p : ℕ) ((u * r : ℕ+) : ℕ),
        ∑ yk ∈ coefficientKeys S.right (q : ℕ) ((u * r : ℕ+) : ℕ),
          decR D o.1.val (red r o.2.val) (blk r ck) (red r ck) *
            rationalLaurent (localCoefficient ck a.2.val yk) *
            rightR D (blk r yk) (red r yk) b.1.val (red r b.2.val)) := by
  obtain ⟨G, hG⟩ : ∃ G : ℕ → Key → Key → Laurent, G = fun t ck yk =>
      (aeval (node o.1.val (blk r o.2.val)) (lag (2 * w - 1) t) *
        σw w (decR D o.1.val (red r o.2.val) (blk r ck) (red r ck))) *
      (rationalLaurent (localCoefficient ck a.2.val yk) *
        rationalLaurent ((lag w a.1.val).eval (t : ℚ))) *
      ((Lpoly w b.1.val (blk r b.2.val)).eval (rationalLaurent (t : ℚ)) *
        σw w (rightR D (blk r yk) (red r yk) b.1.val (red r b.2.val))) := ⟨_, rfl⟩
  have step1 : (newData D).coefficient o a b =
      ∑ c : OutputIndex (copies (2 * (w : ℕ) - 1) (product S p q (u * r))),
        ∑ y : RightIndex (copies (2 * (w : ℕ) - 1) (product S p q (u * r))),
          (if c.1.val = y.1.val then G c.1.val c.2.val y.2.val else 0) := by
    unfold PackingData.coefficient
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    have hl := left_sum D c y a hak
    calc ∑ x, (newData D).decode o c * rationalLaurent (targetCoefficient _ c x y) *
            (newData D).left x a * (newData D).right y b
        = (newData D).decode o c * (∑ x, rationalLaurent (targetCoefficient _ c x y) *
            (newData D).left x a) * (newData D).right y b := by
          rw [Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro x _; ring
      _ = _ := by
          rw [hl]
          split_ifs with h
          · rw [hG]
            simp only [newData]
            rw [h]
          · simp
  rw [step1, sum_diag_rep]
  calc ∑ t ∈ Finset.range (2 * (w : ℕ) - 1),
        ∑ ck ∈ (product S p q (u * r)).outputKeys, ∑ yk ∈ (product S p q (u * r)).rightKeys,
          G t ck yk
      = ∑ t ∈ Finset.range (2 * (w : ℕ) - 1),
          (aeval (node o.1.val (blk r o.2.val)) (lag (2 * w - 1) t) *
            rationalLaurent ((lag w a.1.val).eval (t : ℚ)) *
            (Lpoly w b.1.val (blk r b.2.val)).eval (rationalLaurent (t : ℚ))) *
          (∑ ck ∈ coefficientKeys S.output (p : ℕ) ((u * r : ℕ+) : ℕ),
            ∑ yk ∈ coefficientKeys S.right (q : ℕ) ((u * r : ℕ+) : ℕ),
              σw w (decR D o.1.val (red r o.2.val) (blk r ck) (red r ck)) *
                rationalLaurent (localCoefficient ck a.2.val yk) *
                σw w (rightR D (blk r yk) (red r yk) b.1.val (red r b.2.val))) := by
        apply Finset.sum_congr rfl; intro t _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro ck _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro yk _
        simp only [hG]
        ring
    _ = _ := by
        rw [← Finset.sum_mul, lambda_eq w _ _ _ _ _ hw hj hm']
        congr 1
        simp only [map_sum, map_mul, σw_rat]

lemma psi_eq
    (D : SLPackingData (List.ofFn (fun i => product (F i) p q r)) (copies u (product S p q r)))
    (oS : OutputIndex (List.ofFn (fun i => product (F i) p q r)))
    (bS : RightIndex (List.ofFn (fun i => product (F i) p q r)))
    (ak : Key) (hak : ak ∈ coefficientKeys S.left (p : ℕ) (q : ℕ)) :
    (∑ ck ∈ coefficientKeys S.output (p : ℕ) ((u * r : ℕ+) : ℕ),
        ∑ yk ∈ coefficientKeys S.right (q : ℕ) ((u * r : ℕ+) : ℕ),
          decR D oS.1.val oS.2.val (blk r ck) (red r ck) *
            rationalLaurent (localCoefficient ck ak yk) *
            rightR D (blk r yk) (red r yk) bS.1.val bS.2.val) =
      D.coefficient oS ak bS := by
  have hr : 0 < (r : ℕ) := r.pos
  have rhs : D.coefficient oS ak bS =
      ∑ m ∈ Finset.range u, ∑ c₀ ∈ coefficientKeys S.output (p : ℕ) (r : ℕ),
        ∑ m' ∈ Finset.range u, ∑ y₀ ∈ coefficientKeys S.right (q : ℕ) (r : ℕ),
          decR D oS.1.val oS.2.val m c₀ *
            rationalLaurent (if m = m' then localCoefficient c₀ ak y₀ else 0) *
            rightR D m' y₀ bS.1.val bS.2.val := by
    unfold SLPackingData.coefficient
    have e : ∀ (c : OutputIndex (copies u (product S p q r)))
        (y : RightIndex (copies u (product S p q r))),
        D.decode oS c * rationalLaurent (sameLeftTarget _ c ak y) * D.right y bS =
        decR D oS.1.val oS.2.val c.1.val c.2.val *
          rationalLaurent (if c.1.val = y.1.val then localCoefficient c.2.val ak y.2.val else 0) *
          rightR D y.1.val y.2.val bS.1.val bS.2.val := by
      intro c y
      unfold decR rightR
      simp only [extO_apply, extR_apply]
      rw [slt_eq]
      have hk : ak ∈ ((copies u (product S p q r)).get c.1).leftKeys := by
        rw [get_copies]; exact hak
      simp only [hk, and_true]
    rw [Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun y _ => e c y))]
    rw [Finset.sum_congr rfl (fun (c : OutputIndex (copies u (product S p q r))) _ =>
      sum_right_rep u (product S p q r) (fun m' y₀ => decR D oS.1.val oS.2.val c.1.val c.2.val *
          rationalLaurent (if c.1.val = m' then localCoefficient c.2.val ak y₀ else 0) *
          rightR D m' y₀ bS.1.val bS.2.val))]
    exact sum_out_rep u (product S p q r) (fun m c₀ =>
      ∑ m' ∈ Finset.range u, ∑ y₀ ∈ (product S p q r).rightKeys,
        decR D oS.1.val oS.2.val m c₀ *
          rationalLaurent (if m = m' then localCoefficient c₀ ak y₀ else 0) *
          rightR D m' y₀ bS.1.val bS.2.val)
  rw [rhs, PNat.mul_coe, sum_keys_split S.output (p : ℕ) u r hr]
  apply Finset.sum_congr rfl; intro m _; apply Finset.sum_congr rfl; intro c₀ hc₀
  rw [sum_keys_split S.right (q : ℕ) u r hr]
  apply Finset.sum_congr rfl; intro m' _; apply Finset.sum_congr rfl; intro y₀ hy₀
  have hc₀r : c₀.2.2 < r := ((mem_coefficientKeys _ _ _ _).mp hc₀).2.2
  have hy₀r : y₀.2.2 < r := ((mem_coefficientKeys _ _ _ _).mp hy₀).2.2
  rw [lc_split r (lift r m c₀) ak (lift r m' y₀)]
  simp only [blk_lift r m c₀ hc₀r, red_lift r m c₀ hc₀r, blk_lift r m' y₀ hy₀r,
    red_lift r m' y₀ hy₀r]

lemma keys_eq
    (hSame : SameLeftSpaces (List.ofFn (fun i => product (F i) p q r))
      (copies u (product S p q r))) (j : Fin w) :
    coefficientKeys (F j).left (p : ℕ) (q : ℕ) = coefficientKeys S.left (p : ℕ) (q : ℕ) := by
  have h1 : product (F j) p q r ∈
      List.ofFn (fun i => product (F i) p q r) ++ copies u (product S p q r) :=
    List.mem_append_left _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have h2 : product S p q r ∈
      List.ofFn (fun i => product (F i) p q r) ++ copies u (product S p q r) :=
    List.mem_append_right _ (List.mem_replicate.mpr ⟨PNat.ne_zero u, rfl⟩)
  exact hSame _ h1 _ h2

theorem main_valid
    (D : SLPackingData (List.ofFn (fun i => product (F i) p q r)) (copies u (product S p q r)))
    (hD : D.Valid .approximate) : (newData D).Valid .approximate := by
  obtain ⟨hSame, hE⟩ := hD
  intro o a b
  have hw : 1 ≤ (w : ℕ) := w.pos
  have hr : 0 < (r : ℕ) := r.pos
  have hiw : o.1.val < w := by have := o.1.isLt; simpa using this
  have hjw : a.1.val < w := by have := a.1.isLt; simpa using this
  have hi'w : b.1.val < w := by have := b.1.isLt; simpa using this
  have haF : a.2.val ∈ coefficientKeys (F ⟨a.1.val, hjw⟩).left (p : ℕ) (q : ℕ) :=
    mem_left_ofFn F p q (w * r) a.1 a.2.val a.2.property
  have hak : a.2.val ∈ coefficientKeys S.left (p : ℕ) (q : ℕ) := by
    rw [← keys_eq hSame ⟨a.1.val, hjw⟩]; exact haF
  have hakI : a.2.val ∈ coefficientKeys (F ⟨o.1.val, hiw⟩).left (p : ℕ) (q : ℕ) := by
    rw [keys_eq hSame ⟨o.1.val, hiw⟩]; exact hak
  have hoW : o.2.val ∈ coefficientKeys (F ⟨o.1.val, hiw⟩).output (p : ℕ) ((w : ℕ) * (r : ℕ)) := by
    have := mem_output_ofFn F p q (w * r) o.1 o.2.val o.2.property
    rw [← PNat.mul_coe]; exact this
  have hbW : b.2.val ∈ coefficientKeys (F ⟨b.1.val, hi'w⟩).right (q : ℕ) ((w : ℕ) * (r : ℕ)) := by
    have := mem_right_ofFn F p q (w * r) b.1 b.2.val b.2.property
    rw [← PNat.mul_coe]; exact this
  have hm : blk r o.2.val < w := blk_lt _ _ _ _ _ hoW
  have hm' : blk r b.2.val < w := blk_lt _ _ _ _ _ hbW
  have hiT : o.1.val < (List.ofFn (fun i => product (F i) p q r)).length := by simpa using hiw
  have hi'T : b.1.val < (List.ofFn (fun i => product (F i) p q r)).length := by simpa using hi'w
  have hokT : red r o.2.val ∈
      ((List.ofFn (fun i => product (F i) p q r)).get ⟨o.1.val, hiT⟩).outputKeys := by
    rw [get_ofFn_product]; exact red_mem _ _ _ _ hr _ hoW
  have hbkT : red r b.2.val ∈
      ((List.ofFn (fun i => product (F i) p q r)).get ⟨b.1.val, hi'T⟩).rightKeys := by
    rw [get_ofFn_product]; exact red_mem _ _ _ _ hr _ hbW
  have hkeyT : a.2.val ∈
      ((List.ofFn (fun i => product (F i) p q r)).get ⟨o.1.val, hiT⟩).leftKeys := by
    rw [get_ofFn_product]; exact hakI
  have hΨ : (∑ ck ∈ coefficientKeys S.output (p : ℕ) ((u * r : ℕ+) : ℕ),
        ∑ yk ∈ coefficientKeys S.right (q : ℕ) ((u * r : ℕ+) : ℕ),
          decR D o.1.val (red r o.2.val) (blk r ck) (red r ck) *
            rationalLaurent (localCoefficient ck a.2.val yk) *
            rightR D (blk r yk) (red r yk) b.1.val (red r b.2.val)) =
      D.coefficient ⟨⟨o.1.val, hiT⟩, ⟨red r o.2.val, hokT⟩⟩ a.2.val
        ⟨⟨b.1.val, hi'T⟩, ⟨red r b.2.val, hbkT⟩⟩ :=
    psi_eq D ⟨⟨o.1.val, hiT⟩, ⟨red r o.2.val, hokT⟩⟩ ⟨⟨b.1.val, hi'T⟩, ⟨red r b.2.val, hbkT⟩⟩
      a.2.val hak
  have hE' := hE ⟨⟨o.1.val, hiT⟩, ⟨red r o.2.val, hokT⟩⟩ a.2.val
    ⟨⟨b.1.val, hi'T⟩, ⟨red r b.2.val, hbkT⟩⟩
  rw [slt_eq] at hE'
  simp only [hkeyT, and_true] at hE'
  rw [coeff_formula D o a b hak hw hjw hm', hΨ, tgt_eq]
  generalize D.coefficient ⟨⟨o.1.val, hiT⟩, ⟨red r o.2.val, hokT⟩⟩ a.2.val
    ⟨⟨b.1.val, hi'T⟩, ⟨red r b.2.val, hbkT⟩⟩ = Φ at hE' ⊢
  rw [positiveError_iff] at hE' ⊢
  have hσ := σw_ordGe w hw _ ((positiveError_iff _).mpr hE')
  rw [map_sub, σw_rat] at hσ
  by_cases hii : o.1.val = b.1.val
  · simp only [hii, if_true] at hσ
    have hLv : (Lpoly w b.1.val (blk r b.2.val)).eval (node o.1.val (blk r o.2.val)) =
        if blk r o.2.val = blk r b.2.val then 1 else 0 := by
      rw [hii]; exact eval_Lpoly w b.1.val _ _ hm' hm
    rw [hLv, lc_split r o.2.val a.2.val b.2.val]
    by_cases hmm : blk r o.2.val = blk r b.2.val
    · simp only [if_pos hmm, mul_one]
      have e : rationalLaurent (if o.1.val = a.1.val ∧ o.1.val = b.1.val then
            localCoefficient (red r o.2.val) a.2.val (red r b.2.val) else 0) =
          rationalLaurent (if o.1.val = a.1.val then 1 else 0) *
            rationalLaurent (localCoefficient (red r o.2.val) a.2.val (red r b.2.val)) := by
        by_cases h1 : o.1.val = a.1.val
        · rw [if_pos ⟨h1, hii⟩, if_pos h1, rat_mul, one_mul]
        · simp [h1]
      rw [e]
      have e2 : aeval (node o.1.val (blk r o.2.val)) (lag w a.1.val) * σw w Φ -
          rationalLaurent (if o.1.val = a.1.val then 1 else 0) *
            rationalLaurent (localCoefficient (red r o.2.val) a.2.val (red r b.2.val)) =
          (aeval (node o.1.val (blk r o.2.val)) (lag w a.1.val) -
            rationalLaurent (if o.1.val = a.1.val then 1 else 0)) *
            rationalLaurent (localCoefficient (red r o.2.val) a.2.val (red r b.2.val)) +
          aeval (node o.1.val (blk r o.2.val)) (lag w a.1.val) *
            (σw w Φ - rationalLaurent
              (localCoefficient (red r o.2.val) a.2.val (red r b.2.val))) := by ring
      rw [e2]
      have t1 := (theta_spec w o.1.val a.1.val (blk r o.2.val) hiw hjw).mul (ordGe_rat
        (localCoefficient (red r o.2.val) a.2.val (red r b.2.val)))
      have t2 := (ordGe_theta w o.1.val a.1.val (blk r o.2.val)).mul hσ
      simp only [add_zero, zero_add] at t1 t2
      exact t1.add (t2.mono (by omega))
    · simp only [if_neg hmm, mul_zero, zero_mul, ite_self, rL_zero, sub_zero]
      exact OrdGe.zero 1
  · simp only [hii, if_false, rL_zero, sub_zero] at hσ
    have htgt : (if o.1.val = a.1.val ∧ o.1.val = b.1.val then
        localCoefficient o.2.val a.2.val b.2.val else 0) = 0 := if_neg (fun h => hii h.2)
    rw [htgt, rL_zero, sub_zero]
    have := ((ordGe_theta w o.1.val a.1.val (blk r o.2.val)).mul
      (ordGe_eval_Lpoly w b.1.val (blk r b.2.val) (node o.1.val (blk r o.2.val))
        (ordGe_node o.1.val (blk r o.2.val)) hm')).mul hσ
    exact this.mono (by omega)

end Construction

end P2M_3f26d82f

theorem solution :
  ∀ (u w p q r : ℕ+) (F : Fin (w : ℕ) → Shape) (S : Shape),
  HasSLPacking .approximate (List.ofFn (fun i => product (F i) p q r))
    (copies u (product S p q r)) →
  HasPacking .approximate (List.ofFn (fun i => product (F i) p q (w * r)))
    (copies (2 * (w : ℕ) - 1) (product S p q (u * r))) := by
  intro u w p q r F S ⟨D, hD⟩
  exact ⟨P2M_3f26d82f.newData D, P2M_3f26d82f.main_valid D hD⟩
