-- Prove2me | solution 1 for QMACollapse.sec_3_1_honest_pass
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:56.518719+00:00
-- url     : https://prove2.me/submissions/739cd9ab-6d0e-4765-94d7-7ecf1e0f2c2c

import Mathlib
import Definitions.hex_e6.hex_8d.Def_QMACollapse_Claw

set_option autoImplicit false

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str PromiseProblem)

open QMACollapse
namespace HPAux

/-- the real sign `(-1)^b` -/
def rs (b : Bool) : ℝ := if b then -1 else 1

lemma rs_xor (a b : Bool) : rs (xor a b) = rs a * rs b := by
  cases a <;> cases b <;> simp [rs]

lemma rs_inj {a b : Bool} (h : rs a = rs b) : a = b := by
  cases a <;> cases b <;> simp [rs] at h ⊢ <;> norm_num at h

lemma foldl_rs {α : Type*} (l : List α) (f : α → Bool) (acc : Bool) :
    rs (l.foldl (fun acc i => xor acc (f i)) acc) = rs acc * (l.map (fun i => rs (f i))).prod := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, rs_xor]; ring

lemma rs_dot {n : ℕ} (a b : Basis n) : rs (dotF2 a b) = ∏ j, rs (a j && b j) := by
  unfold dotF2
  rw [foldl_rs, Fin.prod_univ_def]
  simp [rs]

lemma dot_append {p q : ℕ} (e : Basis (p + q)) (c : Basis p) (d : Basis q) :
    dotF2 e (Fin.append c d) = xor (dotF2 (fstPart e) c) (dotF2 (sndPart e) d) := by
  apply rs_inj
  rw [rs_xor, rs_dot, rs_dot, rs_dot, Fin.prod_univ_add]
  simp [fstPart, sndPart, Fin.append_left, Fin.append_right]

lemma dot_one (e c : Basis 1) : dotF2 e c = (e 0 && c 0) := by
  apply rs_inj
  rw [rs_dot, Fin.prod_univ_one]

/-- block decomposition -/
def blockEquiv (τ m : ℕ) : (Fin τ → Basis m) ≃ Basis (τ * m) where
  toFun := ofBlocks
  invFun z := fun i => blockOf z i
  left_inv f := by funext i j; simp [ofBlocks, blockOf]
  right_inv z := by
    funext w
    show z (finProdFinEquiv ((finProdFinEquiv.symm w).1, (finProdFinEquiv.symm w).2)) = z w
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

lemma blockOf_ofBlocks {τ m : ℕ} (f : Fin τ → Basis m) (i : Fin τ) : blockOf (ofBlocks f) i = f i :=
  congrFun ((blockEquiv τ m).left_inv f) i

lemma sum_blocks {τ m : ℕ} {M : Type*} [CommRing M] (F : Fin τ → Basis m → M) :
    ∑ z : Basis (τ * m), ∏ i, F i (blockOf z i) = ∏ i, ∑ e : Basis m, F i e := by
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (blockEquiv τ m).symm
  intro z
  rfl

lemma rs_dot_blocks {τ m : ℕ} (d z : Basis (τ * m)) :
    rs (dotF2 d z) = ∏ i, rs (dotF2 (blockOf d i) (blockOf z i)) := by
  rw [rs_dot]
  simp only [rs_dot]
  rw [← Fintype.prod_equiv finProdFinEquiv (fun ij : Fin τ × Fin m =>
    rs (d (finProdFinEquiv ij) && z (finProdFinEquiv ij))) _ (fun _ => rfl),
    Fintype.prod_prod_type]
  rfl

lemma rs_sq (a : Bool) : rs a ^ 2 = 1 := by cases a <;> simp [rs]

lemma u_ne_v {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    blockState false x0 k0 ≠ blockState true x1 k1 := by
  intro h
  have := congrFun h (Fin.castAdd lam (Fin.castAdd n 0))
  simp [blockState, Fin.append_left] at this

lemma hp_eq {lam τ n : ℕ} (X : ClawRand lam τ n) (d : Basis (τ * blockLen lam n)) :
    hadamardProb (honestFirst X) d = ∏ i, ((1 / 2 : ℝ) ^ (blockLen lam n) *
      (1 + rs (dotF2 (blockOf d i) (blockState false (X.2.1 i false) (X.2.2 i false))) *
        rs (dotF2 (blockOf d i) (blockState true (X.2.1 i true) (X.2.2 i true))))) := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ with hc
  set u : Fin τ → Basis (blockLen lam n) := fun i =>
    blockState false (X.2.1 i false) (X.2.2 i false) with hu
  set v : Fin τ → Basis (blockLen lam n) := fun i =>
    blockState true (X.2.1 i true) (X.2.2 i true) with hv
  have huv : ∀ i, u i ≠ v i := fun i => u_ne_v _ _ _ _
  have hamp : ∑ z : Basis (τ * blockLen lam n),
      (if dotF2 d z then (-1 : ℂ) else 1) * c ^ (τ * blockLen lam n) * (honestFirst X) z =
      c ^ (τ * blockLen lam n) * ∏ i, (c * ((rs (dotF2 (blockOf d i) (u i)) : ℂ) +
        (rs (dotF2 (blockOf d i) (v i)) : ℂ))) := by
    have h1 : ∀ z : Basis (τ * blockLen lam n),
        (if dotF2 d z then (-1 : ℂ) else 1) * c ^ (τ * blockLen lam n) * (honestFirst X) z =
        c ^ (τ * blockLen lam n) * ∏ i, ((rs (dotF2 (blockOf d i) (blockOf z i)) : ℂ) *
          ((if blockOf z i = u i then c else 0) + (if blockOf z i = v i then c else 0))) := by
      intro z
      have hs : (if dotF2 d z then (-1 : ℂ) else 1) = ((rs (dotF2 d z) : ℝ) : ℂ) := by
        unfold rs; split_ifs <;> simp
      rw [hs, rs_dot_blocks, Complex.ofReal_prod, Finset.prod_mul_distrib]
      simp only [honestFirst, PiLp.toLp_apply, hu, hv, hc]
      ring
    rw [Finset.sum_congr rfl (fun z _ => h1 z), ← Finset.mul_sum,
      sum_blocks (fun i e => (rs (dotF2 (blockOf d i) e) : ℂ) *
        ((if e = u i then c else 0) + (if e = v i then c else 0)))]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    ring
  unfold hadamardProb
  rw [hamp, norm_mul, norm_pow, norm_prod]
  simp only [norm_mul]
  have hcn : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    rw [hc, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hr : ∀ a b : Bool, ‖(rs a : ℂ) + (rs b : ℂ)‖ = |rs a + rs b| := by
    intro a b; rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  simp only [hcn, hr]
  have h2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [mul_pow, ← Finset.prod_pow, ← pow_mul, mul_comm (τ * blockLen lam n) 2, pow_mul, h2,
    pow_mul']
  rw [show ((1 / 2 : ℝ) ^ blockLen lam n) ^ τ = ∏ _i : Fin τ, (1 / 2 : ℝ) ^ blockLen lam n by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [mul_pow, h2, sq_abs]
  have ha := rs_sq (dotF2 (blockOf d i) (u i))
  have hb := rs_sq (dotF2 (blockOf d i) (v i))
  show (1 / 2 : ℝ) ^ blockLen lam n * (1 / 2 * (rs (dotF2 (blockOf d i) (u i)) +
      rs (dotF2 (blockOf d i) (v i))) ^ 2) = (1 / 2 : ℝ) ^ blockLen lam n *
      (1 + rs (dotF2 (blockOf d i) (u i)) * rs (dotF2 (blockOf d i) (v i)))
  congr 1
  linear_combination (1 / 2 : ℝ) * ha + (1 / 2 : ℝ) * hb

lemma fst_append {p q : ℕ} (a : Basis p) (b : Basis q) : fstPart (Fin.append a b) = a := by
  funext i; simp [fstPart]
lemma snd_append {p q : ℕ} (a : Basis p) (b : Basis q) : sndPart (Fin.append a b) = b := by
  funext i; simp [sndPart]

lemma sum_append {p q : ℕ} (F : Basis (p + q) → ℝ) :
    ∑ e, F e = ∑ a : Basis p, ∑ b : Basis q, F (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv p q) _ _ (fun _ => rfl)).symm

lemma sum_basis1 (F : Basis 1 → ℝ) : ∑ b, F b = F (fun _ => false) + F (fun _ => true) := by
  have : (Finset.univ : Finset (Basis 1)) = {fun _ => false, fun _ => true} := by decide
  rw [this, Finset.sum_pair (by decide)]

lemma rs_block {lam n : ℕ} (b : Basis 1) (x y : Basis n) (κ k : Basis lam) (c : Bool) :
    rs (dotF2 (Fin.append (Fin.append b x) κ) (blockState c y k)) =
      rs (b 0 && c) * rs (dotF2 x y) * rs (dotF2 κ k) := by
  unfold blockState
  rw [dot_append, fst_append, snd_append, dot_append, fst_append, snd_append, dot_one, rs_xor,
    rs_xor]

/-- the Hadamard weight of one block -/
noncomputable def qb {lam n : ℕ} (u v : Basis (blockLen lam n)) (e : Basis (blockLen lam n)) : ℝ :=
  (1 / 2 : ℝ) ^ (blockLen lam n) * (1 + rs (dotF2 e u) * rs (dotF2 e v))

lemma qb_split {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) (x : Basis n) (κ : Basis lam) :
    qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => false) x) κ) +
      qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => true) x) κ) =
      2 * (1 / 2 : ℝ) ^ (blockLen lam n) := by
  unfold qb
  rw [rs_block, rs_block, rs_block, rs_block]
  have h1 : rs false = 1 := rfl
  have h2 : rs true = -1 := rfl
  simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true, h1, h2]
  ring

lemma card_basis (k : ℕ) : (Fintype.card (Basis k) : ℝ) = 2 ^ k := by
  simp [Fintype.card_fun, Fintype.card_bool]

lemma block_sum_all {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    ∑ e, qb (blockState false x0 k0) (blockState true x1 k1) e = 1 := by
  rw [sum_append]
  rw [sum_append (p := 1) (q := n) (fun p => ∑ κ : Basis lam,
    qb (blockState false x0 k0) (blockState true x1 k1) (Fin.append p κ)), sum_basis1]
  simp only [← Finset.sum_add_distrib, qb_split, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, card_basis]
  rw [show (1 / 2 : ℝ) ^ (blockLen lam n) = 1 / (2 ^ 1 * 2 ^ n * 2 ^ lam) by
    rw [_root_.one_div_pow, show blockLen lam n = 1 + n + lam from rfl, pow_add, pow_add]]
  field_simp

lemma block_sum_zero {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    ∑ e, (if sndPart (fstPart e) = zeroBasis n then
      qb (blockState false x0 k0) (blockState true x1 k1) e else 0) = (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [sum_append]
  rw [sum_append (p := 1) (q := n) (fun p => ∑ κ : Basis lam,
    (if sndPart (fstPart (Fin.append p κ)) = zeroBasis n then
      qb (blockState false x0 k0) (blockState true x1 k1) (Fin.append p κ) else 0)), sum_basis1]
  simp only [fst_append, snd_append]
  simp only [← Finset.sum_add_distrib, ite_add_ite, add_zero, qb_split, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_basis, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [show (1 / 2 : ℝ) ^ (blockLen lam n) = 1 / (2 ^ 1 * 2 ^ n * 2 ^ lam) by
    rw [_root_.one_div_pow, show blockLen lam n = 1 + n + lam from rfl, pow_add, pow_add],
    _root_.zpow_neg, zpow_natCast]
  field_simp

lemma rs_dot_bxor {n : ℕ} (a b c : Basis n) :
    rs (dotF2 a (bxor b c)) = rs (dotF2 a b) * rs (dotF2 a c) := by
  rw [rs_dot, rs_dot, rs_dot, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold bxor
  cases a j <;> cases b j <;> cases c j <;> simp [rs]

lemma valid_pair {lam n : ℕ} (x0 x1 x : Basis n) (k0 k1 κ : Basis lam) :
    (if (x ≠ zeroBasis n ∧ xor ((fun _ : Fin 1 => false) 0)
        (xor (dotF2 x (bxor x0 x1)) (dotF2 κ (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => false) x) κ) else 0) +
    (if (x ≠ zeroBasis n ∧ xor ((fun _ : Fin 1 => true) 0)
        (xor (dotF2 x (bxor x0 x1)) (dotF2 κ (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1)
        (Fin.append (Fin.append (fun _ => true) x) κ) else 0) =
    if x ≠ zeroBasis n then 2 * (1 / 2 : ℝ) ^ (blockLen lam n) else 0 := by
  unfold qb
  rw [rs_block, rs_block, rs_block, rs_block]
  have e1 : rs (dotF2 x (bxor x0 x1)) = rs (dotF2 x x0) * rs (dotF2 x x1) := rs_dot_bxor _ _ _
  have e2 : rs (dotF2 κ (bxor k0 k1)) = rs (dotF2 κ k0) * rs (dotF2 κ k1) := rs_dot_bxor _ _ _
  have hdx : dotF2 x (bxor x0 x1) = xor (dotF2 x x0) (dotF2 x x1) := by
    apply rs_inj; rw [rs_xor]; exact e1
  have hdk : dotF2 κ (bxor k0 k1) = xor (dotF2 κ k0) (dotF2 κ k1) := by
    apply rs_inj; rw [rs_xor]; exact e2
  rw [hdx, hdk]
  by_cases hx : x = zeroBasis n
  · simp [hx]
  · simp only [ne_eq, hx, not_false_eq_true, true_and, if_true]
    cases dotF2 x x0 <;> cases dotF2 x x1 <;> cases dotF2 κ k0 <;> cases dotF2 κ k1 <;>
      simp [rs] <;> ring

lemma block_sum_valid {lam n : ℕ} (x0 x1 : Basis n) (k0 k1 : Basis lam) :
    ∑ e : Basis (blockLen lam n), (if (sndPart (fstPart e) ≠ zeroBasis n ∧
        xor (fstPart (fstPart e) 0) (xor (dotF2 (sndPart (fstPart e)) (bxor x0 x1))
          (dotF2 (sndPart e) (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1) e else 0) = 1 - (2 : ℝ) ^ (-(n : ℤ)) := by
  rw [sum_append]
  rw [sum_append (p := 1) (q := n) (fun p => ∑ κ : Basis lam,
    (if (sndPart (fstPart (Fin.append p κ)) ≠ zeroBasis n ∧
        xor (fstPart (fstPart (Fin.append p κ)) 0)
          (xor (dotF2 (sndPart (fstPart (Fin.append p κ))) (bxor x0 x1))
          (dotF2 (sndPart (Fin.append p κ)) (bxor k0 k1))) = false) then
      qb (blockState false x0 k0) (blockState true x1 k1) (Fin.append p κ) else 0)), sum_basis1]
  simp only [fst_append, snd_append]
  rw [← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib]
  simp only [valid_pair, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_basis]
  have hsplit : ∀ C : ℝ, ∑ x : Basis n, (2 : ℝ) ^ lam * (if x ≠ zeroBasis n then C else 0) =
      (2 : ℝ) ^ lam * ((2 : ℝ) ^ n * C - C) := by
    intro C
    rw [← Finset.mul_sum]
    congr 1
    have : ∀ x : Basis n, (if x ≠ zeroBasis n then C else 0) = C - (if x = zeroBasis n then C else 0) := by
      intro x; by_cases h : x = zeroBasis n <;> simp [h]
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      card_basis, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [hsplit]
  rw [show (1 / 2 : ℝ) ^ (blockLen lam n) = 1 / (2 ^ 1 * 2 ^ n * 2 ^ lam) by
    rw [_root_.one_div_pow, show blockLen lam n = 1 + n + lam from rfl, pow_add, pow_add],
    _root_.zpow_neg, zpow_natCast]
  field_simp

end HPAux

open HPAux in
/-- **Section 3.1, honest server** (p. 11): an honest server passes the client's checks except with
probability at most `(log T) 2^{−n}`, since the probability that `d⁽¹⁾_i = 0` is exactly `2^{−n}`.
The honest server measures its first registers, `⊗_i (|0, x_{i,0}, k_{i,0}⟩ + |1, x_{i,1}, k_{i,1}⟩)/√2`
after step (iv), in the Hadamard basis; this holds for every choice `X` of the client's randomness. -/
theorem solution (lam τ n : ℕ) (X : ClawRand lam τ n) :
    1 - (τ : ℝ) * (2 : ℝ) ^ (-(n : ℤ)) ≤ honestPassProb X ∧
      ∀ i : Fin τ, ∑ d : Basis (τ * blockLen lam n),
        (if (dParts d i).2.1 = zeroBasis n then hadamardProb (honestFirst X) d else 0) =
          (2 : ℝ) ^ (-(n : ℤ)) := by
  have hP : ∀ d : Basis (τ * blockLen lam n), hadamardProb (honestFirst X) d =
      ∏ i, qb (blockState false (X.2.1 i false) (X.2.2 i false))
        (blockState true (X.2.1 i true) (X.2.2 i true)) (blockOf d i) := by
    intro d; rw [hp_eq]; rfl
  constructor
  · -- the pass probability
    have hfac : honestPassProb X = ∏ i : Fin τ, ∑ e : Basis (blockLen lam n),
        (if (sndPart (fstPart e) ≠ zeroBasis n ∧
          xor (fstPart (fstPart e) 0) (xor (dotF2 (sndPart (fstPart e))
            (bxor (X.2.1 i false) (X.2.1 i true)))
            (dotF2 (sndPart e) (bxor (X.2.2 i false) (X.2.2 i true)))) = false) then
          qb (blockState false (X.2.1 i false) (X.2.2 i false))
            (blockState true (X.2.1 i true) (X.2.2 i true)) e else 0) := by
      unfold honestPassProb
      rw [← sum_blocks]
      apply Finset.sum_congr rfl
      intro d _
      rw [hP]
      by_cases h : ClawValid X d
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro i _
        exact (if_pos (h i)).symm
      · rw [if_neg h]
        have : ∃ i, ¬ ((sndPart (fstPart (blockOf d i)) ≠ zeroBasis n ∧
          xor (fstPart (fstPart (blockOf d i)) 0) (xor (dotF2 (sndPart (fstPart (blockOf d i)))
            (bxor (X.2.1 i false) (X.2.1 i true)))
            (dotF2 (sndPart (blockOf d i)) (bxor (X.2.2 i false) (X.2.2 i true)))) = false)) := by
          by_contra hc
          push Not at hc
          exact h hc
        obtain ⟨i, hi⟩ := this
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [if_neg hi]
    rw [hfac]
    rw [Finset.prod_congr rfl (fun i _ => block_sum_valid (X.2.1 i false) (X.2.1 i true)
      (X.2.2 i false) (X.2.2 i true))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-(n : ℤ)) := by positivity
    have h3 : (2 : ℝ) ^ (-(n : ℤ)) ≤ 1 := by
      apply zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have := one_add_mul_le_pow (a := -(2 : ℝ) ^ (-(n : ℤ))) (by linarith) τ
    have e : (1 : ℝ) + -(2 : ℝ) ^ (-(n : ℤ)) = 1 - (2 : ℝ) ^ (-(n : ℤ)) := by ring
    rw [e] at this
    linarith
  · -- the probability that `d⁽¹⁾_i = 0`
    intro i0
    have hfac : ∑ d : Basis (τ * blockLen lam n),
        (if (dParts d i0).2.1 = zeroBasis n then hadamardProb (honestFirst X) d else 0) =
        ∏ i : Fin τ, ∑ e : Basis (blockLen lam n),
          (if i = i0 then (if sndPart (fstPart e) = zeroBasis n then
              qb (blockState false (X.2.1 i false) (X.2.2 i false))
                (blockState true (X.2.1 i true) (X.2.2 i true)) e else 0)
            else qb (blockState false (X.2.1 i false) (X.2.2 i false))
              (blockState true (X.2.1 i true) (X.2.2 i true)) e) := by
      rw [← sum_blocks]
      apply Finset.sum_congr rfl
      intro d _
      rw [hP]
      by_cases h : (dParts d i0).2.1 = zeroBasis n
      · rw [if_pos h]
        apply Finset.prod_congr rfl
        intro i _
        by_cases hi : i = i0
        · subst hi; rw [if_pos rfl]; exact (if_pos h).symm
        · rw [if_neg hi]
      · rw [if_neg h]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i0)
        rw [if_pos rfl]
        exact if_neg h
    rw [hfac]
    have hblock : ∀ i : Fin τ, (∑ e : Basis (blockLen lam n),
        (if i = i0 then (if sndPart (fstPart e) = zeroBasis n then
            qb (blockState false (X.2.1 i false) (X.2.2 i false))
              (blockState true (X.2.1 i true) (X.2.2 i true)) e else 0)
          else qb (blockState false (X.2.1 i false) (X.2.2 i false))
            (blockState true (X.2.1 i true) (X.2.2 i true)) e)) =
        if i = i0 then (2 : ℝ) ^ (-(n : ℤ)) else 1 := by
      intro i
      by_cases hi : i = i0
      · rw [if_pos hi]
        simp only [hi, if_true]
        exact block_sum_zero _ _ _ _
      · rw [if_neg hi]
        simp only [hi, if_false]
        exact block_sum_all _ _ _ _
    rw [Finset.prod_congr rfl (fun i _ => hblock i)]
    rw [Finset.prod_ite_eq' Finset.univ i0 (fun _ => (2 : ℝ) ^ (-(n : ℤ)))]
    simp
