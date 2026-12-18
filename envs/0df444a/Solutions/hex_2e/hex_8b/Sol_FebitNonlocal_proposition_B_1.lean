-- Prove2me | solution 1 for FebitNonlocal.proposition_B_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:33:27.683368+00:00
-- url     : https://prove2.me/submissions/9332fb21-4031-4f7d-8fe1-9a3fed8dd340

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_5f.hex_7e.Def_FebitNonlocal_Fermion

open FebitNonlocal
open scoped ComplexConjugate Matrix

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace B1F

lemma neg_one_pow_ite (n : ℕ) : ((-1 : ℂ) ^ n) = if n % 2 = 0 then 1 else -1 := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have : (m + m) % 2 = 0 := by omega
    simp [this, ← two_mul, pow_mul]
  · have : (2 * m + 1) % 2 = 1 := by omega
    simp [this, pow_succ, pow_mul]

lemma jwSign_ite {M : ℕ} (t : Conf M) (k : Fin M) : jwSign t k =
    if (Finset.univ.filter fun j => j < k ∧ t j = true).card % 2 = 0 then 1 else -1 := by
  unfold jwSign; exact neg_one_pow_ite _

lemma jwSign_mul_self {M : ℕ} (t : Conf M) (k : Fin M) : jwSign t k * jwSign t k = 1 := by
  unfold jwSign; rw [← pow_add, ← two_mul, pow_mul]; simp

lemma star_jwSign {M : ℕ} (t : Conf M) (k : Fin M) : star (jwSign t k) = jwSign t k := by
  unfold jwSign; simp

lemma jwSign_update_self {M : ℕ} (t : Conf M) (k : Fin M) (b : Bool) :
    jwSign (Function.update t k b) k = jwSign t k := by
  unfold jwSign
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, ?_⟩ <;>
    simpa [Function.update_apply, ne_of_lt h1] using h2

lemma cre_single {M : ℕ} (k : Fin M) (t : Conf M) (a : ℂ) :
    cre k *ᵥ Pi.single t a =
      if t k = true then 0 else Pi.single (Function.update t k true) (jwSign t k * a) := by
  funext s
  simp only [cre, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, ann]
  rw [Finset.sum_eq_single t]
  · simp only [Pi.single_eq_same, mul_comm _ a]
    by_cases ht : t k = true
    · simp only [ht, if_true, Pi.zero_apply]
      split_ifs with h
      · exfalso; obtain ⟨_, h2⟩ := h
        have := congrFun h2 k; simp [ht] at this
      · simp
    · rw [if_neg ht]
      by_cases hs : s = Function.update t k true
      · subst hs
        have h1 : Function.update (Function.update t k true) k false = t := by
          funext j; by_cases hj : j = k
          · subst hj; simpa using ht
          · simp [hj]
        simp [h1, jwSign_update_self, star_jwSign]
      · rw [Pi.single_eq_of_ne hs]
        split_ifs with h
        · exfalso; obtain ⟨h1, h2⟩ := h
          apply hs; funext j; by_cases hj : j = k
          · subst hj; simpa using h1
          · have := congrFun h2 j; simp [hj] at this; simp [hj, this]
        · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

lemma ann_single {M : ℕ} (k : Fin M) (t : Conf M) (a : ℂ) :
    ann k *ᵥ Pi.single t a =
      if t k = true then Pi.single (Function.update t k false) (jwSign t k * a) else 0 := by
  funext s
  simp only [ann, Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single t]
  · simp only [Pi.single_eq_same]
    by_cases ht : t k = true
    · simp only [ht, true_and, if_true]
      by_cases hs : s = Function.update t k false
      · subst hs; simp [mul_comm]
      · simp [hs, Pi.single_eq_of_ne hs]
    · simp [ht]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp

lemma numOp_single {M : ℕ} (k : Fin M) (t : Conf M) (a : ℂ) :
    numOp k *ᵥ Pi.single t a = if t k = true then Pi.single t a else 0 := by
  unfold numOp
  rw [← Matrix.mulVec_mulVec, ann_single]
  by_cases ht : t k = true
  · simp only [ht, if_true, cre_single, Function.update_self, Bool.false_eq_true, if_false]
    have h1 : Function.update (Function.update t k false) k true = t := by
      funext j; by_cases hj : j = k
      · subst hj; simpa using ht
      · simp [hj]
    rw [h1, jwSign_update_self, ← mul_assoc, jwSign_mul_self, one_mul]
  · simp [ht]



noncomputable def P0op {M : ℕ} (r l : Fin M) : Matrix (Conf M) (Conf M) ℂ :=
  (1 - numOp r) * (1 - numOp l)
noncomputable def P2op {M : ℕ} (r l : Fin M) : Matrix (Conf M) (Conf M) ℂ := numOp r * numOp l
noncomputable def cdop {M : ℕ} (u v : ℂ) (r l : Fin M) : Matrix (Conf M) (Conf M) ℂ :=
  u • cre l + v • cre r
noncomputable def Qop {M : ℕ} (u v : ℂ) (r l : Fin M) : Matrix (Conf M) (Conf M) ℂ :=
  cdop u v r l * P0op r l * (cdop u v r l)ᴴ

lemma fermiProj_zero {N : ℕ} (c : Coeffs N) (σ : Equiv.Perm (Fin N)) (i : Fin N) (x : Fin 2) :
    fermiProj c σ i x .zero = P0op (modeL (σ i)) (modeR i) := rfl
lemma fermiProj_two {N : ℕ} (c : Coeffs N) (σ : Equiv.Perm (Fin N)) (i : Fin N) (x : Fin 2) :
    fermiProj c σ i x .two = P2op (modeL (σ i)) (modeR i) := rfl
lemma fermiProj_one {N : ℕ} (c : Coeffs N) (σ : Equiv.Perm (Fin N)) (i : Fin N) (x : Fin 2)
    (s : Bool) : fermiProj c σ i x (Outcome.one s) =
      Qop (c.u i x s) (c.v i x s) (modeL (σ i)) (modeR i) := by
  cases s <;> rfl

lemma one_sub_numOp_single {M : ℕ} (k : Fin M) (t : Conf M) (a : ℂ) :
    (1 - numOp k) *ᵥ Pi.single t a = if t k = true then 0 else Pi.single t a := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, numOp_single]
  split_ifs <;> simp

lemma P0op_single {M : ℕ} (r l : Fin M) (t : Conf M) (a : ℂ) :
    P0op r l *ᵥ Pi.single t a = if t r = true ∨ t l = true then 0 else Pi.single t a := by
  unfold P0op
  rw [← Matrix.mulVec_mulVec, one_sub_numOp_single]
  by_cases hl : t l = true
  · simp [hl]
  · rw [if_neg hl, one_sub_numOp_single]
    simp [hl]

lemma P2op_single {M : ℕ} (r l : Fin M) (t : Conf M) (a : ℂ) :
    P2op r l *ᵥ Pi.single t a = if t r = true ∧ t l = true then Pi.single t a else 0 := by
  unfold P2op
  rw [← Matrix.mulVec_mulVec, numOp_single]
  by_cases hl : t l = true
  · simp only [hl, if_true, numOp_single, and_true]
  · simp [hl]

lemma cdop_conjTranspose {M : ℕ} (u v : ℂ) (r l : Fin M) :
    (cdop u v r l)ᴴ = star u • ann l + star v • ann r := by
  simp [cdop, cre, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]

lemma Qop_mulVec {M : ℕ} (u v : ℂ) (r l : Fin M) (w : Conf M → ℂ) :
    Qop u v r l *ᵥ w = (u • cre l + v • cre r) *ᵥ (P0op r l *ᵥ
      ((star u • ann l + star v • ann r) *ᵥ w)) := by
  unfold Qop
  rw [cdop_conjTranspose, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rfl

lemma vacuum_eq {M : ℕ} : (vacuum : Conf M → ℂ) = Pi.single (fun _ => false) 1 := by
  funext s; simp [vacuum, Pi.single_apply]

end B1F


namespace B1F

lemma wABC_0 : wABC 0 = 2 := by decide
lemma wABC_1 : wABC 1 = 0 := by decide
lemma wABC_2 : wABC 2 = 1 := by decide

lemma Qop_single {M : ℕ} (u v : ℂ) (r l : Fin M) (t : Conf M) (a : ℂ) :
    Qop u v r l *ᵥ Pi.single t a = (u • cre l + v • cre r) *ᵥ (P0op r l *ᵥ
      (star u • (ann l *ᵥ Pi.single t a) + star v • (ann r *ᵥ Pi.single t a))) := by
  rw [Qop_mulVec, Matrix.add_mulVec (star u • ann l) (star v • ann r), Matrix.smul_mulVec,
    Matrix.smul_mulVec]

end B1F


namespace B1F

/-! ### Reduction of sums over outcomes to operator sums -/

def e3 : (Fin 3 → Outcome) ≃ Outcome × Outcome × Outcome where
  toFun a := (a 0, a 1, a 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

lemma sum_pi3 {β : Type*} [AddCommMonoid β] (q : Fin 3 → Outcome → Prop)
    [∀ i, DecidablePred (q i)] (f : (Fin 3 → Outcome) → β) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Outcome => ∀ i, q i (a i)), f a =
      ∑ a0 ∈ Finset.univ.filter (q 0), ∑ a1 ∈ Finset.univ.filter (q 1),
        ∑ a2 ∈ Finset.univ.filter (q 2), f ![a0, a1, a2] := by
  rw [Finset.sum_filter]
  rw [Fintype.sum_equiv e3 (fun a => if ∀ i, q i (a i) then f a else 0)
    (fun p => if ∀ i, q i (![p.1, p.2.1, p.2.2] i) then f ![p.1, p.2.1, p.2.2] else 0)
    (fun a => by simp only [e3, Equiv.coe_fn_mk]; rw [← e3.left_inv a]; rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_filter, Fin.forall_fin_succ, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  apply Finset.sum_congr rfl; intro a0 _
  by_cases h0 : q 0 a0
  · simp only [h0, true_and, if_true]
    apply Finset.sum_congr rfl; intro a1 _
    by_cases h1 : q 1 a1
    · simp only [h1, true_and, if_true]
      apply Finset.sum_congr rfl; intro a2 _
      simp
    · simp [h1]
  · simp [h0]

lemma fermiProb_eq (c : Coeffs 3) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → Outcome)
    (x : Fin 3 → Fin 2) : fermiProb c σ a x =
      (star (fermiState 3) ⬝ᵥ ((fermiProj c σ 0 (x 0) (a 0) * (fermiProj c σ 1 (x 1) (a 1) *
        (fermiProj c σ 2 (x 2) (a 2) * 1))) *ᵥ fermiState 3)).re := by
  simp [fermiProb, List.ofFn_succ]

lemma B_sum (ψ : Conf (2 * 3) → ℂ) (S0 S1 S2 : Finset Outcome)
    (F0 F1 F2 : Outcome → Matrix (Conf (2 * 3)) (Conf (2 * 3)) ℂ) :
    ∑ a0 ∈ S0, ∑ a1 ∈ S1, ∑ a2 ∈ S2, (star ψ ⬝ᵥ ((F0 a0 * (F1 a1 * (F2 a2 * 1))) *ᵥ ψ)).re
    = (star ψ ⬝ᵥ (((∑ a ∈ S0, F0 a) * ((∑ a ∈ S1, F1 a) * ((∑ a ∈ S2, F2 a) * 1))) *ᵥ ψ)).re := by
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  calc _ = ∑ a0 ∈ S0, ∑ a2 ∈ S2, ∑ a1 ∈ S1,
        (star ψ ⬝ᵥ (F0 a0 * (F1 a1 * (F2 a2 * 1))) *ᵥ ψ).re :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ a2 ∈ S2, ∑ a0 ∈ S0, ∑ a1 ∈ S1,
        (star ψ ⬝ᵥ (F0 a0 * (F1 a1 * (F2 a2 * 1))) *ᵥ ψ).re := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)

/-- The generic reduction: a sum of fermionic probabilities over a product set of outcomes is
the expectation of the product of the partial operator sums. -/
lemma fermi_sum (c : Coeffs 3) (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → Fin 2)
    (q : Fin 3 → Outcome → Prop) [∀ i, DecidablePred (q i)] :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Outcome => ∀ i, q i (a i)), fermiProb c σ a x =
      (star (fermiState 3) ⬝ᵥ
        (((∑ a ∈ Finset.univ.filter (q 0), fermiProj c σ 0 (x 0) a) *
          ((∑ a ∈ Finset.univ.filter (q 1), fermiProj c σ 1 (x 1) a) *
            ((∑ a ∈ Finset.univ.filter (q 2), fermiProj c σ 2 (x 2) a) * 1))) *ᵥ
          fermiState 3)).re := by
  rw [sum_pi3, ← B_sum]
  simp only [fermiProb_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rfl

end B1F

namespace B1F

/-! ### Token-number operators -/

def tk {M : ℕ} (t : Conf M) (r l : Fin M) : ℕ := (if t r = true then 1 else 0) + (if t l = true then 1 else 0)

noncomputable def tokOp {M : ℕ} (r l : Fin M) (n : ℕ) : Matrix (Conf M) (Conf M) ℂ :=
  Matrix.diagonal fun t => if tk t r l = n then 1 else 0

lemma mat_ext_single {M : ℕ} {A B : Matrix (Conf M) (Conf M) ℂ}
    (h : ∀ t, A *ᵥ Pi.single t 1 = B *ᵥ Pi.single t 1) : A = B := by
  ext s t
  have := congrFun (h t) s
  simpa [Matrix.mulVec_single] using this

lemma tokOp_single {M : ℕ} (r l : Fin M) (n : ℕ) (t : Conf M) (a : ℂ) :
    tokOp r l n *ᵥ Pi.single t a = Pi.single t ((if tk t r l = n then 1 else 0) * a) := by
  unfold tokOp; rw [Matrix.diagonal_mulVec_single]

lemma P0op_eq {M : ℕ} (r l : Fin M) : P0op r l = tokOp r l 0 := by
  apply mat_ext_single; intro t
  rw [P0op_single, tokOp_single]
  cases h1 : t r <;> cases h2 : t l <;> simp [tk, h1, h2]

lemma P2op_eq {M : ℕ} (r l : Fin M) : P2op r l = tokOp r l 2 := by
  apply mat_ext_single; intro t
  rw [P2op_single, tokOp_single]
  cases h1 : t r <;> cases h2 : t l <;> simp [tk, h1, h2]

lemma tokOp_sum {M : ℕ} (r l : Fin M) : tokOp r l 0 + tokOp r l 1 + tokOp r l 2 = 1 := by
  apply mat_ext_single; intro t
  simp only [Matrix.add_mulVec, tokOp_single, Matrix.one_mulVec, ← Pi.single_add]
  congr 1
  cases h1 : t r <;> cases h2 : t l <;> simp [tk, h1, h2]

lemma Qop_single_l {M : ℕ} (u v : ℂ) (r l : Fin M) (hrl : r ≠ l) (t : Conf M)
    (hl : t l = true) (hr : t r = false) :
    Qop u v r l *ᵥ Pi.single t 1 = (star u * u) • Pi.single t 1 +
      (star u * v * (jwSign t l * jwSign (Function.update t l false) r)) •
        Pi.single (Function.update (Function.update t l false) r true) 1 := by
  have hlr : l ≠ r := fun h => hrl h.symm
  have h1 : Function.update (Function.update t l false) l true = t := by
    funext j; by_cases hj : j = l
    · subst hj; simp [hl]
    · simp [hj]
  rw [Qop_single, ann_single, ann_single]
  simp only [hl, hr, if_true, Bool.false_eq_true, if_false, smul_zero, add_zero]
  rw [Matrix.mulVec_smul, P0op_single]
  simp only [Function.update_apply, if_neg hrl, hr, if_true, Bool.false_eq_true, if_false,
    or_self, ite_false]
  rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    cre_single, cre_single]
  simp only [Function.update_apply, if_true, if_neg hrl, hr, Bool.false_eq_true, if_false]
  rw [h1, jwSign_update_self]; simp only [mul_one, jwSign_mul_self]
  funext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

lemma Qop_single_r {M : ℕ} (u v : ℂ) (r l : Fin M) (hrl : r ≠ l) (t : Conf M)
    (hl : t l = false) (hr : t r = true) :
    Qop u v r l *ᵥ Pi.single t 1 = (star v * v) • Pi.single t 1 +
      (star v * u * (jwSign t r * jwSign (Function.update t r false) l)) •
        Pi.single (Function.update (Function.update t r false) l true) 1 := by
  have hlr : l ≠ r := fun h => hrl h.symm
  have h1 : Function.update (Function.update t r false) r true = t := by
    funext j; by_cases hj : j = r
    · subst hj; simp [hr]
    · simp [hj]
  rw [Qop_single, ann_single, ann_single]
  simp only [hl, hr, if_true, Bool.false_eq_true, if_false, smul_zero, zero_add]
  rw [Matrix.mulVec_smul, P0op_single]
  simp only [Function.update_apply, if_neg hlr, hl, if_true, Bool.false_eq_true, if_false,
    or_self, ite_false]
  rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    cre_single, cre_single]
  simp only [Function.update_apply, if_true, if_neg hlr, hl, Bool.false_eq_true, if_false]
  rw [h1, jwSign_update_self]; simp only [mul_one, jwSign_mul_self]
  funext s
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> ring

lemma Qop_single_eq {M : ℕ} (u v : ℂ) (r l : Fin M) (hrl : r ≠ l) (t : Conf M) (h : t l = t r) :
    Qop u v r l *ᵥ Pi.single t 1 = 0 := by
  rw [Qop_single, ann_single, ann_single]
  cases hl : t l <;> rw [hl] at h
  · simp only [Bool.false_eq_true, if_false, ← h, smul_zero, add_zero, Matrix.mulVec_zero]
  · simp only [if_true, ← h, Matrix.mulVec_smul, Matrix.mulVec_add, P0op_single]
    have hlr : l ≠ r := fun e => hrl e.symm
    simp [Function.update_apply, hl, ← h, hrl, hlr]


lemma star_mul_self_add (u v : ℂ) (hn : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) : star u * u + star v * v = 1 := by
  have h1 : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : star v * v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, ← Complex.ofReal_add, hn, Complex.ofReal_one]

lemma Qop_pair {M : ℕ} (u v u' v' : ℂ) (r l : Fin M) (hrl : r ≠ l) (hu : u' = conj v)
    (hv : v' = -conj u) (hn : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    Qop u v r l + Qop u' v' r l = tokOp r l 1 := by
  have hn' := star_mul_self_add u v hn
  apply mat_ext_single; intro t
  rw [Matrix.add_mulVec, tokOp_single]
  subst hu hv
  have e1 : star ((starRingEnd ℂ) v) = v := by simp
  have e2 : star (-(starRingEnd ℂ) u) = -u := by simp
  cases hl : t l <;> cases hr : t r
  · rw [Qop_single_eq _ _ _ _ hrl t (by rw [hl, hr]), Qop_single_eq _ _ _ _ hrl t (by rw [hl, hr])]
    simp [tk, hl, hr]
  · rw [Qop_single_r _ _ _ _ hrl t hl hr, Qop_single_r _ _ _ _ hrl t hl hr]
    simp only [tk, hl, hr, if_true, Bool.false_eq_true, if_false, add_zero, zero_add, e2]
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp only [Complex.star_def] at hn' ⊢ <;> first | ring1 | linear_combination hn'
  · rw [Qop_single_l _ _ _ _ hrl t hl hr, Qop_single_l _ _ _ _ hrl t hl hr]
    simp only [tk, hl, hr, if_true, Bool.false_eq_true, if_false, add_zero, zero_add, e1]
    funext s
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp only [Complex.star_def] at hn' ⊢ <;> first | ring1 | linear_combination hn'
  · rw [Qop_single_eq _ _ _ _ hrl t (by rw [hl, hr]), Qop_single_eq _ _ _ _ hrl t (by rw [hl, hr])]
    simp [tk, hl, hr]


lemma sum_outcome {β : Type*} [AddCommMonoid β] (p : Outcome → Prop) [DecidablePred p]
    (F : Outcome → β) :
    ∑ a ∈ Finset.univ.filter p, F a =
      (if p .zero then F .zero else 0) + (if p .oneMinus then F .oneMinus else 0) +
      (if p .onePlus then F .onePlus else 0) + (if p .two then F .two else 0) := by
  rw [Finset.sum_filter]
  show ∑ a ∈ ({.zero, .oneMinus, .onePlus, .two} : Finset Outcome), _ = _
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton]
  simp only [add_assoc]

lemma modeL_ne_modeR {N : ℕ} (θ i : Fin N) : modeL θ ≠ modeR i := by
  intro h; simp only [modeL, modeR, Fin.ext_iff] at h; omega

lemma tokOp_big {M : ℕ} (r l : Fin M) (n : ℕ) (hn : 3 ≤ n) : tokOp r l n = 0 := by
  unfold tokOp
  have : ∀ t : Conf M, tk t r l ≠ n := by
    intro t; unfold tk; split_ifs <;> omega
  simp [this]

lemma Qop_pair_c (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (x : Fin 2) : fermiProj c σ i x .oneMinus + fermiProj c σ i x .onePlus =
      tokOp (modeL (σ i)) (modeR i) 1 := by
  obtain ⟨hn, hu, hv⟩ := hc i x
  rw [add_comm]
  exact Qop_pair _ _ _ _ _ _ (modeL_ne_modeR _ _) hu hv (hn true)

lemma sum_tok (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (x : Fin 2) (V : Finset (Fin 3)) (n : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun o : Outcome => i ∈ V → o.tokens = n), fermiProj c σ i x a =
      if i ∈ V then tokOp (modeL (σ i)) (modeR i) n else 1 := by
  rw [sum_outcome]
  have hpair := Qop_pair_c c hc σ i x
  by_cases hi : i ∈ V
  · simp only [hi, true_imp_iff, if_true, Outcome.tokens]
    rw [fermiProj_zero, fermiProj_two, P0op_eq, P2op_eq]
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · simp
      · simp only [Nat.zero_ne_one, Nat.succ_ne_self, if_false, if_true, zero_add, add_zero,
          OfNat.ofNat_ne_one, OfNat.zero_ne_ofNat]
        rw [hpair]
      · simp
    · rw [tokOp_big _ _ _ h]
      have h0 : (0 : ℕ) ≠ n := by omega
      have h1 : (1 : ℕ) ≠ n := by omega
      have h2 : (2 : ℕ) ≠ n := by omega
      simp [h0, h1, h2]
  · simp only [hi, false_imp_iff, if_true, if_false]
    rw [fermiProj_zero, fermiProj_two, P0op_eq, P2op_eq, add_assoc (tokOp _ _ 0), hpair,
      tokOp_sum]

lemma sum_cond (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3)) (i : Fin 3)
    (x : Fin 2) (V : Finset (Fin 3)) (b : Bool) :
    ∑ a ∈ Finset.univ.filter (fun o : Outcome => i ∈ V → o = Outcome.one b), fermiProj c σ i x a =
      if i ∈ V then Qop (c.u i x b) (c.v i x b) (modeL (σ i)) (modeR i) else 1 := by
  rw [sum_outcome]
  by_cases hi : i ∈ V
  · simp only [hi, true_imp_iff, if_true]
    cases b <;> simp [Outcome.one, fermiProj_one] <;> rfl
  · simp only [hi, false_imp_iff, if_true, if_false]
    rw [fermiProj_zero, fermiProj_two, P0op_eq, P2op_eq, add_assoc (tokOp _ _ 0),
      Qop_pair_c c hc σ i x, tokOp_sum]


noncomputable def Dop (σ : Equiv.Perm (Fin 3)) (V : Finset (Fin 3)) (k : Fin 3 → ℕ) (i : Fin 3) :
    Matrix (Conf (2 * 3)) (Conf (2 * 3)) ℂ :=
  if i ∈ V then tokOp (modeL (σ i)) (modeR i) (k i) else 1

noncomputable def Cop (c : Coeffs 3) (σ : Equiv.Perm (Fin 3)) (V : Finset (Fin 3)) (s : Fin 3 → Bool)
    (x : Fin 3 → Fin 2) (i : Fin 3) : Matrix (Conf (2 * 3)) (Conf (2 * 3)) ℂ :=
  if i ∈ V then Qop (c.u i (x i) (s i)) (c.v i (x i) (s i)) (modeL (σ i)) (modeR i) else 1

lemma fermi_coarse (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3))
    (V : Finset (Fin 3)) (k : Fin 3 → ℕ) (x : Fin 3 → Fin 2) :
    coarseOn (fermiProb c σ) V k x = (star (fermiState 3) ⬝ᵥ
      ((Dop σ V k 0 * (Dop σ V k 1 * (Dop σ V k 2 * 1))) *ᵥ fermiState 3)).re := by
  unfold coarseOn
  rw [fermi_sum c σ x (fun i o => i ∈ V → o.tokens = k i)]
  simp only [sum_tok c hc, Dop]

lemma fermi_cond (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3))
    (V : Finset (Fin 3)) (s : Fin 3 → Bool) (x : Fin 3 → Fin 2) :
    oneOutcomeOn (fermiProb c σ) V s x = (star (fermiState 3) ⬝ᵥ
      ((Cop c σ V s x 0 * (Cop c σ V s x 1 * (Cop c σ V s x 2 * 1))) *ᵥ fermiState 3)).re := by
  unfold oneOutcomeOn
  rw [fermi_sum c σ x (fun i o => i ∈ V → o = Outcome.one (s i))]
  simp only [sum_cond c hc, Cop]

end B1F


namespace B1F

noncomputable def S0 : Conf (2 * 3) → ℂ :=
  (List.ofFn fun θ : Fin 3 => cre (modeL θ) + cre (modeR θ)).prod *ᵥ vacuum

lemma fermi_expect (M : Matrix (Conf (2 * 3)) (Conf (2 * 3)) ℂ) :
    star (fermiState 3) ⬝ᵥ (M *ᵥ fermiState 3) = (1 / 8 : ℂ) * (star S0 ⬝ᵥ (M *ᵥ S0)) := by
  have h : fermiState 3 = (((Real.sqrt 2)⁻¹ : ℂ) ^ 3) • S0 := rfl
  rw [h, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]
  congr 1
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hs : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 3) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 3 := by
    simp [Complex.conj_ofReal]
  rw [hs, ← mul_pow, ← mul_inv, ← sq, h2]
  norm_num

lemma ind3 (a b d : ℕ) (k : Fin 3 → ℕ) :
    (if a = k 0 then (1:ℂ) else 0) * ((if b = k 1 then 1 else 0) * (if d = k 2 then 1 else 0)) =
      ((if a = k 0 ∧ b = k 1 ∧ d = k 2 then 1 else 0 : ℝ) : ℂ) := by
  by_cases h0 : a = k 0 <;> by_cases h1 : b = k 1 <;> by_cases h2 : d = k 2 <;>
    simp [h0, h1, h2]

lemma vec3_eq (k : Fin 3 → ℕ) (a b d : ℕ) : k = ![a, b, d] ↔ (k 0 = a ∧ k 1 = b ∧ k 2 = d) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2]

lemma tl_ind (k : Fin 3 → ℕ) : threeLoopTokens k = 1 / 8 *
    ((if 2 = k 0 ∧ 1 = k 1 ∧ 0 = k 2 then 1 else 0) + (if 2 = k 0 ∧ 0 = k 1 ∧ 1 = k 2 then 1 else 0) +
     (if 1 = k 0 ∧ 2 = k 1 ∧ 0 = k 2 then 1 else 0) + (if 0 = k 0 ∧ 2 = k 1 ∧ 1 = k 2 then 1 else 0) +
     (if 0 = k 0 ∧ 1 = k 1 ∧ 2 = k 2 then 1 else 0) + (if 1 = k 0 ∧ 0 = k 1 ∧ 2 = k 2 then 1 else 0) +
     2 * (if 1 = k 0 ∧ 1 = k 1 ∧ 1 = k 2 then 1 else 0)) := by
  unfold threeLoopTokens
  simp only [vec3_eq]
  generalize k 0 = p; generalize k 1 = q; generalize k 2 = r
  by_cases h1 : p = 2 ∧ q = 1 ∧ r = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h1; norm_num
  by_cases h2 : p = 2 ∧ q = 0 ∧ r = 1
  · obtain ⟨rfl, rfl, rfl⟩ := h2; norm_num
  by_cases h3 : p = 1 ∧ q = 2 ∧ r = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h3; norm_num
  by_cases h4 : p = 0 ∧ q = 2 ∧ r = 1
  · obtain ⟨rfl, rfl, rfl⟩ := h4; norm_num
  by_cases h5 : p = 0 ∧ q = 1 ∧ r = 2
  · obtain ⟨rfl, rfl, rfl⟩ := h5; norm_num
  by_cases h6 : p = 1 ∧ q = 0 ∧ r = 2
  · obtain ⟨rfl, rfl, rfl⟩ := h6; norm_num
  by_cases h7 : p = 1 ∧ q = 1 ∧ r = 1
  · obtain ⟨rfl, rfl, rfl⟩ := h7; norm_num
  have e : ∀ {a b d : ℕ}, (a = p ∧ b = q ∧ d = r) ↔ (p = a ∧ q = b ∧ r = d) := by
    intros; constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h.symm, h'.symm, h''.symm⟩
  simp only [e, h1, h2, h3, h4, h5, h6, h7, if_false, or_self]; norm_num

lemma tw_ind (a b : ℕ) : twoLoopTokens a b = 1 / 8 *
    (4 * (if 1 = a ∧ 1 = b then 1 else 0) + 2 * (if 2 = a ∧ 0 = b then 1 else 0) +
      2 * (if 0 = a ∧ 2 = b then 1 else 0)) := by
  unfold twoLoopTokens
  by_cases h1 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h1; norm_num
  by_cases h2 : a = 2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h2; norm_num
  by_cases h3 : a = 0 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h3; norm_num
  have e : ∀ {p q : ℕ}, (p = a ∧ q = b) ↔ (a = p ∧ b = q) := by
    intros; constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'.symm⟩
  simp only [e, h1, h2, h3, if_false, or_self]; norm_num

lemma ind2 (a b : ℕ) (k0 k1 : ℕ) :
    (if a = k0 then (1:ℂ) else 0) * (if b = k1 then 1 else 0) =
      ((if a = k0 ∧ b = k1 then 1 else 0 : ℝ) : ℂ) := by
  by_cases h0 : a = k0 <;> by_cases h1 : b = k1 <;> simp [h0, h1]

lemma ind1 (a : ℕ) (k0 : ℕ) :
    (if a = k0 then (1:ℂ) else 0) = ((if a = k0 then 1 else 0 : ℝ) : ℂ) := by
  by_cases h0 : a = k0 <;> simp [h0]

end B1F


namespace B1F

lemma wACB_0 : wACB 0 = 1 := by decide
lemma wACB_1 : wACB 1 = 2 := by decide
lemma wACB_2 : wACB 2 = 0 := by decide

lemma re_eighth (z : ℝ) : ((1 / 8 : ℂ) * (z : ℂ)).re = 1 / 8 * z := by
  rw [show (1/8 : ℂ) = ((1/8 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]

lemma fc_ABC (k : Fin 3 → ℕ) : (star (fermiState 3) ⬝ᵥ ((Dop wABC Finset.univ k 0 *
    (Dop wABC Finset.univ k 1 * (Dop wABC Finset.univ k 2 * 1))) *ᵥ fermiState 3)).re =
      threeLoopTokens k := by
  rw [fermi_expect]
  simp only [Dop, Finset.mem_univ, if_true, wABC_0, wABC_1, wABC_2]
  unfold S0
  simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, ind3]
  rw [tl_ind]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, re_eighth]
  ring

lemma fc_ACB (k : Fin 3 → ℕ) : (star (fermiState 3) ⬝ᵥ ((Dop wACB Finset.univ k 0 *
    (Dop wACB Finset.univ k 1 * (Dop wACB Finset.univ k 2 * 1))) *ᵥ fermiState 3)).re =
      threeLoopTokens k := by
  rw [fermi_expect]
  simp only [Dop, Finset.mem_univ, if_true, wACB_0, wACB_1, wACB_2]
  unfold S0
  simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, ind3]
  rw [tl_ind]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, re_eighth]
  ring

lemma swap01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
lemma swap01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
lemma swap01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
lemma swap02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
lemma swap02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
lemma swap02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
lemma swap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
lemma swap12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
lemma swap12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide

lemma fc_01 (k : Fin 3 → ℕ) : (star (fermiState 3) ⬝ᵥ ((Dop (Equiv.swap 0 1) {0, 1} k 0 *
    (Dop (Equiv.swap 0 1) {0, 1} k 1 * (Dop (Equiv.swap 0 1) {0, 1} k 2 * 1))) *ᵥ fermiState 3)).re =
      twoLoopTokens (k 0) (k 1) := by
  rw [fermi_expect]
  simp (config := {decide := true}) only [Dop, Finset.mem_insert, Finset.mem_singleton, if_true,
    if_false, swap01_0, swap01_1, swap01_2]
  unfold S0
  simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, ind2]
  rw [tw_ind]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, re_eighth]
  ring

end B1F

namespace B1F

lemma fc_02 (k : Fin 3 → ℕ) : (star (fermiState 3) ⬝ᵥ ((Dop (Equiv.swap (0:Fin 3) 2) {(0:Fin 3), 2} k 0 *
    (Dop (Equiv.swap (0:Fin 3) 2) {(0:Fin 3), 2} k 1 * (Dop (Equiv.swap (0:Fin 3) 2) {(0:Fin 3), 2} k 2 * 1))) *ᵥ fermiState 3)).re =
      twoLoopTokens (k (0:Fin 3)) (k 2) := by
  rw [fermi_expect]
  simp (config := {decide := true}) only [Dop, Finset.mem_insert, Finset.mem_singleton, if_true,
    if_false, swap02_0, swap02_1, swap02_2]
  unfold S0
  simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, ind2]
  rw [tw_ind]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, re_eighth]
  ring

lemma fc_12 (k : Fin 3 → ℕ) : (star (fermiState 3) ⬝ᵥ ((Dop (Equiv.swap (1:Fin 3) 2) {(1:Fin 3), 2} k 0 *
    (Dop (Equiv.swap (1:Fin 3) 2) {(1:Fin 3), 2} k 1 * (Dop (Equiv.swap (1:Fin 3) 2) {(1:Fin 3), 2} k 2 * 1))) *ᵥ fermiState 3)).re =
      twoLoopTokens (k (1:Fin 3)) (k 2) := by
  rw [fermi_expect]
  simp (config := {decide := true}) only [Dop, Finset.mem_insert, Finset.mem_singleton, if_true,
    if_false, swap12_0, swap12_1, swap12_2]
  unfold S0
  simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, ind2]
  rw [tw_ind]
  simp only [← Complex.ofReal_add, ← Complex.ofReal_mul, re_eighth]
  ring

lemma star_mul_self_eq (P : ℂ) : star P * P = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma fq_ABC (u0 v0 u1 v1 u2 v2 : ℂ) : (star (fermiState 3) ⬝ᵥ ((Qop u0 v0 (modeL (wABC 0)) (modeR 0) *
    (Qop u1 v1 (modeL (wABC 1)) (modeR 1) * (Qop u2 v2 (modeL (wABC 2)) (modeR 2) * 1))) *ᵥ
      fermiState 3)).re = 1 / 8 * ‖u0 * u1 * u2 + v0 * v1 * v2‖ ^ 2 := by
  have key : star S0 ⬝ᵥ ((Qop u0 v0 (modeL (wABC 0)) (modeR 0) *
    (Qop u1 v1 (modeL (wABC 1)) (modeR 1) * (Qop u2 v2 (modeL (wABC 2)) (modeR 2) * 1))) *ᵥ S0) =
      star (u0 * u1 * u2 + v0 * v1 * v2) * (u0 * u1 * u2 + v0 * v1 * v2) := by
    simp only [wABC_0, wABC_1, wABC_2]
    unfold S0
    simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, Qop_single, ann_single, P0op_single]
    simp only [star_mul, star_add]
    ring
  rw [fermi_expect, key, star_mul_self_eq, re_eighth]

lemma fq_ACB (u0 v0 u1 v1 u2 v2 : ℂ) : (star (fermiState 3) ⬝ᵥ ((Qop u0 v0 (modeL (wACB 0)) (modeR 0) *
    (Qop u1 v1 (modeL (wACB 1)) (modeR 1) * (Qop u2 v2 (modeL (wACB 2)) (modeR 2) * 1))) *ᵥ
      fermiState 3)).re = 1 / 8 * ‖u0 * u1 * u2 + v0 * v1 * v2‖ ^ 2 := by
  have key : star S0 ⬝ᵥ ((Qop u0 v0 (modeL (wACB 0)) (modeR 0) *
    (Qop u1 v1 (modeL (wACB 1)) (modeR 1) * (Qop u2 v2 (modeL (wACB 2)) (modeR 2) * 1))) *ᵥ S0) =
      star (u0 * u1 * u2 + v0 * v1 * v2) * (u0 * u1 * u2 + v0 * v1 * v2) := by
    simp only [wACB_0, wACB_1, wACB_2]
    unfold S0
    simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, Qop_single, ann_single, P0op_single]
    simp only [star_mul, star_add]
    ring
  rw [fermi_expect, key, star_mul_self_eq, re_eighth]

lemma re_quarter (z : ℝ) : ((1 / 8 : ℂ) * (2 * (z : ℂ))).re = 1 / 4 * z := by
  rw [show (1/8 : ℂ) * (2 * (z : ℂ)) = ((1/4 * z : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]

lemma fq_01 (u0 v0 u1 v1 : ℂ) : (star (fermiState 3) ⬝ᵥ ((Qop u0 v0 (modeL (Equiv.swap (0:Fin 3) 1 0)) (modeR 0) *
    (Qop u1 v1 (modeL (Equiv.swap (0:Fin 3) 1 1)) (modeR 1) * (1 * 1))) *ᵥ fermiState 3)).re =
      1 / 4 * ‖u0 * u1 - v0 * v1‖ ^ 2 := by
  have key : star S0 ⬝ᵥ ((Qop u0 v0 (modeL (Equiv.swap (0:Fin 3) 1 0)) (modeR 0) *
    (Qop u1 v1 (modeL (Equiv.swap (0:Fin 3) 1 1)) (modeR 1) * (1 * 1))) *ᵥ S0) =
      2 * (star (u0 * u1 - v0 * v1) * (u0 * u1 - v0 * v1)) := by
    simp only [swap01_0, swap01_1, swap01_2]
    unfold S0
    simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, Qop_single, ann_single, P0op_single]
    simp only [star_mul, star_sub]
    ring
  rw [fermi_expect, key, star_mul_self_eq, re_quarter]

lemma fq_02 (u0 v0 u2 v2 : ℂ) : (star (fermiState 3) ⬝ᵥ ((Qop u0 v0 (modeL (Equiv.swap (0:Fin 3) 2 0)) (modeR 0) *
    (1 * (Qop u2 v2 (modeL (Equiv.swap (0:Fin 3) 2 2)) (modeR 2) * 1))) *ᵥ fermiState 3)).re =
      1 / 4 * ‖u0 * u2 - v0 * v2‖ ^ 2 := by
  have key : star S0 ⬝ᵥ ((Qop u0 v0 (modeL (Equiv.swap (0:Fin 3) 2 0)) (modeR 0) *
    (1 * (Qop u2 v2 (modeL (Equiv.swap (0:Fin 3) 2 2)) (modeR 2) * 1))) *ᵥ S0) =
      2 * (star (u0 * u2 - v0 * v2) * (u0 * u2 - v0 * v2)) := by
    simp only [swap02_0, swap02_1, swap02_2]
    unfold S0
    simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, Qop_single, ann_single, P0op_single]
    simp only [star_mul, star_sub]
    ring
  rw [fermi_expect, key, star_mul_self_eq, re_quarter]

lemma fq_12 (u1 v1 u2 v2 : ℂ) : (star (fermiState 3) ⬝ᵥ ((1 *
    (Qop u1 v1 (modeL (Equiv.swap (1:Fin 3) 2 1)) (modeR 1) *
      (Qop u2 v2 (modeL (Equiv.swap (1:Fin 3) 2 2)) (modeR 2) * 1))) *ᵥ fermiState 3)).re =
      1 / 4 * ‖u1 * u2 - v1 * v2‖ ^ 2 := by
  have key : star S0 ⬝ᵥ ((1 * (Qop u1 v1 (modeL (Equiv.swap (1:Fin 3) 2 1)) (modeR 1) *
      (Qop u2 v2 (modeL (Equiv.swap (1:Fin 3) 2 2)) (modeR 2) * 1))) *ᵥ S0) =
      2 * (star (u1 * u2 - v1 * v2) * (u1 * u2 - v1 * v2)) := by
    simp only [swap12_0, swap12_1, swap12_2]
    unfold S0
    simp (config := {decide := true}) only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    ← Matrix.mulVec_mulVec, Matrix.one_mulVec, Matrix.add_mulVec, vacuum_eq, cre_single,
    Matrix.mulVec_add, jwSign_ite, modeL, modeR, Function.update_apply, if_true, if_false,
    mul_one, one_mul, Matrix.mulVec_zero, add_zero, zero_add, Fin.val_succ, Fin.val_zero,
    Matrix.mulVec_smul, tokOp_single, tk, smul_zero, Matrix.smul_mulVec,
    star_smul, star_add, ← Pi.single_star, star_one, smul_dotProduct, dotProduct_smul, add_dotProduct,
    dotProduct_add, single_dotProduct, Pi.single_apply, smul_eq_mul, zero_dotProduct, dotProduct_zero,
    mul_zero, zero_mul, Nat.reduceAdd, Qop_single, ann_single, P0op_single]
    simp only [star_mul, star_sub]
    ring
  rw [fermi_expect, key, star_mul_self_eq, re_quarter]

end B1F

namespace B1Q

abbrev X := Fin 2 × Fin 2

lemma toL2_apply_fin {α : Type*} [Finite α] (g : α → ℂ) (p : α) :
    (toL2 g : α → ℂ) p = g p := by
  unfold toL2
  rw [dif_pos (Memℓp.all g)]

lemma inner_L2_fin {α : Type*} [Fintype α] (x y : L2 α) :
    inner ℂ x y = ∑ a, star ((x : α → ℂ) a) * (y : α → ℂ) a := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  congr 1; ext a
  simp [mul_comm]

lemma rankOne_toL2 {β : Type*} [Fintype β] (m w : β → ℂ) (p : β) :
    (rankOneProj (toL2 m) (toL2 w) : β → ℂ) p = (∑ z, star (m z) * w z) * m p := by
  simp only [rankOneProj, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [lp.coeFn_smul, Pi.smul_apply, inner_L2_fin]
  simp only [toL2_apply_fin, smul_eq_mul]

lemma liftAt_rank (i : Fin 3) (m : X → ℂ) (v : (Fin 3 → X) → ℂ) (f : Fin 3 → X) :
    liftAt (Z := fun _ => X) i (rankOneProj (toL2 m)) v f =
      (∑ z, star (m z) * v (Function.update f i z)) * m (f i) := by
  unfold liftAt
  rw [rankOne_toL2]

lemma upd3 (f : Fin 3 → X) (z0 z1 z2 : X) :
    Function.update (Function.update (Function.update f 0 z0) 1 z1) 2 z2 = ![z0, z1, z2] := by
  funext i; fin_cases i <;> simp [Function.update_apply]

/-- The amplitude `⟨m₀ ⊗ m₁ ⊗ m₂, v⟩`. -/
noncomputable def amp (m0 m1 m2 : X → ℂ) (v : (Fin 3 → X) → ℂ) : ℂ :=
  ∑ z0, ∑ z1, ∑ z2, star (m0 z0) * (star (m1 z1) * (star (m2 z2) * v ![z0, z1, z2]))

lemma applyParties_rank (m : Fin 3 → X → ℂ) (v : (Fin 3 → X) → ℂ) (f : Fin 3 → X) :
    applyParties (Z := fun _ => X) (fun i => rankOneProj (toL2 (m i))) v f =
      amp (m 0) (m 1) (m 2) v * (m 0 (f 0) * (m 1 (f 1) * m 2 (f 2))) := by
  unfold applyParties
  have hl : List.finRange 3 = [0, 1, 2] := by decide
  rw [hl]
  simp only [List.foldr_cons, List.foldr_nil]
  rw [liftAt_rank]
  simp only [liftAt_rank, Function.update_apply]
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide, if_false, if_true]
  unfold amp
  simp only [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro z0 _
  apply Finset.sum_congr rfl; intro z1 _
  apply Finset.sum_congr rfl; intro z2 _
  have := upd3 f z0 z1 z2
  rw [this]
  ring


noncomputable def mvec (c : Coeffs 3) (i : Fin 3) (x : Fin 2) : Outcome → X → ℂ
  | .zero => fun p => if p = (0, 0) then 1 else 0
  | .two => fun p => if p = (1, 1) then 1 else 0
  | .onePlus => fun p => if p = (0, 1) then c.u i x true else if p = (1, 0) then c.v i x true else 0
  | .oneMinus => fun p => if p = (0, 1) then c.u i x false else if p = (1, 0) then c.v i x false else 0

lemma meas_eq (φ : Fin 3 → ℝ) (c : Coeffs 3) (i θ : Fin 3) (x : Fin 2) (a : Outcome) :
    (qubitStrategy φ c).meas i θ x a = rankOneProj (toL2 (mvec c i x a)) := by
  cases a <;> rfl

noncomputable def Psi (φ : Fin 3 → ℝ) (c : Coeffs 3) (σ : Equiv.Perm (Fin 3)) :
    (Fin 3 → X) → ℂ :=
  (qubitStrategy φ c).globalState σ

def e3X : (Fin 3 → X) ≃ X × X × X where
  toFun a := (a 0, a 1, a 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

lemma sum_fun3 (g0 g1 g2 : X → ℝ) :
    ∑ f : Fin 3 → X, g0 (f 0) * (g1 (f 1) * g2 (f 2)) = (∑ z, g0 z) * ((∑ z, g1 z) * ∑ z, g2 z) := by
  have := (Fintype.prod_sum (fun (i : Fin 3) (z : X) => (![g0, g1, g2] i) z)).symm
  simp only [Fin.prod_univ_three] at this
  simpa [mul_assoc] using this

lemma qprob_eq (φ : Fin 3 → ℝ) (c : Coeffs 3) (σ : Equiv.Perm (Fin 3)) (a : Fin 3 → Outcome)
    (x : Fin 3 → Fin 2) : (qubitStrategy φ c).prob σ a x =
      ‖amp (mvec c 0 (x 0) (a 0)) (mvec c 1 (x 1) (a 1)) (mvec c 2 (x 2) (a 2)) (Psi φ c σ)‖ ^ 2 *
      ((∑ z, ‖mvec c 0 (x 0) (a 0) z‖ ^ 2) * ((∑ z, ‖mvec c 1 (x 1) (a 1) z‖ ^ 2) *
        (∑ z, ‖mvec c 2 (x 2) (a 2) z‖ ^ 2))) := by
  unfold LocalQStrategy.prob
  rw [show (fun i => (qubitStrategy φ c).meas i (σ i) (x i) (a i)) =
    fun i => rankOneProj (toL2 (mvec c i (x i) (a i))) from funext fun i => meas_eq _ _ _ _ _ _]
  change (∑' f : Fin 3 → X, ‖applyParties (Z := fun _ => X)
    (fun i => rankOneProj (toL2 (mvec c i (x i) (a i)))) (Psi φ c σ) f‖ ^ 2) = _
  rw [tsum_fintype]
  simp only [applyParties_rank, norm_mul, mul_pow]
  rw [← Finset.mul_sum]
  congr 1
  exact sum_fun3 (fun z => ‖mvec c 0 (x 0) (a 0) z‖ ^ 2) (fun z => ‖mvec c 1 (x 1) (a 1) z‖ ^ 2)
    (fun z => ‖mvec c 2 (x 2) (a 2) z‖ ^ 2)

lemma sumX (g : X → ℝ) : ∑ z, g z = g (0, 0) + g (0, 1) + (g (1, 0) + g (1, 1)) := by
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two]

lemma sumX' {β : Type*} [AddCommMonoid β] (g : X → β) :
    ∑ z, g z = g (0, 0) + g (0, 1) + (g (1, 0) + g (1, 1)) := by
  rw [Fintype.sum_prod_type]; simp [Fin.sum_univ_two, add_assoc]

lemma mvec_norm (c : Coeffs 3) (hc : c.SatisfiesB8) (i : Fin 3) (x : Fin 2) (a : Outcome) :
    ∑ z, ‖mvec c i x a z‖ ^ 2 = 1 := by
  rw [sumX]
  obtain ⟨hn, -, -⟩ := hc i x
  cases a <;> simp [mvec]
  · linarith [hn false]
  · linarith [hn true]

lemma qprob_eq' (φ : Fin 3 → ℝ) (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3))
    (a : Fin 3 → Outcome) (x : Fin 3 → Fin 2) : (qubitStrategy φ c).prob σ a x =
      ‖amp (mvec c 0 (x 0) (a 0)) (mvec c 1 (x 1) (a 1)) (mvec c 2 (x 2) (a 2)) (Psi φ c σ)‖ ^ 2 := by
  rw [qprob_eq, mvec_norm c hc, mvec_norm c hc, mvec_norm c hc]; ring


def tq (q : X) : ℕ := q.1.val + q.2.val

def ev (q : X) : X → ℂ := fun p => if p = q then 1 else 0

lemma sum_ev (q : X) (W : X → ℂ) : ∑ z, star (ev q z) * W z = W q := by
  simp [ev]

lemma star_mul_self_eq (P : ℂ) : star P * P = ((‖P‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma star_mul_self_add (u v : ℂ) (hn : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) : star u * u + star v * v = 1 := by
  rw [star_mul_self_eq, star_mul_self_eq, ← Complex.ofReal_add, hn, Complex.ofReal_one]

lemma parseval2 (u v W1 W2 : ℂ) (hn : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    ‖star (conj v) * W1 + star (-conj u) * W2‖ ^ 2 + ‖star u * W1 + star v * W2‖ ^ 2 =
      ‖W1‖ ^ 2 + ‖W2‖ ^ 2 := by
  have hn' := star_mul_self_add u v hn
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_add, ← star_mul_self_eq, ← star_mul_self_eq,
    ← star_mul_self_eq, ← star_mul_self_eq]
  simp only [Complex.star_def, map_add, map_mul, map_neg, Complex.conj_conj] at hn' ⊢
  linear_combination ((starRingEnd ℂ) W1 * W1 + (starRingEnd ℂ) W2 * W2) * hn'

lemma pars_tok (c : Coeffs 3) (hc : c.SatisfiesB8) (i : Fin 3) (x : Fin 2) (W : X → ℂ)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ a ∈ Finset.univ.filter (fun o : Outcome => P o.tokens),
        ‖∑ z, star (mvec c i x a z) * W z‖ ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : X => P (tq q)), ‖W q‖ ^ 2 := by
  obtain ⟨hn, hu, hv⟩ := hc i x
  have e1 : ∑ a ∈ Finset.univ.filter (fun o : Outcome => P o.tokens),
        ‖∑ z, star (mvec c i x a z) * W z‖ ^ 2 =
      (if P 0 then ‖W (0, 0)‖ ^ 2 else 0) +
        (if P 1 then ‖W (0, 1)‖ ^ 2 + ‖W (1, 0)‖ ^ 2 else 0) + (if P 2 then ‖W (1, 1)‖ ^ 2 else 0) := by
    rw [Finset.sum_filter]
    show ∑ a ∈ ({.zero, .oneMinus, .onePlus, .two} : Finset Outcome), _ = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [Outcome.tokens]
    have h1 : ‖∑ z, star (mvec c i x .oneMinus z) * W z‖ ^ 2 +
        ‖∑ z, star (mvec c i x .onePlus z) * W z‖ ^ 2 = ‖W (0, 1)‖ ^ 2 + ‖W (1, 0)‖ ^ 2 := by
      have := parseval2 (c.u i x true) (c.v i x true) (W (0, 1)) (W (1, 0)) (hn true)
      rw [← hu, ← hv] at this
      convert this using 3 <;> simp [mvec, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h0 : ‖∑ z, star (mvec c i x .zero z) * W z‖ ^ 2 = ‖W (0, 0)‖ ^ 2 := by
      simp [mvec, Fintype.sum_prod_type, Fin.sum_univ_two]
    have h2 : ‖∑ z, star (mvec c i x .two z) * W z‖ ^ 2 = ‖W (1, 1)‖ ^ 2 := by
      simp [mvec, Fintype.sum_prod_type, Fin.sum_univ_two]
    rw [h0, h2, ← h1]
    by_cases p0 : P 0 <;> by_cases p1 : P 1 <;> by_cases p2 : P 2 <;> simp [p0, p1, p2] <;> ring
  rw [e1, Finset.sum_filter, sumX']
  simp only [tq, Fin.val_zero, Fin.val_one, Nat.add_zero, Nat.zero_add, Nat.reduceAdd]
  by_cases p0 : P 0 <;> by_cases p1 : P 1 <;> by_cases p2 : P 2 <;> simp [p0, p1, p2] <;> ring


lemma amp_eq' (m0 m1 m2 : X → ℂ) (v : (Fin 3 → X) → ℂ) : amp m0 m1 m2 v =
    ∑ z0, star (m0 z0) * ∑ z1, star (m1 z1) * ∑ z2, star (m2 z2) * v ![z0, z1, z2] := by
  simp only [amp, Finset.mul_sum]

lemma amp_slot0 (m0 m1 m2 : X → ℂ) (v : (Fin 3 → X) → ℂ) :
    amp m0 m1 m2 v = ∑ z, star (m0 z) * amp (ev z) m1 m2 v := by
  simp only [amp_eq', sum_ev]

lemma amp_slot1 (m0 m1 m2 : X → ℂ) (v : (Fin 3 → X) → ℂ) :
    amp m0 m1 m2 v = ∑ z, star (m1 z) * amp m0 (ev z) m2 v := by
  simp only [amp_eq']
  simp only [sum_ev]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z0 _
  apply Finset.sum_congr rfl; intro z1 _
  apply Finset.sum_congr rfl; intro z2 _
  ring

lemma amp_slot2 (m0 m1 m2 : X → ℂ) (v : (Fin 3 → X) → ℂ) :
    amp m0 m1 m2 v = ∑ z, star (m2 z) * amp m0 m1 (ev z) v := by
  simp only [amp_eq']
  simp only [sum_ev]
  simp only [Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z0 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro z1 _
  apply Finset.sum_congr rfl; intro z2 _
  ring

lemma amp_ev (q0 q1 q2 : X) (v : (Fin 3 → X) → ℂ) : amp (ev q0) (ev q1) (ev q2) v = v ![q0, q1, q2] := by
  simp only [amp_eq', sum_ev]

def e3 : (Fin 3 → Outcome) ≃ Outcome × Outcome × Outcome where
  toFun a := (a 0, a 1, a 2)
  invFun p := ![p.1, p.2.1, p.2.2]
  left_inv a := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

lemma sum_pi3 {β : Type*} [AddCommMonoid β] (q : Fin 3 → Outcome → Prop)
    [∀ i, DecidablePred (q i)] (f : (Fin 3 → Outcome) → β) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin 3 → Outcome => ∀ i, q i (a i)), f a =
      ∑ a0 ∈ Finset.univ.filter (q 0), ∑ a1 ∈ Finset.univ.filter (q 1),
        ∑ a2 ∈ Finset.univ.filter (q 2), f ![a0, a1, a2] := by
  rw [Finset.sum_filter]
  rw [Fintype.sum_equiv e3 (fun a => if ∀ i, q i (a i) then f a else 0)
    (fun p => if ∀ i, q i (![p.1, p.2.1, p.2.2] i) then f ![p.1, p.2.1, p.2.2] else 0)
    (fun a => by simp only [e3, Equiv.coe_fn_mk]; rw [← e3.left_inv a]; rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_filter, Fin.forall_fin_succ, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  apply Finset.sum_congr rfl; intro a0 _
  by_cases h0 : q 0 a0
  · simp only [h0, true_and, if_true]
    apply Finset.sum_congr rfl; intro a1 _
    by_cases h1 : q 1 a1
    · simp only [h1, true_and, if_true]
      apply Finset.sum_congr rfl; intro a2 _
      simp
    · simp [h1]
  · simp [h0]


lemma pars0 (c : Coeffs 3) (hc : c.SatisfiesB8) (x : Fin 2) (m1 m2 : X → ℂ) (Ψ : (Fin 3 → X) → ℂ)
    (V : Finset (Fin 3)) (n : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun o : Outcome => 0 ∈ V → o.tokens = n),
        ‖amp (mvec c 0 x a) m1 m2 Ψ‖ ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : X => 0 ∈ V → tq q = n), ‖amp (ev q) m1 m2 Ψ‖ ^ 2 := by
  have := pars_tok c hc 0 x (fun z => amp (ev z) m1 m2 Ψ) (fun m => 0 ∈ V → m = n)
  simp only [← amp_slot0] at this
  exact this

lemma pars1 (c : Coeffs 3) (hc : c.SatisfiesB8) (x : Fin 2) (m0 m2 : X → ℂ) (Ψ : (Fin 3 → X) → ℂ)
    (V : Finset (Fin 3)) (n : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun o : Outcome => 1 ∈ V → o.tokens = n),
        ‖amp m0 (mvec c 1 x a) m2 Ψ‖ ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : X => 1 ∈ V → tq q = n), ‖amp m0 (ev q) m2 Ψ‖ ^ 2 := by
  have := pars_tok c hc 1 x (fun z => amp m0 (ev z) m2 Ψ) (fun m => 1 ∈ V → m = n)
  simp only [← amp_slot1] at this
  exact this

lemma pars2 (c : Coeffs 3) (hc : c.SatisfiesB8) (x : Fin 2) (m0 m1 : X → ℂ) (Ψ : (Fin 3 → X) → ℂ)
    (V : Finset (Fin 3)) (n : ℕ) :
    ∑ a ∈ Finset.univ.filter (fun o : Outcome => 2 ∈ V → o.tokens = n),
        ‖amp m0 m1 (mvec c 2 x a) Ψ‖ ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : X => 2 ∈ V → tq q = n), ‖amp m0 m1 (ev q) Ψ‖ ^ 2 := by
  have := pars_tok c hc 2 x (fun z => amp m0 m1 (ev z) Ψ) (fun m => 2 ∈ V → m = n)
  simp only [← amp_slot2] at this
  exact this

lemma qcoarse (φ : Fin 3 → ℝ) (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3))
    (V : Finset (Fin 3)) (k : Fin 3 → ℕ) (x : Fin 3 → Fin 2) :
    coarseOn ((qubitStrategy φ c).prob σ) V k x =
      ∑ q2 ∈ Finset.univ.filter (fun q : X => 2 ∈ V → tq q = k 2),
        ∑ q1 ∈ Finset.univ.filter (fun q : X => 1 ∈ V → tq q = k 1),
          ∑ q0 ∈ Finset.univ.filter (fun q : X => 0 ∈ V → tq q = k 0),
            ‖Psi φ c σ ![q0, q1, q2]‖ ^ 2 := by
  unfold coarseOn
  rw [sum_pi3 (fun i o => i ∈ V → o.tokens = k i)]
  simp only [qprob_eq' φ c hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  simp only [pars2 c hc]
  rw [Finset.sum_congr rfl (fun a0 _ => Finset.sum_comm)]
  simp only [pars1 c hc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q2 _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro q1 _
  rw [pars0 c hc]
  simp only [amp_ev]


noncomputable def psiv (φ : Fin 3 → ℝ) (θ : Fin 3) (p : X) : ℂ :=
  if p = (0, 1) then ((Real.sqrt 2)⁻¹ : ℂ)
  else if p = (1, 0) then Complex.exp (Complex.I * φ θ) * ((Real.sqrt 2)⁻¹ : ℂ) else 0

lemma Psi_eq (φ : Fin 3 → ℝ) (c : Coeffs 3) (σ : Equiv.Perm (Fin 3)) (g : Fin 3 → X) :
    Psi φ c σ g = psiv φ (σ 0) ((g (σ 0)).2, (g 0).1) * (psiv φ (σ 1) ((g (σ 1)).2, (g 1).1) *
      psiv φ (σ 2) ((g (σ 2)).2, (g 2).1)) := by
  unfold Psi LocalQStrategy.globalState
  rw [Fin.prod_univ_three, mul_assoc]
  simp only [qubitStrategy, toL2_apply_fin]
  rfl

lemma nsq_sqrt2 : ‖((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]; norm_num

lemma nsq_exp_sqrt2 (t : ℝ) : ‖Complex.exp (Complex.I * t) * ((Real.sqrt 2)⁻¹ : ℂ)‖ ^ 2 = 1 / 2 := by
  rw [norm_mul, mul_pow, nsq_sqrt2, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; norm_num

lemma psiv_nsq (φ : Fin 3 → ℝ) (θ : Fin 3) (p : X) :
    ‖psiv φ θ p‖ ^ 2 = if p = (0, 1) ∨ p = (1, 0) then 1 / 2 else 0 := by
  unfold psiv
  by_cases h1 : p = (0, 1)
  · simp [h1, nsq_sqrt2]
  · by_cases h2 : p = (1, 0)
    · simp [h2, nsq_exp_sqrt2]
    · simp [h1, h2]

lemma wABC_0 : wABC 0 = 2 := by decide
lemma wABC_1 : wABC 1 = 0 := by decide
lemma wABC_2 : wABC 2 = 1 := by decide

lemma sum_filter_ind {β : Type*} (P : β → Prop) [DecidablePred P] [Fintype β] (f : β → ℝ) :
    ∑ q ∈ Finset.univ.filter P, f q = ∑ q, (if P q then 1 else 0) * f q := by
  rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro q _; split_ifs <;> simp




lemma wACB_0 : wACB 0 = 1 := by decide
lemma wACB_1 : wACB 1 = 2 := by decide
lemma wACB_2 : wACB 2 = 0 := by decide
lemma swap01_0 : Equiv.swap (0 : Fin 3) 1 0 = 1 := by decide
lemma swap01_1 : Equiv.swap (0 : Fin 3) 1 1 = 0 := by decide
lemma swap01_2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
lemma swap02_0 : Equiv.swap (0 : Fin 3) 2 0 = 2 := by decide
lemma swap02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
lemma swap02_2 : Equiv.swap (0 : Fin 3) 2 2 = 0 := by decide
lemma swap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
lemma swap12_1 : Equiv.swap (1 : Fin 3) 2 1 = 2 := by decide
lemma swap12_2 : Equiv.swap (1 : Fin 3) 2 2 = 1 := by decide

lemma ite_and3 (A B C : Prop) [Decidable A] [Decidable B] [Decidable C] :
    (if A ∧ B ∧ C then (1:ℝ) else 0) = (if A then 1 else 0) * ((if B then 1 else 0) * (if C then 1 else 0)) := by
  by_cases hA : A <;> by_cases hB : B <;> by_cases hC : C <;> simp [hA, hB, hC]

lemma ite_and2 (A B : Prop) [Decidable A] [Decidable B] :
    (if A ∧ B then (1:ℝ) else 0) = (if A then 1 else 0) * (if B then 1 else 0) := by
  by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB]

lemma vec3_eq (k : Fin 3 → ℕ) (a b d : ℕ) : k = ![a, b, d] ↔ (k 0 = a ∧ k 1 = b ∧ k 2 = d) := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h0, h1, h2⟩; funext i; fin_cases i <;> simp [h0, h1, h2]

lemma tl_ind (k : Fin 3 → ℕ) : threeLoopTokens k = 1 / 8 *
    ((if 2 = k 0 ∧ 1 = k 1 ∧ 0 = k 2 then 1 else 0) + (if 2 = k 0 ∧ 0 = k 1 ∧ 1 = k 2 then 1 else 0) +
     (if 1 = k 0 ∧ 2 = k 1 ∧ 0 = k 2 then 1 else 0) + (if 0 = k 0 ∧ 2 = k 1 ∧ 1 = k 2 then 1 else 0) +
     (if 0 = k 0 ∧ 1 = k 1 ∧ 2 = k 2 then 1 else 0) + (if 1 = k 0 ∧ 0 = k 1 ∧ 2 = k 2 then 1 else 0) +
     2 * (if 1 = k 0 ∧ 1 = k 1 ∧ 1 = k 2 then 1 else 0)) := by
  unfold threeLoopTokens
  simp only [vec3_eq]
  generalize k 0 = p; generalize k 1 = q; generalize k 2 = r
  by_cases h1 : p = 2 ∧ q = 1 ∧ r = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h1; norm_num
  by_cases h2 : p = 2 ∧ q = 0 ∧ r = 1
  · obtain ⟨rfl, rfl, rfl⟩ := h2; norm_num
  by_cases h3 : p = 1 ∧ q = 2 ∧ r = 0
  · obtain ⟨rfl, rfl, rfl⟩ := h3; norm_num
  by_cases h4 : p = 0 ∧ q = 2 ∧ r = 1
  · obtain ⟨rfl, rfl, rfl⟩ := h4; norm_num
  by_cases h5 : p = 0 ∧ q = 1 ∧ r = 2
  · obtain ⟨rfl, rfl, rfl⟩ := h5; norm_num
  by_cases h6 : p = 1 ∧ q = 0 ∧ r = 2
  · obtain ⟨rfl, rfl, rfl⟩ := h6; norm_num
  by_cases h7 : p = 1 ∧ q = 1 ∧ r = 1
  · obtain ⟨rfl, rfl, rfl⟩ := h7; norm_num
  have e : ∀ {a b d : ℕ}, (a = p ∧ b = q ∧ d = r) ↔ (p = a ∧ q = b ∧ r = d) := by
    intros; constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h.symm, h'.symm, h''.symm⟩
  simp only [e, h1, h2, h3, h4, h5, h6, h7, if_false, or_self]; norm_num

lemma tw_ind (a b : ℕ) : twoLoopTokens a b = 1 / 8 *
    (4 * (if 1 = a ∧ 1 = b then 1 else 0) + 2 * (if 2 = a ∧ 0 = b then 1 else 0) +
      2 * (if 0 = a ∧ 2 = b then 1 else 0)) := by
  unfold twoLoopTokens
  by_cases h1 : a = 1 ∧ b = 1
  · obtain ⟨rfl, rfl⟩ := h1; norm_num
  by_cases h2 : a = 2 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h2; norm_num
  by_cases h3 : a = 0 ∧ b = 2
  · obtain ⟨rfl, rfl⟩ := h3; norm_num
  have e : ∀ {p q : ℕ}, (p = a ∧ q = b) ↔ (a = p ∧ b = q) := by
    intros; constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h'.symm⟩
  simp only [e, h1, h2, h3, if_false, or_self]; norm_num


lemma qc_ABC (φ : Fin 3 → ℝ) (c : Coeffs 3) (k : Fin 3 → ℕ) :
    ∑ q2 ∈ Finset.univ.filter (fun q : X => 2 ∈ (Finset.univ : Finset (Fin 3)) → tq q = k 2),
        ∑ q1 ∈ Finset.univ.filter (fun q : X => 1 ∈ (Finset.univ : Finset (Fin 3)) → tq q = k 1),
          ∑ q0 ∈ Finset.univ.filter (fun q : X => 0 ∈ (Finset.univ : Finset (Fin 3)) → tq q = k 0),
            ‖Psi φ c wABC ![q0, q1, q2]‖ ^ 2 = threeLoopTokens k := by
  simp (config := {decide := true}) only [wABC_0, wABC_1, wABC_2, Psi_eq, norm_mul, mul_pow, psiv_nsq, sum_filter_ind, sumX',
    Finset.mem_univ, true_implies, tq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Prod.mk.injEq,
    if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.mem_insert,
    Finset.mem_singleton, false_implies, true_and, and_true, or_false, false_or]
  rw [tl_ind]
  simp only [ite_and3]
  ring

lemma qc_ACB (φ : Fin 3 → ℝ) (c : Coeffs 3) (k : Fin 3 → ℕ) :
    ∑ q2 ∈ Finset.univ.filter (fun q : X => 2 ∈ (Finset.univ : Finset (Fin 3)) → tq q = k 2),
        ∑ q1 ∈ Finset.univ.filter (fun q : X => 1 ∈ (Finset.univ : Finset (Fin 3)) → tq q = k 1),
          ∑ q0 ∈ Finset.univ.filter (fun q : X => 0 ∈ (Finset.univ : Finset (Fin 3)) → tq q = k 0),
            ‖Psi φ c wACB ![q0, q1, q2]‖ ^ 2 = threeLoopTokens k := by
  simp (config := {decide := true}) only [wACB_0, wACB_1, wACB_2, Psi_eq, norm_mul, mul_pow, psiv_nsq, sum_filter_ind, sumX',
    Finset.mem_univ, true_implies, tq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Prod.mk.injEq,
    if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.mem_insert,
    Finset.mem_singleton, false_implies, true_and, and_true, or_false, false_or]
  rw [tl_ind]
  simp only [ite_and3]
  ring

lemma qc_01 (φ : Fin 3 → ℝ) (c : Coeffs 3) (k : Fin 3 → ℕ) :
    ∑ q2 ∈ Finset.univ.filter (fun q : X => 2 ∈ ({(0:Fin 3), 1} : Finset (Fin 3)) → tq q = k 2),
        ∑ q1 ∈ Finset.univ.filter (fun q : X => 1 ∈ ({(0:Fin 3), 1} : Finset (Fin 3)) → tq q = k 1),
          ∑ q0 ∈ Finset.univ.filter (fun q : X => 0 ∈ ({(0:Fin 3), 1} : Finset (Fin 3)) → tq q = k 0),
            ‖Psi φ c (Equiv.swap (0:Fin 3) 1) ![q0, q1, q2]‖ ^ 2 = twoLoopTokens (k (0:Fin 3)) (k 1) := by
  simp (config := {decide := true}) only [swap01_0, swap01_1, swap01_2, Psi_eq, norm_mul, mul_pow, psiv_nsq, sum_filter_ind, sumX',
    Finset.mem_univ, true_implies, tq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Prod.mk.injEq,
    if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.mem_insert,
    Finset.mem_singleton, false_implies, true_and, and_true, or_false, false_or]
  rw [tw_ind]
  simp only [ite_and2]
  ring

lemma qc_02 (φ : Fin 3 → ℝ) (c : Coeffs 3) (k : Fin 3 → ℕ) :
    ∑ q2 ∈ Finset.univ.filter (fun q : X => 2 ∈ ({(0:Fin 3), 2} : Finset (Fin 3)) → tq q = k 2),
        ∑ q1 ∈ Finset.univ.filter (fun q : X => 1 ∈ ({(0:Fin 3), 2} : Finset (Fin 3)) → tq q = k 1),
          ∑ q0 ∈ Finset.univ.filter (fun q : X => 0 ∈ ({(0:Fin 3), 2} : Finset (Fin 3)) → tq q = k 0),
            ‖Psi φ c (Equiv.swap (0:Fin 3) 2) ![q0, q1, q2]‖ ^ 2 = twoLoopTokens (k (0:Fin 3)) (k 2) := by
  simp (config := {decide := true}) only [swap02_0, swap02_1, swap02_2, Psi_eq, norm_mul, mul_pow, psiv_nsq, sum_filter_ind, sumX',
    Finset.mem_univ, true_implies, tq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Prod.mk.injEq,
    if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.mem_insert,
    Finset.mem_singleton, false_implies, true_and, and_true, or_false, false_or]
  rw [tw_ind]
  simp only [ite_and2]
  ring

lemma qc_12 (φ : Fin 3 → ℝ) (c : Coeffs 3) (k : Fin 3 → ℕ) :
    ∑ q2 ∈ Finset.univ.filter (fun q : X => 2 ∈ ({(1:Fin 3), 2} : Finset (Fin 3)) → tq q = k 2),
        ∑ q1 ∈ Finset.univ.filter (fun q : X => 1 ∈ ({(1:Fin 3), 2} : Finset (Fin 3)) → tq q = k 1),
          ∑ q0 ∈ Finset.univ.filter (fun q : X => 0 ∈ ({(1:Fin 3), 2} : Finset (Fin 3)) → tq q = k 0),
            ‖Psi φ c (Equiv.swap (1:Fin 3) 2) ![q0, q1, q2]‖ ^ 2 = twoLoopTokens (k (1:Fin 3)) (k 2) := by
  simp (config := {decide := true}) only [swap12_0, swap12_1, swap12_2, Psi_eq, norm_mul, mul_pow, psiv_nsq, sum_filter_ind, sumX',
    Finset.mem_univ, true_implies, tq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.val_zero, Fin.val_one, Nat.reduceAdd, Prod.mk.injEq,
    if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, Finset.mem_insert,
    Finset.mem_singleton, false_implies, true_and, and_true, or_false, false_or]
  rw [tw_ind]
  simp only [ite_and2]
  ring


noncomputable def mm (u v : ℂ) : X → ℂ := fun p => if p = (0, 1) then u else if p = (1, 0) then v else 0

lemma key_norm (U V E : ℂ) (hE : star E * E = 1) : ‖star U * E + star V‖ = ‖U + E * V‖ := by
  have hE' : ‖E‖ = 1 := by
    have h := star_mul_self_eq E
    rw [hE] at h
    have h2 : ‖E‖ ^ 2 = 1 := by exact_mod_cast h.symm
    have h3 : 0 ≤ ‖E‖ := norm_nonneg _
    nlinarith [sq_nonneg (‖E‖ - 1), sq_nonneg (‖E‖ + 1)]
  have e1 : ‖star U * E + star V‖ = ‖U * star E + V‖ := by
    rw [← norm_star]; simp [star_add, star_mul, mul_comm]
  have e2 : U + E * V = E * (U * star E + V) := by
    have : E * star E = 1 := by rw [mul_comm]; exact hE
    linear_combination (-U) * this
  rw [e1, e2, norm_mul, hE', one_mul]

lemma exp_star_mul (t : ℝ) : star (Complex.exp (Complex.I * t)) * Complex.exp (Complex.I * t) = 1 := by
  rw [star_mul_self_eq, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; simp

lemma c3_nsq : ‖((Real.sqrt 2)⁻¹ : ℂ) ^ 3‖ ^ 2 = 1 / 8 := by
  rw [norm_pow, ← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, nsq_sqrt2]; norm_num

lemma c2_nsq : ‖((Real.sqrt 2)⁻¹ : ℂ) ^ 2‖ ^ 2 = 1 / 4 := by
  rw [norm_pow, ← pow_mul, show 2 * 2 = 2 * 2 by rfl, pow_mul, nsq_sqrt2]; norm_num

lemma exp_sum3 (φ : Fin 3 → ℝ) : Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) =
    Complex.exp (Complex.I * φ 0) * Complex.exp (Complex.I * φ 1) * Complex.exp (Complex.I * φ 2) := by
  rw [Fin.sum_univ_three, mul_add, mul_add, Complex.exp_add, Complex.exp_add]

lemma exp_sum3_real (φ : Fin 3 → ℝ) : Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) =
    Complex.exp (Complex.I * ((∑ θ, φ θ : ℝ) : ℂ)) := by
  rw [Complex.ofReal_sum]

lemma qq_ABC (φ : Fin 3 → ℝ) (c : Coeffs 3) (u0 v0 u1 v1 u2 v2 : ℂ) :
    ‖amp (mm u0 v0) (mm u1 v1) (mm u2 v2) (Psi φ c wABC)‖ ^ 2 =
      1 / 8 * ‖u0 * u1 * u2 + Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) * (v0 * v1 * v2)‖ ^ 2 := by
  have h : amp (mm u0 v0) (mm u1 v1) (mm u2 v2) (Psi φ c wABC) = ((Real.sqrt 2)⁻¹ : ℂ) ^ 3 *
      (star (u0 * u1 * u2) * Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) + star (v0 * v1 * v2)) := by
    simp (config := {decide := true}) only [wABC_0, wABC_1, wABC_2, amp_eq', Psi_eq, psiv, sumX', sum_ev, mm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq,
    if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, star_zero]
    rw [exp_sum3]; simp only [star_mul]; ring
  rw [h, norm_mul, mul_pow, c3_nsq, key_norm]
  rw [exp_sum3_real]; exact exp_star_mul _

lemma qq_ACB (φ : Fin 3 → ℝ) (c : Coeffs 3) (u0 v0 u1 v1 u2 v2 : ℂ) :
    ‖amp (mm u0 v0) (mm u1 v1) (mm u2 v2) (Psi φ c wACB)‖ ^ 2 =
      1 / 8 * ‖u0 * u1 * u2 + Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) * (v0 * v1 * v2)‖ ^ 2 := by
  have h : amp (mm u0 v0) (mm u1 v1) (mm u2 v2) (Psi φ c wACB) = ((Real.sqrt 2)⁻¹ : ℂ) ^ 3 *
      (star (u0 * u1 * u2) * Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) + star (v0 * v1 * v2)) := by
    simp (config := {decide := true}) only [wACB_0, wACB_1, wACB_2, amp_eq', Psi_eq, psiv, sumX', sum_ev, mm,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq,
    if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, star_zero]
    rw [exp_sum3]; simp only [star_mul]; ring
  rw [h, norm_mul, mul_pow, c3_nsq, key_norm]
  rw [exp_sum3_real]; exact exp_star_mul _


lemma psiv_00 (φ : Fin 3 → ℝ) (θ : Fin 3) : psiv φ θ (0, 0) = 0 := by simp [psiv]
lemma psiv_11 (φ : Fin 3 → ℝ) (θ : Fin 3) : psiv φ θ (1, 1) = 0 := by simp [psiv]
lemma psiv_01 (φ : Fin 3 → ℝ) (θ : Fin 3) : psiv φ θ (0, 1) = ((Real.sqrt 2)⁻¹ : ℂ) := by simp [psiv]
lemma psiv_10 (φ : Fin 3 → ℝ) (θ : Fin 3) :
    psiv φ θ (1, 0) = Complex.exp (Complex.I * φ θ) * ((Real.sqrt 2)⁻¹ : ℂ) := by simp [psiv]


lemma exp_pair (a b : ℝ) : Complex.exp (Complex.I * ((a : ℂ) + b)) =
    Complex.exp (Complex.I * a) * Complex.exp (Complex.I * b) := by
  rw [mul_add, Complex.exp_add]

lemma qq_01 (φ : Fin 3 → ℝ) (c : Coeffs 3) (ui vi uj vj : ℂ) :
    ∑ q, ‖amp (mm ui vi) (mm uj vj) (ev q) (Psi φ c (Equiv.swap 0 1))‖ ^ 2 =
      1 / 4 * ‖ui * uj + Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 1)) * (vi * vj)‖ ^ 2 := by
  have h : ∀ q, amp (mm ui vi) (mm uj vj) (ev q) (Psi φ c (Equiv.swap 0 1)) = psiv φ 2 (q.2, q.1) * (((Real.sqrt 2)⁻¹ : ℂ) ^ 2 *
      (star (ui * uj) * Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 1)) + star (vi * vj))) := by
    intro q
    simp only [amp_eq', sum_ev]
    simp (config := {decide := true}) only [swap01_0, swap01_1, swap01_2, Psi_eq, sumX', mm, psiv_00, psiv_01, psiv_10, psiv_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq,
      if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, star_zero]
    rw [exp_pair]; simp only [star_mul]; ring
  have hs : ∑ q : X, ‖psiv φ 2 (q.2, q.1)‖ ^ 2 = 1 := by
    rw [sumX']; simp only [psiv_nsq, Prod.mk.injEq]; norm_num
  have hE : star (Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 1))) *
      Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 1)) = 1 := by
    rw [show Complex.I * ((φ 0 : ℂ) + φ 1) = Complex.I * ((φ 0 + φ 1 : ℝ) : ℂ) by push_cast; ring]
    exact exp_star_mul _
  simp only [h, norm_mul, mul_pow]
  rw [← Finset.sum_mul, hs, one_mul, c2_nsq, key_norm _ _ _ hE]

lemma qq_02 (φ : Fin 3 → ℝ) (c : Coeffs 3) (ui vi uj vj : ℂ) :
    ∑ q, ‖amp (mm ui vi) (ev q) (mm uj vj) (Psi φ c (Equiv.swap 0 2))‖ ^ 2 =
      1 / 4 * ‖ui * uj + Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 2)) * (vi * vj)‖ ^ 2 := by
  have h : ∀ q, amp (mm ui vi) (ev q) (mm uj vj) (Psi φ c (Equiv.swap 0 2)) = psiv φ 1 (q.2, q.1) * (((Real.sqrt 2)⁻¹ : ℂ) ^ 2 *
      (star (ui * uj) * Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 2)) + star (vi * vj))) := by
    intro q
    simp only [amp_eq', sum_ev]
    simp (config := {decide := true}) only [swap02_0, swap02_1, swap02_2, Psi_eq, sumX', mm, psiv_00, psiv_01, psiv_10, psiv_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq,
      if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, star_zero]
    rw [exp_pair]; simp only [star_mul]; ring
  have hs : ∑ q : X, ‖psiv φ 1 (q.2, q.1)‖ ^ 2 = 1 := by
    rw [sumX']; simp only [psiv_nsq, Prod.mk.injEq]; norm_num
  have hE : star (Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 2))) *
      Complex.exp (Complex.I * ((φ 0 : ℂ) + φ 2)) = 1 := by
    rw [show Complex.I * ((φ 0 : ℂ) + φ 2) = Complex.I * ((φ 0 + φ 2 : ℝ) : ℂ) by push_cast; ring]
    exact exp_star_mul _
  simp only [h, norm_mul, mul_pow]
  rw [← Finset.sum_mul, hs, one_mul, c2_nsq, key_norm _ _ _ hE]

lemma qq_12 (φ : Fin 3 → ℝ) (c : Coeffs 3) (ui vi uj vj : ℂ) :
    ∑ q, ‖amp (ev q) (mm ui vi) (mm uj vj) (Psi φ c (Equiv.swap 1 2))‖ ^ 2 =
      1 / 4 * ‖ui * uj + Complex.exp (Complex.I * ((φ 1 : ℂ) + φ 2)) * (vi * vj)‖ ^ 2 := by
  have h : ∀ q, amp (ev q) (mm ui vi) (mm uj vj) (Psi φ c (Equiv.swap 1 2)) = psiv φ 0 (q.2, q.1) * (((Real.sqrt 2)⁻¹ : ℂ) ^ 2 *
      (star (ui * uj) * Complex.exp (Complex.I * ((φ 1 : ℂ) + φ 2)) + star (vi * vj))) := by
    intro q
    simp only [amp_eq', sum_ev]
    simp (config := {decide := true}) only [swap12_0, swap12_1, swap12_2, Psi_eq, sumX', mm, psiv_00, psiv_01, psiv_10, psiv_11,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Prod.mk.injEq,
      if_true, if_false, mul_zero, zero_mul, mul_one, one_mul, add_zero, zero_add, star_zero]
    rw [exp_pair]; simp only [star_mul]; ring
  have hs : ∑ q : X, ‖psiv φ 0 (q.2, q.1)‖ ^ 2 = 1 := by
    rw [sumX']; simp only [psiv_nsq, Prod.mk.injEq]; norm_num
  have hE : star (Complex.exp (Complex.I * ((φ 1 : ℂ) + φ 2))) *
      Complex.exp (Complex.I * ((φ 1 : ℂ) + φ 2)) = 1 := by
    rw [show Complex.I * ((φ 1 : ℂ) + φ 2) = Complex.I * ((φ 1 + φ 2 : ℝ) : ℂ) by push_cast; ring]
    exact exp_star_mul _
  simp only [h, norm_mul, mul_pow]
  rw [← Finset.sum_mul, hs, one_mul, c2_nsq, key_norm _ _ _ hE]


lemma mvec_one (c : Coeffs 3) (i : Fin 3) (x : Fin 2) (b : Bool) :
    mvec c i x (Outcome.one b) = mm (c.u i x b) (c.v i x b) := by
  cases b <;> rfl

lemma filt_single (i : Fin 3) (V : Finset (Fin 3)) (hi : i ∈ V) (b : Outcome) :
    Finset.univ.filter (fun o : Outcome => i ∈ V → o = b) = {b} := by
  ext o; simp [hi]

lemma filt_all (i : Fin 3) (V : Finset (Fin 3)) (hi : i ∉ V) (b : Outcome) :
    Finset.univ.filter (fun o : Outcome => i ∈ V → o = b) = Finset.univ := by
  ext o; simp [hi]

lemma pars0_all (c : Coeffs 3) (hc : c.SatisfiesB8) (x : Fin 2) (m1 m2 : X → ℂ)
    (Ψ : (Fin 3 → X) → ℂ) :
    ∑ a, ‖amp (mvec c 0 x a) m1 m2 Ψ‖ ^ 2 = ∑ q, ‖amp (ev q) m1 m2 Ψ‖ ^ 2 := by
  have := pars0 c hc x m1 m2 Ψ ∅ 0
  simpa using this

lemma pars1_all (c : Coeffs 3) (hc : c.SatisfiesB8) (x : Fin 2) (m0 m2 : X → ℂ)
    (Ψ : (Fin 3 → X) → ℂ) :
    ∑ a, ‖amp m0 (mvec c 1 x a) m2 Ψ‖ ^ 2 = ∑ q, ‖amp m0 (ev q) m2 Ψ‖ ^ 2 := by
  have := pars1 c hc x m0 m2 Ψ ∅ 0
  simpa using this

lemma pars2_all (c : Coeffs 3) (hc : c.SatisfiesB8) (x : Fin 2) (m0 m1 : X → ℂ)
    (Ψ : (Fin 3 → X) → ℂ) :
    ∑ a, ‖amp m0 m1 (mvec c 2 x a) Ψ‖ ^ 2 = ∑ q, ‖amp m0 m1 (ev q) Ψ‖ ^ 2 := by
  have := pars2 c hc x m0 m1 Ψ ∅ 0
  simpa using this

lemma qcond_gen (φ : Fin 3 → ℝ) (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3))
    (V : Finset (Fin 3)) (s : Fin 3 → Bool) (x : Fin 3 → Fin 2) :
    oneOutcomeOn ((qubitStrategy φ c).prob σ) V s x =
      ∑ a0 ∈ Finset.univ.filter (fun o : Outcome => 0 ∈ V → o = Outcome.one (s 0)),
        ∑ a1 ∈ Finset.univ.filter (fun o : Outcome => 1 ∈ V → o = Outcome.one (s 1)),
          ∑ a2 ∈ Finset.univ.filter (fun o : Outcome => 2 ∈ V → o = Outcome.one (s 2)),
            ‖amp (mvec c 0 (x 0) a0) (mvec c 1 (x 1) a1) (mvec c 2 (x 2) a2) (Psi φ c σ)‖ ^ 2 := by
  unfold oneOutcomeOn
  rw [sum_pi3 (fun i o => i ∈ V → o = Outcome.one (s i))]
  simp only [qprob_eq' φ c hc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]

lemma qcond3 (φ : Fin 3 → ℝ) (c : Coeffs 3) (hc : c.SatisfiesB8) (σ : Equiv.Perm (Fin 3))
    (s : Fin 3 → Bool) (x : Fin 3 → Fin 2) :
    oneOutcomeOn ((qubitStrategy φ c).prob σ) Finset.univ s x =
      ‖amp (mm (c.u 0 (x 0) (s 0)) (c.v 0 (x 0) (s 0))) (mm (c.u 1 (x 1) (s 1)) (c.v 1 (x 1) (s 1)))
        (mm (c.u 2 (x 2) (s 2)) (c.v 2 (x 2) (s 2))) (Psi φ c σ)‖ ^ 2 := by
  rw [qcond_gen φ c hc, filt_single 0 _ (Finset.mem_univ _), filt_single 1 _ (Finset.mem_univ _),
    filt_single 2 _ (Finset.mem_univ _)]
  simp only [Finset.sum_singleton, mvec_one]

lemma qcond_01 (φ : Fin 3 → ℝ) (c : Coeffs 3) (hc : c.SatisfiesB8) (s : Fin 3 → Bool)
    (x : Fin 3 → Fin 2) :
    oneOutcomeOn ((qubitStrategy φ c).prob (Equiv.swap 0 1)) {0, 1} s x =
      ∑ q, ‖amp (mm (c.u 0 (x 0) (s 0)) (c.v 0 (x 0) (s 0))) (mm (c.u 1 (x 1) (s 1)) (c.v 1 (x 1) (s 1)))
        (ev q) (Psi φ c (Equiv.swap 0 1))‖ ^ 2 := by
  rw [qcond_gen φ c hc, filt_single 0 _ (by decide), filt_single 1 _ (by decide),
    filt_all 2 _ (by decide)]
  simp only [Finset.sum_singleton, mvec_one]
  rw [pars2_all c hc]

lemma qcond_02 (φ : Fin 3 → ℝ) (c : Coeffs 3) (hc : c.SatisfiesB8) (s : Fin 3 → Bool)
    (x : Fin 3 → Fin 2) :
    oneOutcomeOn ((qubitStrategy φ c).prob (Equiv.swap 0 2)) {0, 2} s x =
      ∑ q, ‖amp (mm (c.u 0 (x 0) (s 0)) (c.v 0 (x 0) (s 0))) (ev q)
        (mm (c.u 2 (x 2) (s 2)) (c.v 2 (x 2) (s 2))) (Psi φ c (Equiv.swap 0 2))‖ ^ 2 := by
  rw [qcond_gen φ c hc, filt_single 0 _ (by decide), filt_all 1 _ (by decide),
    filt_single 2 _ (by decide)]
  simp only [Finset.sum_singleton, mvec_one]
  rw [pars1_all c hc]

lemma qcond_12 (φ : Fin 3 → ℝ) (c : Coeffs 3) (hc : c.SatisfiesB8) (s : Fin 3 → Bool)
    (x : Fin 3 → Fin 2) :
    oneOutcomeOn ((qubitStrategy φ c).prob (Equiv.swap 1 2)) {1, 2} s x =
      ∑ q, ‖amp (ev q) (mm (c.u 1 (x 1) (s 1)) (c.v 1 (x 1) (s 1)))
        (mm (c.u 2 (x 2) (s 2)) (c.v 2 (x 2) (s 2))) (Psi φ c (Equiv.swap 1 2))‖ ^ 2 := by
  rw [qcond_gen φ c hc, filt_all 0 _ (by decide), filt_single 1 _ (by decide),
    filt_single 2 _ (by decide)]
  simp only [Finset.sum_singleton, mvec_one]
  rw [pars0_all c hc]

end B1Q


namespace B1A

def P4body (c : Coeffs 3) (φ : Fin 3 → ℝ) (i j : Fin 3) (x : Fin 3 → Fin 2) : Prop :=
  (∀ k : Fin 3 → ℕ,
    coarseOn (fermiProb c (Equiv.swap i j)) {i, j} k x = twoLoopTokens (k i) (k j) ∧
    coarseOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} k x =
      twoLoopTokens (k i) (k j)) ∧
  ∀ s : Fin 3 → Bool,
    oneEventOn (fermiProb c (Equiv.swap i j)) {i, j} x = 1 / 2 ∧
    oneOutcomeOn (fermiProb c (Equiv.swap i j)) {i, j} s x /
        oneEventOn (fermiProb c (Equiv.swap i j)) {i, j} x =
      1 / 2 * ‖c.u i (x i) (s i) * c.u j (x j) (s j) -
        c.v i (x i) (s i) * c.v j (x j) (s j)‖ ^ 2 ∧
    oneEventOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} x = 1 / 2 ∧
    oneOutcomeOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} s x /
        oneEventOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} x =
      1 / 2 * ‖c.u i (x i) (s i) * c.u j (x j) (s j) +
        Complex.exp (Complex.I * ((φ i : ℂ) + φ j)) *
          (c.v i (x i) (s i) * c.v j (x j) (s j))‖ ^ 2

lemma tw_symm (a b : ℕ) : twoLoopTokens a b = twoLoopTokens b a := by
  unfold twoLoopTokens
  split_ifs <;> first | rfl | (exfalso; omega)

lemma P4_symm (c : Coeffs 3) (φ : Fin 3 → ℝ) (i j : Fin 3) (x : Fin 3 → Fin 2)
    (h : P4body c φ i j x) : P4body c φ j i x := by
  unfold P4body at *
  rw [Equiv.swap_comm j i, Finset.pair_comm j i]
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun k => ?_, fun s => ?_⟩
  · rw [tw_symm (k j) (k i)]; exact h1 k
  · obtain ⟨a, b, c', d⟩ := h2 s
    refine ⟨a, ?_, c', ?_⟩
    · rw [b, mul_comm (c.u i (x i) (s i)), mul_comm (c.v i (x i) (s i))]
    · rw [d, mul_comm (c.u i (x i) (s i)), mul_comm (c.v i (x i) (s i)), add_comm ((φ i : ℂ))]

lemma oneEvent_eq (P : (Fin 3 → Outcome) → (Fin 3 → Fin 2) → ℝ) (V : Finset (Fin 3))
    (x : Fin 3 → Fin 2) : oneEventOn P V x = coarseOn P V (fun _ => 1) x := rfl

lemma tw11 : twoLoopTokens 1 1 = 1 / 2 := by norm_num [twoLoopTokens]

lemma tl111 : threeLoopTokens (fun _ => 1) = 1 / 4 := by
  rw [B1F.tl_ind]; norm_num

lemma P4_01 (c : Coeffs 3) (hc : c.SatisfiesB8) (φ : Fin 3 → ℝ) (x : Fin 3 → Fin 2) :
    P4body c φ 0 1 x := by
  unfold P4body
  have hev : oneEventOn (fermiProb c (Equiv.swap 0 1)) {0, 1} x = 1 / 2 := by
    rw [oneEvent_eq, B1F.fermi_coarse c hc, B1F.fc_01, tw11]
  have hevq : oneEventOn ((qubitStrategy φ c).prob (Equiv.swap 0 1)) {0, 1} x = 1 / 2 := by
    rw [oneEvent_eq, B1Q.qcoarse φ c hc]; exact (B1Q.qc_01 φ c (fun _ => 1)).trans tw11
  refine ⟨fun k => ⟨by rw [B1F.fermi_coarse c hc, B1F.fc_01],
    by rw [B1Q.qcoarse φ c hc, B1Q.qc_01]⟩, fun s => ⟨hev, ?_, hevq, ?_⟩⟩
  · rw [hev, B1F.fermi_cond c hc]
    simp (config := {decide := true}) only [B1F.Cop, Finset.mem_insert, Finset.mem_singleton,
      if_true, if_false]
    rw [B1F.fq_01]; ring
  · rw [hevq, B1Q.qcond_01 φ c hc, B1Q.qq_01]; ring

lemma P4_02 (c : Coeffs 3) (hc : c.SatisfiesB8) (φ : Fin 3 → ℝ) (x : Fin 3 → Fin 2) :
    P4body c φ 0 2 x := by
  unfold P4body
  have hev : oneEventOn (fermiProb c (Equiv.swap 0 2)) {0, 2} x = 1 / 2 := by
    rw [oneEvent_eq, B1F.fermi_coarse c hc, B1F.fc_02, tw11]
  have hevq : oneEventOn ((qubitStrategy φ c).prob (Equiv.swap 0 2)) {0, 2} x = 1 / 2 := by
    rw [oneEvent_eq, B1Q.qcoarse φ c hc]; exact (B1Q.qc_02 φ c (fun _ => 1)).trans tw11
  refine ⟨fun k => ⟨by rw [B1F.fermi_coarse c hc, B1F.fc_02],
    by rw [B1Q.qcoarse φ c hc, B1Q.qc_02]⟩, fun s => ⟨hev, ?_, hevq, ?_⟩⟩
  · rw [hev, B1F.fermi_cond c hc]
    simp (config := {decide := true}) only [B1F.Cop, Finset.mem_insert, Finset.mem_singleton,
      if_true, if_false]
    rw [B1F.fq_02]; ring
  · rw [hevq, B1Q.qcond_02 φ c hc, B1Q.qq_02]; ring

lemma P4_12 (c : Coeffs 3) (hc : c.SatisfiesB8) (φ : Fin 3 → ℝ) (x : Fin 3 → Fin 2) :
    P4body c φ 1 2 x := by
  unfold P4body
  have hev : oneEventOn (fermiProb c (Equiv.swap 1 2)) {1, 2} x = 1 / 2 := by
    rw [oneEvent_eq, B1F.fermi_coarse c hc, B1F.fc_12, tw11]
  have hevq : oneEventOn ((qubitStrategy φ c).prob (Equiv.swap 1 2)) {1, 2} x = 1 / 2 := by
    rw [oneEvent_eq, B1Q.qcoarse φ c hc]; exact (B1Q.qc_12 φ c (fun _ => 1)).trans tw11
  refine ⟨fun k => ⟨by rw [B1F.fermi_coarse c hc, B1F.fc_12],
    by rw [B1Q.qcoarse φ c hc, B1Q.qc_12]⟩, fun s => ⟨hev, ?_, hevq, ?_⟩⟩
  · rw [hev, B1F.fermi_cond c hc]
    simp (config := {decide := true}) only [B1F.Cop, Finset.mem_insert, Finset.mem_singleton,
      if_true, if_false]
    rw [B1F.fq_12]; ring
  · rw [hevq, B1Q.qcond_12 φ c hc, B1Q.qq_12]; ring

end B1A

/-- **Proposition B.1** (arXiv:2606.12363v1, pp. 19-20). For all coefficients satisfying (B.8)
and all qubit phases `φ`, with `P_f = fermiProb c` (fermionic strategy (B.4), (B.6)) and
`P_b = (qubitStrategy φ c).prob` (qubit strategy (B.5), (B.7)):
(i) after coarse graining `1± ↦ 1` the distributions do not depend on the inputs;
(ii) for `l ∈ {ABC, ACB}` they are the token-counting distribution (B.9);
(iii) for `l ∈ {ABC, ACB}`, the event `ā ∈ {1±}³` has probability `1/4` and
`P_f(ā | ā ∈ {1±}³, x̄) = ½|∏ u^{sᵢ}_{i,xᵢ} + ∏ v^{sᵢ}_{i,xᵢ}|²`,
`P_b(ā | ā ∈ {1±}³, x̄) = ½|∏ u^{sᵢ}_{i,xᵢ} + e^{i(φ_α+φ_β+φ_γ)} ∏ v^{sᵢ}_{i,xᵢ}|²` (B.10);
(iv) for the two-party loop `l` on `V_l = {i, j}` (`σ = swap i j`), the coarse-grained marginal
is (B.11), the event `(aᵢ, aⱼ) ∈ {1±}²` has probability `1/2` and
`P_f(āᵥ | āᵥ ∈ {1±}², x̄) = ½|uᵢuⱼ − vᵢvⱼ|²`,
`P_b(āᵥ | āᵥ ∈ {1±}², x̄) = ½|uᵢuⱼ + e^{i(φᵢ+φⱼ)} vᵢvⱼ|²` (B.12). -/
theorem solution (c : Coeffs 3) (hc : c.SatisfiesB8) (φ : Fin 3 → ℝ) :
    -- (i) input independence of the coarse-grained distributions
    (∀ σ ∈ wirings3, ∀ (k : Fin 3 → ℕ) (x x' : Fin 3 → Fin 2),
      coarseOn (fermiProb c σ) Finset.univ k x = coarseOn (fermiProb c σ) Finset.univ k x' ∧
      coarseOn ((qubitStrategy φ c).prob σ) Finset.univ k x =
        coarseOn ((qubitStrategy φ c).prob σ) Finset.univ k x') ∧
    -- (ii) (B.9)
    (∀ σ ∈ ({wABC, wACB} : Finset (Equiv.Perm (Fin 3))), ∀ (k : Fin 3 → ℕ) (x : Fin 3 → Fin 2),
      coarseOn (fermiProb c σ) Finset.univ k x = threeLoopTokens k ∧
      coarseOn ((qubitStrategy φ c).prob σ) Finset.univ k x = threeLoopTokens k) ∧
    -- (iii) (B.10)
    (∀ σ ∈ ({wABC, wACB} : Finset (Equiv.Perm (Fin 3))), ∀ (s : Fin 3 → Bool) (x : Fin 3 → Fin 2),
      oneEventOn (fermiProb c σ) Finset.univ x = 1 / 4 ∧
      oneOutcomeOn (fermiProb c σ) Finset.univ s x / oneEventOn (fermiProb c σ) Finset.univ x =
        1 / 2 * ‖∏ i, c.u i (x i) (s i) + ∏ i, c.v i (x i) (s i)‖ ^ 2 ∧
      oneEventOn ((qubitStrategy φ c).prob σ) Finset.univ x = 1 / 4 ∧
      oneOutcomeOn ((qubitStrategy φ c).prob σ) Finset.univ s x /
          oneEventOn ((qubitStrategy φ c).prob σ) Finset.univ x =
        1 / 2 * ‖∏ i, c.u i (x i) (s i) +
          Complex.exp (Complex.I * ∑ θ, (φ θ : ℂ)) * ∏ i, c.v i (x i) (s i)‖ ^ 2) ∧
    -- (iv) (B.11), (B.12)
    (∀ i j : Fin 3, i ≠ j → ∀ x : Fin 3 → Fin 2,
      (∀ k : Fin 3 → ℕ,
        coarseOn (fermiProb c (Equiv.swap i j)) {i, j} k x = twoLoopTokens (k i) (k j) ∧
        coarseOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} k x =
          twoLoopTokens (k i) (k j)) ∧
      ∀ s : Fin 3 → Bool,
        oneEventOn (fermiProb c (Equiv.swap i j)) {i, j} x = 1 / 2 ∧
        oneOutcomeOn (fermiProb c (Equiv.swap i j)) {i, j} s x /
            oneEventOn (fermiProb c (Equiv.swap i j)) {i, j} x =
          1 / 2 * ‖c.u i (x i) (s i) * c.u j (x j) (s j) -
            c.v i (x i) (s i) * c.v j (x j) (s j)‖ ^ 2 ∧
        oneEventOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} x = 1 / 2 ∧
        oneOutcomeOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} s x /
            oneEventOn ((qubitStrategy φ c).prob (Equiv.swap i j)) {i, j} x =
          1 / 2 * ‖c.u i (x i) (s i) * c.u j (x j) (s j) +
            Complex.exp (Complex.I * ((φ i : ℂ) + φ j)) *
              (c.v i (x i) (s i) * c.v j (x j) (s j))‖ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ _ k x x'
    exact ⟨by rw [B1F.fermi_coarse c hc σ _ k x, B1F.fermi_coarse c hc σ _ k x'],
      by rw [B1Q.qcoarse φ c hc σ _ k x, B1Q.qcoarse φ c hc σ _ k x']⟩
  · intro σ hσ k x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · exact ⟨by rw [B1F.fermi_coarse c hc, B1F.fc_ABC], by rw [B1Q.qcoarse φ c hc, B1Q.qc_ABC]⟩
    · exact ⟨by rw [B1F.fermi_coarse c hc, B1F.fc_ACB], by rw [B1Q.qcoarse φ c hc, B1Q.qc_ACB]⟩
  · intro σ hσ s x
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · have hf : oneEventOn (fermiProb c wABC) Finset.univ x = 1 / 4 := by
        rw [B1A.oneEvent_eq, B1F.fermi_coarse c hc, B1F.fc_ABC, B1A.tl111]
      have hq : oneEventOn ((qubitStrategy φ c).prob wABC) Finset.univ x = 1 / 4 := by
        rw [B1A.oneEvent_eq, B1Q.qcoarse φ c hc]; exact (B1Q.qc_ABC φ c (fun _ => 1)).trans B1A.tl111
      refine ⟨hf, ?_, hq, ?_⟩
      · rw [hf, B1F.fermi_cond c hc]
        simp only [B1F.Cop, Finset.mem_univ, if_true]
        rw [B1F.fq_ABC, Fin.prod_univ_three, Fin.prod_univ_three]; ring
      · rw [hq, B1Q.qcond3 φ c hc, B1Q.qq_ABC, Fin.prod_univ_three, Fin.prod_univ_three]; ring
    · have hf : oneEventOn (fermiProb c wACB) Finset.univ x = 1 / 4 := by
        rw [B1A.oneEvent_eq, B1F.fermi_coarse c hc, B1F.fc_ACB, B1A.tl111]
      have hq : oneEventOn ((qubitStrategy φ c).prob wACB) Finset.univ x = 1 / 4 := by
        rw [B1A.oneEvent_eq, B1Q.qcoarse φ c hc]; exact (B1Q.qc_ACB φ c (fun _ => 1)).trans B1A.tl111
      refine ⟨hf, ?_, hq, ?_⟩
      · rw [hf, B1F.fermi_cond c hc]
        simp only [B1F.Cop, Finset.mem_univ, if_true]
        rw [B1F.fq_ACB, Fin.prod_univ_three, Fin.prod_univ_three]; ring
      · rw [hq, B1Q.qcond3 φ c hc, B1Q.qq_ACB, Fin.prod_univ_three, Fin.prod_univ_three]; ring
  · intro i j hij x
    show B1A.P4body c φ i j x
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact B1A.P4_01 c hc φ x
    · exact B1A.P4_02 c hc φ x
    · exact B1A.P4_symm c φ _ _ x (B1A.P4_01 c hc φ x)
    · exact absurd rfl hij
    · exact B1A.P4_12 c hc φ x
    · exact B1A.P4_symm c φ _ _ x (B1A.P4_02 c hc φ x)
    · exact B1A.P4_symm c φ _ _ x (B1A.P4_12 c hc φ x)
    · exact absurd rfl hij
