-- Prove2me | solution 1 for OracleDistill.lemma_16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:04:58.803062+00:00
-- url     : https://prove2.me/submissions/eca31b34-360e-4caf-9701-6079740dcbb8

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_31.hex_26.Def_OracleDistill_Stage2

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

open OracleDistill
attribute [local instance] Classical.propDecidable

namespace L16

variable {α : Type} [Fintype α]

/-- The squared norm `‖x‖²`. -/
noncomputable def nsq (x : α → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma nsq_nonneg (x : α → ℂ) : 0 ≤ nsq x := Finset.sum_nonneg fun i _ => by positivity

lemma vnorm_sq (x : α → ℂ) : vnorm x ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)

lemma nsq_zero : nsq (0 : α → ℂ) = 0 := by simp [nsq]

lemma ip_self (x : α → ℂ) : ip x x = ((nsq x : ℝ) : ℂ) := by
  unfold ip nsq
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Complex.star_def, Complex.conj_mul']

lemma ip_conj (x y : α → ℂ) : ip y x = star (ip x y) := by
  unfold ip
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, star_star, mul_comm]

lemma ip_smul_left (c : ℂ) (x y : α → ℂ) : ip (c • x) y = star c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp [star_mul]; ring

lemma ip_smul_right (c : ℂ) (x y : α → ℂ) : ip x (c • y) = c * ip x y := by
  unfold ip; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma ip_sub_right (x y z : α → ℂ) : ip x (y - z) = ip x y - ip x z := by
  unfold ip; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro i _
  simp; ring

lemma norm_add_sq' (a b : ℂ) : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]

lemma nsq_add (x y : α → ℂ) : nsq (x + y) = nsq x + nsq y + 2 * (ip x y).re := by
  unfold nsq ip
  rw [Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.add_apply, norm_add_sq']

lemma nsq_sub_le (a b : α → ℂ) : nsq (a - b) ≤ 2 * nsq a + 2 * nsq b := by
  unfold nsq
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  have h1 := norm_sub_le (a i) (b i)
  have h2 : 0 ≤ ‖a i - b i‖ := norm_nonneg _
  nlinarith [norm_nonneg (a i), norm_nonneg (b i), sq_nonneg (‖a i‖ - ‖b i‖)]

/-- `P` acts as an orthogonal projection: `P x ⊥ (1 - P) y`. -/
def OrthP (P : Matrix α α ℂ) : Prop := ∀ x y : α → ℂ, (ip (P *ᵥ x) (y - P *ᵥ y)).re = 0

lemma pyth {P : Matrix α α ℂ} (hP : OrthP P) (x : α → ℂ) :
    nsq x = nsq (P *ᵥ x) + nsq (x - P *ᵥ x) := by
  have e : x = P *ᵥ x + (x - P *ᵥ x) := by abel
  conv_lhs => rw [e]
  rw [nsq_add, hP x x]; ring

lemma orth_swap {P : Matrix α α ℂ} (hP : OrthP P) (x y : α → ℂ) :
    (ip (x - P *ᵥ x) (P *ᵥ y)).re = 0 := by
  rw [ip_conj, Complex.star_def, Complex.conj_re]
  exact hP y x

/-- Gao's quantum union bound, in the sharp form with the error term `2‖v - u_m‖²`. -/
lemma gao (P : ℕ → Matrix α α ℂ) (hP : ∀ t, OrthP (P t)) (v : α → ℂ) (u : ℕ → α → ℂ)
    (hu0 : u 0 = v) (hu : ∀ t, u (t + 1) = P t *ᵥ u t) (m : ℕ) :
    nsq v - nsq (u m) + 2 * nsq (v - u m) ≤
      4 * ∑ t ∈ Finset.range m, nsq (v - P t *ᵥ v) := by
  induction m with
  | zero => simp [hu0, nsq_zero]
  | succ m ih =>
    set w := v - u m with hw
    have h1 : nsq (u m) = nsq (u (m + 1)) + nsq (u m - P m *ᵥ u m) := by
      rw [hu]; exact pyth (hP m) (u m)
    have h2 : v - u (m + 1) = (v - P m *ᵥ v) + P m *ᵥ w := by
      rw [hu, hw, Matrix.mulVec_sub]; abel
    have h3 : nsq (v - u (m + 1)) = nsq (v - P m *ᵥ v) + nsq (P m *ᵥ w) := by
      rw [h2, nsq_add, orth_swap (hP m) v w]; ring
    have h4 : nsq w = nsq (P m *ᵥ w) + nsq (w - P m *ᵥ w) := pyth (hP m) w
    have h5 : u m - P m *ᵥ u m = (v - P m *ᵥ v) - (w - P m *ᵥ w) := by
      rw [hw, Matrix.mulVec_sub]; abel
    have h6 : nsq (u m - P m *ᵥ u m) ≤ 2 * nsq (v - P m *ᵥ v) + 2 * nsq (w - P m *ᵥ w) := by
      rw [h5]; exact nsq_sub_le _ _
    rw [Finset.sum_range_succ]
    linarith

lemma proj_mulVec (φ x : α → ℂ) : proj φ *ᵥ x = (ip φ x) • φ := by
  funext i
  simp only [proj, Matrix.mulVec, dotProduct, ip, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

lemma orth_proj {φ : α → ℂ} (hφ : nsq φ = 1) : OrthP (proj φ) := by
  intro x y
  rw [proj_mulVec, proj_mulVec, ip_smul_left, ip_sub_right, ip_smul_right, ip_self, hφ]
  simp

lemma orth_one_sub [DecidableEq α] {P : Matrix α α ℂ} (hP : OrthP P) : OrthP (1 - P) := by
  intro x y
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  have : y - (y - P *ᵥ y) = P *ᵥ y := by abel
  rw [this]
  exact orth_swap hP x y

section spec

variable {n : ℕ}

lemma sgn_prod (a z : Bits n) :
    sgn a z = ∏ i, (if (a i && z i) = true then (-1 : ℂ) else 1) := by
  unfold sgn
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

lemma sgn_mul (a b z : Bits n) : sgn a z * sgn b z = sgn (xorB a b) z := by
  rw [sgn_prod, sgn_prod, sgn_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  unfold xorB
  cases a i <;> cases b i <;> cases z i <;> simp

lemma star_sgn (a z : Bits n) : star (sgn a z) = sgn a z := by
  unfold sgn; simp

lemma norm_sgn (a z : Bits n) : ‖sgn a z‖ = 1 := by
  unfold sgn; simp

lemma zStr_mulVec (a : Bits n) (x : Bits n → ℂ) (z : Bits n) :
    (zStr a *ᵥ x) z = sgn a z * x z := by
  unfold zStr; rw [Matrix.mulVec_diagonal]

lemma nsq_z (a : Bits n) (x : Bits n → ℂ) : nsq (zStr a *ᵥ x) = nsq x := by
  unfold nsq
  apply Finset.sum_congr rfl
  intro z _
  rw [zStr_mulVec, norm_mul, norm_sgn, one_mul]

lemma zStr_mul (a b : Bits n) : zStr a * zStr b = zStr (xorB a b) := by
  unfold zStr
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext z
  exact sgn_mul a b z

lemma ip_z (a b : Bits n) (x : Bits n → ℂ) :
    ip (zStr a *ᵥ x) (zStr b *ᵥ x) = ip x (zStr (xorB a b) *ᵥ x) := by
  unfold ip
  apply Finset.sum_congr rfl
  intro z _
  rw [zStr_mulVec, zStr_mulVec, zStr_mulVec, star_mul, star_sgn, ← sgn_mul]
  ring

lemma xorB_comm (a b : Bits n) : xorB a b = xorB b a := by
  funext i; unfold xorB; cases a i <;> cases b i <;> rfl

lemma xorB_self (a : Bits n) : xorB a a = zeroB n := by
  funext i; unfold xorB zeroB; cases a i <;> rfl

lemma zStr_zero : zStr (zeroB n) = 1 := by
  unfold zStr
  rw [← Matrix.diagonal_one]
  congr 1
  funext z
  unfold sgn dotB zeroB
  simp

lemma weight_zeroB : weight (zeroB n) = 0 := by
  unfold weight zeroB; simp

lemma weight_pos_of_ne (a b : Bits n) (h : a ≠ b) : 1 ≤ weight (xorB a b) := by
  by_contra hc
  push_neg at hc
  have h0 : weight (xorB a b) = 0 := by omega
  unfold weight at h0
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
  apply h
  funext i
  have := h0 (Finset.mem_univ i)
  unfold xorB at this
  cases ha : a i <;> cases hb : b i <;> simp_all

lemma weight_xor_le (a b : Bits n) : weight (xorB a b) ≤ weight a + weight b := by
  unfold weight
  calc (Finset.univ.filter fun i => xorB a b i = true).card
      ≤ ((Finset.univ.filter fun i => a i = true) ∪ (Finset.univ.filter fun i => b i = true)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
        unfold xorB at hi
        cases ha : a i <;> cases hb : b i <;> simp_all
    _ ≤ _ := Finset.card_union_le _ _

/-- Consequences of the EOC. -/
lemma eoc_unit {Θ : Bits n → ℂ} {r : ℕ} (h : EOC Θ r) : nsq Θ = 1 := by
  have := h (zeroB n) (zeroB n) (by rw [weight_zeroB]; omega) (by rw [weight_zeroB]; omega)
  rw [if_pos rfl, zStr_zero, Matrix.mul_one, Matrix.one_mulVec, ip_self] at this
  exact_mod_cast this

lemma eoc_orth {Θ : Bits n → ℂ} {r : ℕ} (h : EOC Θ r) (a b : Bits n) (ha : weight a ≤ r)
    (hb : weight b ≤ r) (hab : a ≠ b) : ip (zStr a *ᵥ Θ) (zStr b *ᵥ Θ) = 0 := by
  have := h a b ha hb
  rw [if_neg hab, zStr_mul] at this
  rw [ip_z]; exact this

lemma eoc_vanish {Θ : Bits n → ℂ} {r : ℕ} (h : EOC Θ r) (c : Bits n) (hc1 : 1 ≤ weight c)
    (hc2 : weight c ≤ 2 * r) : ip Θ (zStr c *ᵥ Θ) = 0 := by
  obtain ⟨A, hA, hAcard⟩ := Finset.exists_subset_card_eq
    (s := Finset.univ.filter fun i => c i = true) (n := min (weight c) r) (min_le_left _ _)
  set a : Bits n := fun i => decide (i ∈ A) with ha
  set b : Bits n := xorB c a with hb
  have hwa : weight a = min (weight c) r := by
    unfold weight
    have : (Finset.univ.filter fun i => a i = true) = A := by ext i; simp [ha]
    rw [this, hAcard]; rfl
  have hab : xorB a b = c := by
    funext i; rw [hb]; unfold xorB; cases a i <;> cases c i <;> simp
  have hwb : weight b ≤ r := by
    have hsuppb : (Finset.univ.filter fun i => b i = true) =
        (Finset.univ.filter fun i => c i = true) \ A := by
      ext i
      simp only [hb, ha, xorB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      by_cases hi : i ∈ A
      · have := hA hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        simp [hi, this]
      · simp [hi]
    unfold weight
    rw [hsuppb, Finset.card_sdiff_of_subset hA, hAcard]
    have : (Finset.univ.filter fun i => c i = true).card = weight c := rfl
    omega
  have hne : a ≠ b := by
    intro hab'
    rw [hab', xorB_self] at hab
    rw [← hab, weight_zeroB] at hc1
    omega
  have := eoc_orth h a b (by rw [hwa]; exact min_le_right _ _) hwb hne
  rw [ip_z, hab] at this
  exact this

lemma unit_z {Θ : Bits n → ℂ} (hΘ : nsq Θ = 1) (a : Bits n) : nsq (zStr a *ᵥ Θ) = 1 := by
  rw [nsq_z, hΘ]

lemma testProj_orth {Θ : Bits n → ℂ} (hΘ : nsq Θ = 1) (a : Bits n) : OrthP (testProj Θ a) :=
  orth_proj (unit_z hΘ a)

lemma rejProd_zero (Θ : Bits n → ℂ) (ord : List (Bits n)) : rejProd Θ (ord.take 0) = 1 := by
  simp [rejProd]

lemma rejProd_succ (Θ : Bits n → ℂ) (ord : List (Bits n)) (k : ℕ) (hk : k < ord.length) :
    rejProd Θ (ord.take (k + 1)) = (1 - testProj Θ ord[k]) * rejProd Θ (ord.take k) := by
  unfold rejProd
  rw [List.take_add_one, List.getElem?_eq_getElem hk]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.prod_append, List.prod_cons, List.prod_nil, mul_one]

end spec


section main

variable {n : ℕ}

lemma nsq_smul (c : ℂ) (x : Bits n → ℂ) : nsq (c • x) = ‖c‖ ^ 2 * nsq x := by
  unfold nsq; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow]

/-- Completeness of the sequential test: the outcome probabilities sum to `‖v‖²`. -/
lemma complete (Θ : Bits n → ℂ) (hΘ : nsq Θ = 1) (ord : List (Bits n)) (v : Bits n → ℂ) :
    ∑ o : Option (Fin ord.length), nsq (measOp Θ ord o *ᵥ v) = nsq v := by
  have hstep : ∀ k (hk : k < ord.length), nsq (rejProd Θ (ord.take k) *ᵥ v) =
      nsq (testProj Θ ord[k] *ᵥ (rejProd Θ (ord.take k) *ᵥ v)) +
        nsq (rejProd Θ (ord.take (k + 1)) *ᵥ v) := by
    intro k hk
    rw [rejProd_succ Θ ord k hk, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    exact pyth (testProj_orth hΘ _) _
  rw [Fintype.sum_option]
  have h1 : ∀ k : Fin ord.length, nsq (measOp Θ ord (some k) *ᵥ v) =
      nsq (rejProd Θ (ord.take k.val) *ᵥ v) - nsq (rejProd Θ (ord.take (k.val + 1)) *ᵥ v) := by
    intro k
    have := hstep k.val k.isLt
    simp only [measOp, ← Matrix.mulVec_mulVec, List.get_eq_getElem]
    linarith
  rw [Finset.sum_congr rfl (fun k _ => h1 k)]
  rw [Fin.sum_univ_eq_sum_range (fun k => nsq (rejProd Θ (ord.take k) *ᵥ v) -
    nsq (rejProd Θ (ord.take (k + 1)) *ᵥ v)) ord.length]
  rw [Finset.sum_range_sub', rejProd_zero, Matrix.one_mulVec]
  simp only [measOp, List.take_length]
  ring

end main


end L16

/-- **Lemma 16** (Failure probability of the error pattern identification; arXiv:2609.31596v1,
Lemma 16, p. 51). Suppose the seed state satisfies the EOC (A2) for `r` errors. Let `e` be the index
error pattern of a query block and `ê ∈ K_{r_seq}` the accepted candidate of the sequential recovery
in this block. Then `Pr[ê ≠ e | e] ≤ 0` if `e ∈ K_r`;
`≤ 4 ∑_{e' ∈ K_{r_seq}, e' ≺ e, |e ⊕ e'| > 2r} |⟨Θ_s|Z^{e⊕e'}|Θ_s⟩|²` if `e ∈ K_{r_seq}`, `e ∉ K_r`;
`≤ 1` if `e ∉ K_{r_seq}` (C19).
Standing assumption `r ≤ r_seq ≤ n` (PDF 45, 48); `≺` is the admissible test order `ord`. -/
theorem solution {n : ℕ} (Θs : Bits n → ℂ) (r rseq : ℕ) (hr : r ≤ rseq) (hrseq : rseq ≤ n)
    (hEOC : EOC Θs r) (ord : List (Bits n)) (hord : AdmissibleOrder n rseq ord) (e : Bits n) :
    (weight e ≤ r → misProb Θs ord e ≤ 0) ∧
    (r < weight e → weight e ≤ rseq →
      misProb Θs ord e ≤ 4 * ∑ e' : Bits n,
        if e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e ∧ 2 * r < weight (xorB e e') then
          ‖ip Θs (zStr (xorB e e') *ᵥ Θs)‖ ^ 2 else 0) ∧
    (rseq < weight e → misProb Θs ord e ≤ 1) := by
  have hΘ := L16.eoc_unit hEOC
  obtain ⟨hnd, hmem, hpw⟩ := hord
  set v := zStr e *ᵥ Θs with hvdef
  have hv : L16.nsq v = 1 := L16.unit_z hΘ e
  have hmis : misProb Θs ord e = ∑ o : Option (Fin ord.length),
      (if accepted ord o = e then 0 else L16.nsq (measOp Θs ord o *ᵥ v)) := by
    unfold misProb; simp_rw [L16.vnorm_sq]; rfl
  have hcomp := L16.complete Θs hΘ ord v
  have hle_all : misProb Θs ord e ≤ 1 := by
    rw [hmis, ← hv, ← hcomp]
    apply Finset.sum_le_sum
    intro o _
    split_ifs
    · exact L16.nsq_nonneg _
    · exact le_rfl
  -- the testing projector of `e` fixes `v`
  have hPe : testProj Θs e *ᵥ v = v := by
    have : testProj Θs e = proj v := rfl
    rw [this, L16.proj_mulVec, L16.ip_self, hv]; simp
  -- position of `e` in the order
  have hpos : ∀ he : e ∈ ord, ∀ t (ht : t < ord.idxOf e),
      ord[t]'(lt_trans ht (List.idxOf_lt_length_of_mem he)) ≠ e ∧
      weight (ord[t]'(lt_trans ht (List.idxOf_lt_length_of_mem he))) ≤ weight e := by
    intro he t ht
    have hK := List.idxOf_lt_length_of_mem he
    constructor
    · intro h
      have := List.get_idxOf hnd ⟨t, lt_trans ht hK⟩
      simp only [List.get_eq_getElem] at this
      rw [h] at this
      omega
    · have := hpw.rel_get_of_lt (a := ⟨t, lt_trans ht hK⟩) (b := ⟨ord.idxOf e, hK⟩) ht
      simp only [List.get_eq_getElem, List.getElem_idxOf] at this
      exact this
  refine ⟨?_, ?_, fun _ => hle_all⟩
  · -- Case 1: `e ∈ K_r` is always identified
    intro hw
    have he : e ∈ ord := (hmem e).mpr (le_trans hw hr)
    set K := ord.idxOf e with hKdef
    have hK : K < ord.length := List.idxOf_lt_length_of_mem he
    have hget : ord[K] = e := List.getElem_idxOf hK
    have hA : ∀ k (hk : k ≤ K), rejProd Θs (ord.take k) *ᵥ v = v := by
      intro k hk
      induction k with
      | zero => rw [L16.rejProd_zero, Matrix.one_mulVec]
      | succ k ih =>
        have hkK : k < K := by omega
        rw [L16.rejProd_succ Θs ord k (lt_trans hkK hK), ← Matrix.mulVec_mulVec, ih (by omega),
          Matrix.sub_mulVec, Matrix.one_mulVec]
        obtain ⟨hne, hwt⟩ := hpos he k hkK
        unfold testProj
        rw [L16.proj_mulVec, L16.eoc_orth hEOC _ _ (le_trans hwt hw) hw hne]
        simp
    have hB : ∀ k, K < k → k ≤ ord.length → rejProd Θs (ord.take k) *ᵥ v = 0 := by
      intro k hk1 hk2
      induction k with
      | zero => omega
      | succ k ih =>
        rw [L16.rejProd_succ Θs ord k (by omega), ← Matrix.mulVec_mulVec]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk1) with h | h
        · subst h
          rw [hA K le_rfl, Matrix.sub_mulVec, Matrix.one_mulVec, hget, hPe, sub_self]
        · rw [ih h (by omega), Matrix.mulVec_zero]
    have hzero : ∀ o : Option (Fin ord.length),
        (if accepted ord o = e then 0 else L16.nsq (measOp Θs ord o *ᵥ v)) = 0 := by
      intro o
      split_ifs with hacc
      · rfl
      · cases o with
        | none =>
          simp only [measOp]
          have := hB ord.length hK le_rfl
          rw [List.take_length] at this
          rw [this, L16.nsq_zero]
        | some k =>
          simp only [measOp, ← Matrix.mulVec_mulVec, List.get_eq_getElem]
          rcases lt_trichotomy k.val K with h | h | h
          · rw [hA k.val h.le]
            obtain ⟨hne, hwt⟩ := hpos he k.val h
            unfold testProj
            rw [L16.proj_mulVec, L16.eoc_orth hEOC _ _ (le_trans hwt hw) hw hne]
            simp [L16.nsq_zero]
          · exfalso; apply hacc
            simp only [accepted, List.get_eq_getElem]
            have : ord[k.val] = ord[K] := by congr 1
            rw [this, hget]
          · rw [hB k.val h k.isLt.le, Matrix.mulVec_zero, L16.nsq_zero]
    rw [hmis, Finset.sum_congr rfl (fun o _ => hzero o), Finset.sum_const_zero]
  · -- Case 2: `e ∈ K_{r_seq} \ K_r`, Gao's quantum union bound
    intro hw1 hw2
    have he : e ∈ ord := (hmem e).mpr hw2
    set K := ord.idxOf e with hKdef
    have hK : K < ord.length := List.idxOf_lt_length_of_mem he
    have hget : ord[K] = e := List.getElem_idxOf hK
    -- the probability of not accepting `e`
    have hstep1 : misProb Θs ord e ≤ 1 - L16.nsq (measOp Θs ord (some ⟨K, hK⟩) *ᵥ v) := by
      rw [hmis, ← hv, ← hcomp]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (some ⟨K, hK⟩)),
        ← Finset.add_sum_erase (Finset.univ) (fun o => L16.nsq (measOp Θs ord o *ᵥ v))
          (Finset.mem_univ (some ⟨K, hK⟩))]
      have hacc : accepted ord (some ⟨K, hK⟩) = e := by
        simp only [accepted, List.get_eq_getElem]; exact hget
      rw [if_pos hacc, zero_add, add_sub_cancel_left]
      apply Finset.sum_le_sum
      intro o _
      split_ifs
      · exact L16.nsq_nonneg _
      · exact le_rfl
    -- the projector sequence
    let P : ℕ → Matrix (Bits n) (Bits n) ℂ := fun t =>
      if t < K then 1 - testProj Θs (ord.getD t (zeroB n)) else testProj Θs e
    have hP : ∀ t, L16.OrthP (P t) := by
      intro t
      by_cases ht : t < K
      · simp only [P, if_pos ht]; exact L16.orth_one_sub (L16.testProj_orth hΘ _)
      · simp only [P, if_neg ht]; exact L16.testProj_orth hΘ _
    let u : ℕ → Bits n → ℂ := fun t => Nat.rec v (fun t ut => P t *ᵥ ut) t
    have hu0 : u 0 = v := rfl
    have hu : ∀ t, u (t + 1) = P t *ᵥ u t := fun t => rfl
    have hR : ∀ t, t ≤ K → u t = rejProd Θs (ord.take t) *ᵥ v := by
      intro t ht
      induction t with
      | zero => rw [hu0, L16.rejProd_zero, Matrix.one_mulVec]
      | succ t ih =>
        have htK : t < K := by omega
        rw [hu, ih (by omega), L16.rejProd_succ Θs ord t (lt_trans htK hK), ← Matrix.mulVec_mulVec]
        simp only [P, if_pos htK, List.getD_eq_getElem _ _ (lt_trans htK hK)]
    have hlast : u (K + 1) = measOp Θs ord (some ⟨K, hK⟩) *ᵥ v := by
      rw [hu, hR K le_rfl]
      simp only [P, lt_irrefl, if_false, measOp, ← Matrix.mulVec_mulVec, List.get_eq_getElem, hget]
    have hgao := L16.gao P hP v u hu0 hu (K + 1)
    rw [hlast] at hgao
    -- the error terms
    have heps : ∀ t ∈ Finset.range (K + 1), L16.nsq (v - P t *ᵥ v) =
        if t < K then ‖ip Θs (zStr (xorB e (ord.getD t (zeroB n))) *ᵥ Θs)‖ ^ 2 else 0 := by
      intro t _
      by_cases ht : t < K
      · simp only [P, if_pos ht, Matrix.sub_mulVec, Matrix.one_mulVec, sub_sub_cancel]
        unfold testProj
        rw [L16.proj_mulVec, L16.nsq_smul, L16.unit_z hΘ, mul_one, hvdef, L16.ip_z,
          L16.xorB_comm]
      · simp only [P, if_neg ht, hPe, sub_self, L16.nsq_zero]
    rw [Finset.sum_congr rfl heps, Finset.sum_range_succ, if_neg (lt_irrefl K), add_zero] at hgao
    have hsum1 : ∑ t ∈ Finset.range K,
        (if t < K then ‖ip Θs (zStr (xorB e (ord.getD t (zeroB n))) *ᵥ Θs)‖ ^ 2 else 0) =
        ∑ t ∈ Finset.range K, ‖ip Θs (zStr (xorB e (ord.getD t (zeroB n))) *ᵥ Θs)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [if_pos (Finset.mem_range.mp ht)]
    rw [hsum1] at hgao
    -- reindex the sum over the earlier candidates
    have hsum2 : ∑ t ∈ Finset.range K, ‖ip Θs (zStr (xorB e (ord.getD t (zeroB n))) *ᵥ Θs)‖ ^ 2 =
        ∑ e' : Bits n, if e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e ∧ 2 * r < weight (xorB e e') then
          ‖ip Θs (zStr (xorB e e') *ᵥ Θs)‖ ^ 2 else 0 := by
      have h1 : ∀ e' : Bits n, (if e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e ∧
          2 * r < weight (xorB e e') then ‖ip Θs (zStr (xorB e e') *ᵥ Θs)‖ ^ 2 else 0) =
          if e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e then
            ‖ip Θs (zStr (xorB e e') *ᵥ Θs)‖ ^ 2 else 0 := by
        intro e'
        by_cases h : e' ∈ ord ∧ ord.idxOf e' < ord.idxOf e
        · rw [if_pos h]
          by_cases hw : 2 * r < weight (xorB e e')
          · rw [if_pos ⟨h.1, h.2, hw⟩]
          · rw [if_neg (fun h' => hw h'.2.2)]
            have hne : e ≠ e' := by
              intro hee; rw [← hee] at h; exact lt_irrefl _ h.2
            rw [L16.eoc_vanish hEOC _ (L16.weight_pos_of_ne e e' hne) (by omega)]
            simp
        · rw [if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
      simp_rw [h1]
      rw [← Finset.sum_filter]
      apply Finset.sum_nbij' (fun t => ord.getD t (zeroB n)) (fun e' => ord.idxOf e')
      · intro t ht
        have ht' : t < K := Finset.mem_range.mp ht
        have htl : t < ord.length := lt_trans ht' hK
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          List.getD_eq_getElem _ _ htl]
        refine ⟨List.getElem_mem htl, ?_⟩
        have := List.get_idxOf hnd ⟨t, htl⟩
        simp only [List.get_eq_getElem] at this
        rw [this]; exact ht'
      · intro e' he'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
        exact Finset.mem_range.mpr he'.2
      · intro t ht
        have htl : t < ord.length := lt_trans (Finset.mem_range.mp ht) hK
        simp only [List.getD_eq_getElem _ _ htl]
        have := List.get_idxOf hnd ⟨t, htl⟩
        simpa only [List.get_eq_getElem] using this
      · intro e' he'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
        rw [List.getD_eq_getElem _ _ (List.idxOf_lt_length_of_mem he'.1), List.getElem_idxOf]
      · intro t _; rfl
    rw [hsum2] at hgao
    have := L16.nsq_nonneg (v - measOp Θs ord (some ⟨K, hK⟩) *ᵥ v)
    rw [hv] at hgao
    linarith

