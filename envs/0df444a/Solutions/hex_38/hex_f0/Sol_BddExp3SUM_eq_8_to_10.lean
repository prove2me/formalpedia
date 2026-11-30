-- Prove2me | solution 1 for BddExp3SUM.eq_8_to_10
-- status  : ACCEPTED   (prove)
-- author  : @jdenwood
-- created : 2026-11-28T21:26:15.146463+00:00
-- url     : https://prove2.me/submissions/e6b1ce46-000e-4d13-97bc-8142d834359b

import Mathlib
import Definitions.hex_6f.hex_12.Def_BddExp3SUM_Hash
import Theorems.hex_78.hex_38.Thm_BddExp3SUM_lemma_2
import Theorems.hex_0c.hex_39.Thm_BddExp3SUM_lemma_4

namespace Sol_BX_eq_8_to_10
open BddExp3SUM

/-! ## Generic finite-probability facts -/

/-- Linearity of expectation for a count. -/
lemma exp_card {Ω X : Type*} [Fintype Ω] (T : Finset X) (E : Ω → X → Prop)
    [∀ ω, DecidablePred (E ω)] :
    uniformExp (fun ω => ((T.filter (E ω)).card : ℝ)) =
      ∑ x ∈ T, uniformProb (fun ω => E ω x) := by
  classical
  unfold uniformExp uniformProb
  rw [← Finset.sum_div]
  congr 1
  simp only [Finset.card_filter]
  push_cast
  rw [Finset.sum_comm]

lemma uniformProb_congr {Ω : Type*} [Fintype Ω] {E F : Ω → Prop} (hEF : ∀ ω, E ω ↔ F ω) :
    uniformProb E = uniformProb F := by
  have : E = F := funext fun ω => propext (hEF ω)
  rw [this]

lemma uniformProb_eq {Ω : Type*} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    uniformProb E = ((Finset.univ.filter E).card : ℝ) / Fintype.card Ω := by
  unfold uniformProb
  congr

lemma prob_and_true {Ω : Type*} [Fintype Ω] {A : Prop} (hA : A) (B : Ω → Prop) :
    uniformProb (fun ω => A ∧ B ω) = uniformProb B :=
  uniformProb_congr fun ω => by simp [hA]

lemma prob_and_false {Ω : Type*} [Fintype Ω] {A : Prop} (hA : ¬ A) (B : Ω → Prop) :
    uniformProb (fun ω => A ∧ B ω) = 0 := by
  simp [uniformProb, hA]

lemma prob_nonneg {Ω : Type*} [Fintype Ω] (B : Ω → Prop) : 0 ≤ uniformProb B := by
  unfold uniformProb; positivity

lemma markov {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (t c : ℝ) (ht : 0 < t) (hE : uniformExp f ≤ c) :
    uniformProb (fun ω => t < f ω) ≤ c / t := by
  classical
  unfold uniformExp at hE
  unfold uniformProb
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hN] at hE
  rw [div_le_div_iff₀ hN ht]
  calc ((Finset.univ.filter fun ω => t < f ω).card : ℝ) * t
      = ∑ ω ∈ Finset.univ.filter (fun ω => t < f ω), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t < f ω), f ω :=
        Finset.sum_le_sum fun ω hω => (Finset.mem_filter.1 hω).2.le
    _ ≤ ∑ ω, f ω :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => hf _
    _ ≤ c * Fintype.card Ω := hE

lemma prob_and_ge {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A B : Ω → Prop) :
    1 - uniformProb (fun ω => ¬ A ω) - uniformProb (fun ω => ¬ B ω) ≤
      uniformProb (fun ω => A ω ∧ B ω) := by
  classical
  rw [uniformProb_eq, uniformProb_eq, uniformProb_eq]
  have hN : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset Ω)) (fun ω => A ω ∧ B ω)
  have h2 : (Finset.univ.filter fun ω => ¬ (A ω ∧ B ω)) ⊆
      (Finset.univ.filter fun ω => ¬ A ω) ∪ (Finset.univ.filter fun ω => ¬ B ω) := by
    intro ω; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have h3 := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have key : (Fintype.card Ω : ℝ) ≤ (Finset.univ.filter fun ω => A ω ∧ B ω).card +
      (Finset.univ.filter fun ω => ¬ A ω).card + (Finset.univ.filter fun ω => ¬ B ω).card := by
    rw [Finset.card_univ] at h1
    have : (Fintype.card Ω) ≤ (Finset.univ.filter fun ω => A ω ∧ B ω).card +
      ((Finset.univ.filter fun ω => ¬ A ω).card + (Finset.univ.filter fun ω => ¬ B ω).card) := by
      omega
    exact_mod_cast (show _ ≤ _ from this).trans (le_of_eq (by ring))
  rw [show (1 : ℝ) = Fintype.card Ω / Fintype.card Ω from (div_self hN.ne').symm,
    ← sub_div, ← sub_div]
  apply div_le_div_of_nonneg_right _ hN.le
  linarith

/-! ## Certificate facts -/

variable {M r n k q e p : ℕ} [NeZero M] {S U : Fin 3 → Finset (Grp M r)}

lemma mem_Dvs_of (h : Cert M r n S U k q e p) {d : ℕ} (hd : d ∈ Nat.divisors e) (hd1 : 1 < d) :
    d ∈ Dvs M := by
  have he := h.e_mem
  simp only [Dvs, Finset.mem_filter, Nat.mem_divisors] at he hd ⊢
  exact ⟨⟨hd.1.trans he.1.1, NeZero.ne M⟩, hd1⟩

lemma order_mem (h : Cert M r n S U k q e p) {v : Grp M r} (hv : v ∈ H M r e) (hv0 : v ≠ 0) :
    addOrderOf v ∈ (Nat.divisors e).filter (fun d => 1 < d) := by
  have he := h.e_mem
  simp only [Dvs, Finset.mem_filter, Nat.mem_divisors] at he
  have hev : e • v = 0 := hv
  have hdvd : addOrderOf v ∣ e := addOrderOf_dvd_of_nsmul_eq_zero hev
  have hpos : 0 < addOrderOf v := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hne1 : addOrderOf v ≠ 1 := fun h1 => hv0 (AddMonoid.addOrderOf_eq_one_iff.mp h1)
  simp only [Finset.mem_filter, Nat.mem_divisors]
  exact ⟨⟨hdvd, by omega⟩, by omega⟩

lemma R_pos (M n : ℕ) : (0 : ℝ) < R M n := by
  unfold R; positivity

lemma σ_pos (h : Cert M r n S U k q e p) : (0 : ℝ) < σ M n := by
  rcases (Nat.cast_nonneg (σ M n) : (0 : ℝ) ≤ σ M n).lt_or_eq with hσ | hσ
  · exact hσ
  · have := h.certificate
    rw [← hσ, div_zero] at this
    exact absurd this (not_lt.mpr (by positivity))

lemma L_pos (h : Cert M r n S U k q e p) : (0 : ℝ) < Lcard M := by
  have : 0 < Lcard M := Finset.card_pos.mpr ⟨e, h.e_mem⟩
  exact_mod_cast this

lemma pq_le_R (h : Cert M r n S U k q e p) : (p : ℝ) ^ q ≤ R M n := by
  have hR : R M n ≠ 0 := by unfold R; positivity
  have := Nat.pow_log_le_self p hR
  rw [h.q_eq]; exact_mod_cast this

/-! ## The clauses -/

lemma clause1 (h : Cert M r n S U k q e p) :
    ∀ d ∈ Nat.divisors e, 1 < d → (countOrder U d : ℝ) < 2 * sMin S U d * (n : ℝ) ^ 2 := by
  intro d hd hd1
  have hlem := ((lemma_2 h.toSubinst).1 d (mem_Dvs_of h hd hd1)).1
  refine lt_of_le_of_lt ?_ hlem
  have : countOrder U d ≤ countIn U d := by
    unfold countOrder countIn
    apply Finset.card_le_card
    intro Q
    simp only [Finset.mem_filter]
    rintro ⟨hQ, ho⟩
    refine ⟨hQ, ?_⟩
    show d • (Q.1 + Q.2.1 + Q.2.2) = 0
    rw [← ho]
    exact addOrderOf_nsmul_eq_zero _
  exact_mod_cast this

/-- Per-triple bound for `K`. -/
lemma probK_le (h : Cert M r n S U k q e p) (v : Grp M r) :
    uniformProb (fun u : Fin (k + q) → Grp M r => v ≠ 0 ∧ KHash e u v = 0) ≤
      ∑ d ∈ (Nat.divisors e).filter (fun d => 1 < d),
        if addOrderOf v = d then ((d : ℝ) ^ (k + q))⁻¹ else 0 := by
  have L4 := lemma_4 (M := M) (r := r) (k := k) (q := q) h.e_mem h.p_prime h.p_dvd_e h.p_dvd
  have hnn : 0 ≤ ∑ d ∈ (Nat.divisors e).filter (fun d => 1 < d),
      (if addOrderOf v = d then ((d : ℝ) ^ (k + q))⁻¹ else 0) :=
    Finset.sum_nonneg fun d _ => by split_ifs <;> positivity
  by_cases hv0 : v = 0
  · rw [prob_and_false (not_not.mpr hv0)]; exact hnn
  rw [prob_and_true hv0]
  by_cases hv : v ∈ H M r e
  · rw [(L4.2.1 v hv hv0).1, Finset.sum_ite_eq, if_pos (order_mem h hv hv0)]
  · rw [(L4.2.2 v hv).1]; exact hnn

/-- Per-triple bound comparing `π` with `K`. -/
lemma probPi_le (h : Cert M r n S U k q e p) (v : Grp M r) :
    uniformProb (fun u : Fin (k + q) → Grp M r => v ≠ 0 ∧ piHash h.p_dvd e u v = 0) ≤
      (p : ℝ) ^ q * uniformProb (fun u : Fin (k + q) → Grp M r => v ≠ 0 ∧ KHash e u v = 0) := by
  have L4 := lemma_4 (M := M) (r := r) (k := k) (q := q) h.e_mem h.p_prime h.p_dvd_e h.p_dvd
  by_cases hv0 : v = 0
  · rw [prob_and_false (not_not.mpr hv0), prob_and_false (not_not.mpr hv0), mul_zero]
  rw [prob_and_true hv0, prob_and_true hv0]
  by_cases hv : v ∈ H M r e
  · rw [(L4.2.1 v hv hv0).2.1, (L4.2.1 v hv hv0).1]; exact (L4.2.1 v hv hv0).2.2
  · rw [(L4.2.2 v hv).1, (L4.2.2 v hv).2, mul_zero]

lemma expF_eq (U : Fin 3 → Finset (Grp M r)) (k q e : ℕ) :
    uniformExp (fun u : Fin (k + q) → Grp M r => (countFalse U (KHash e u) : ℝ)) =
      ∑ Q ∈ U 0 ×ˢ U 1 ×ˢ U 2, uniformProb (fun u : Fin (k + q) → Grp M r =>
        Q.1 + Q.2.1 + Q.2.2 ≠ 0 ∧ KHash e u (Q.1 + Q.2.1 + Q.2.2) = 0) := by
  unfold countFalse
  rw [exp_card]

lemma clause2 (h : Cert M r n S U k q e p) :
    uniformExp (fun u : Fin (k + q) → Grp M r => (countFalse U (KHash e u) : ℝ)) ≤
      ∑ d ∈ (Nat.divisors e).filter (fun d => 1 < d),
        2 * (sMin S U d : ℝ) * (n : ℝ) ^ 2 * ((d : ℝ) ^ (k + q))⁻¹ := by
  classical
  rw [expF_eq]
  refine (Finset.sum_le_sum fun Q _ => probK_le h (Q.1 + Q.2.1 + Q.2.2)).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun d hd => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hd' := Finset.mem_filter.1 hd
  have h1 := clause1 h d hd'.1 hd'.2
  have hc : (((U 0 ×ˢ U 1 ×ˢ U 2).filter
      fun Q => addOrderOf (Q.1 + Q.2.1 + Q.2.2) = d).card : ℝ) = countOrder U d := by
    unfold countOrder; congr 1
  rw [hc]
  exact mul_le_mul_of_nonneg_right h1.le (by positivity)

lemma clause3 (h : Cert M r n S U k q e p) :
    ∑ d ∈ (Nat.divisors e).filter (fun d => 1 < d),
        2 * (sMin S U d : ℝ) * (n : ℝ) ^ 2 * ((d : ℝ) ^ (k + q))⁻¹ ≤
      2 * Lcard M * σ M n * (n : ℝ) ^ 2 / R M n := by
  have hR := R_pos M n
  have hterm : ∀ d ∈ (Nat.divisors e).filter (fun d => 1 < d),
      2 * (sMin S U d : ℝ) * (n : ℝ) ^ 2 * ((d : ℝ) ^ (k + q))⁻¹ ≤
        2 * σ M n * (n : ℝ) ^ 2 / R M n := by
    intro d hd
    have hd' := Finset.mem_filter.1 hd
    have hDvs := mem_Dvs_of h hd'.1 hd'.2
    have hl : ((sMin S U d * R M n : ℕ) : ℝ) ≤ ((d ^ (k + q) * σ M n : ℕ) : ℝ) :=
      by exact_mod_cast h.least.1 d hDvs
    push_cast at hl
    have hdpos : (0 : ℝ) < (d : ℝ) ^ (k + q) := by
      have : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
      positivity
    rw [← div_eq_mul_inv, div_le_div_iff₀ hdpos hR]
    have hn : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hl hn]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (((Nat.divisors e).filter (fun d => 1 < d)).card : ℝ) ≤ Lcard M := by
    have : (Nat.divisors e).filter (fun d => 1 < d) ⊆ Dvs M := fun d hd =>
      mem_Dvs_of h (Finset.mem_filter.1 hd).1 (Finset.mem_filter.1 hd).2
    exact_mod_cast Finset.card_le_card this
  have hx : (0 : ℝ) ≤ 2 * σ M n * (n : ℝ) ^ 2 / R M n := by positivity
  calc _ ≤ (Lcard M : ℝ) * (2 * σ M n * (n : ℝ) ^ 2 / R M n) :=
        mul_le_mul_of_nonneg_right hcard hx
    _ = _ := by ring

open Classical in
lemma ker_sub_zero (U : Fin 3 → Finset (Grp M r)) {T : Type*} [AddCommGroup T]
    (φ : Grp M r →+ T) :
    (countKer U φ : ℝ) - countZero U =
      (((U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q =>
        Q.1 + Q.2.1 + Q.2.2 ≠ 0 ∧ φ (Q.1 + Q.2.1 + Q.2.2) = 0).card : ℝ) := by
  have h1 := Finset.card_filter_add_card_filter_not
    (s := (U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q => φ (Q.1 + Q.2.1 + Q.2.2) = 0)
    (fun Q => Q.1 + Q.2.1 + Q.2.2 = 0)
  rw [Finset.filter_filter, Finset.filter_filter] at h1
  have e1 : ((U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q =>
      φ (Q.1 + Q.2.1 + Q.2.2) = 0 ∧ Q.1 + Q.2.1 + Q.2.2 = 0) =
      (U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q => Q.1 + Q.2.1 + Q.2.2 = 0 := by
    apply Finset.filter_congr
    intro Q _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h, map_zero], h⟩
  have e2 : ((U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q =>
      φ (Q.1 + Q.2.1 + Q.2.2) = 0 ∧ ¬ Q.1 + Q.2.1 + Q.2.2 = 0) =
      (U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q =>
        Q.1 + Q.2.1 + Q.2.2 ≠ 0 ∧ φ (Q.1 + Q.2.1 + Q.2.2) = 0 := by
    apply Finset.filter_congr
    intro Q _
    exact And.comm
  rw [e1, e2] at h1
  unfold countKer countZero
  rw [← h1]
  push_cast
  ring

lemma clause4 (h : Cert M r n S U k q e p) :
    uniformExp (fun u : Fin (k + q) → Grp M r =>
        (countKer U (piHash h.p_dvd e u) : ℝ) - countZero U) ≤
      (p : ℝ) ^ q * uniformExp (fun u : Fin (k + q) → Grp M r =>
        (countFalse U (KHash e u) : ℝ)) := by
  classical
  have hf : (fun u : Fin (k + q) → Grp M r =>
      (countKer U (piHash h.p_dvd e u) : ℝ) - countZero U) = fun u : Fin (k + q) → Grp M r =>
      (((U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q =>
        Q.1 + Q.2.1 + Q.2.2 ≠ 0 ∧ piHash h.p_dvd e u (Q.1 + Q.2.1 + Q.2.2) = 0).card : ℝ) := by
    funext u; rw [ker_sub_zero]; congr 2; ext Q; simp only [Finset.mem_filter]
  rw [hf, exp_card _ (fun (u : Fin (k + q) → Grp M r) (Q : Grp M r × Grp M r × Grp M r) =>
    Q.1 + Q.2.1 + Q.2.2 ≠ 0 ∧ piHash h.p_dvd e u (Q.1 + Q.2.1 + Q.2.2) = 0), expF_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun Q _ => probPi_le h _

lemma clause7 (h : Cert M r n S U k q e p) : (countZero U : ℝ) ≤ (n : ℝ) ^ 2 := by
  have hsub : ∀ i, U i ⊆ S i := by
    intro i
    obtain ⟨x, _, hx⟩ := h.isProfile i
    rw [hx]; exact Finset.filter_subset _ _
  have hinj : Set.InjOn (fun Q : Grp M r × Grp M r × Grp M r => (Q.1, Q.2.1))
      ↑((U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q => Q.1 + Q.2.1 + Q.2.2 = 0) := by
    intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    simp only [Prod.mk.injEq] at hab
    have h3 : a.2.2 = b.2.2 := by
      have := ha.2; have := hb.2
      have : a.2.2 = -(a.1 + a.2.1) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact ha.2
      have : b.2.2 = -(b.1 + b.2.1) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact hb.2
      rw [‹a.2.2 = _›, ‹b.2.2 = _›, hab.1, hab.2]
    exact Prod.ext hab.1 (Prod.ext hab.2 h3)
  have hmaps : ∀ Q ∈ ((U 0 ×ˢ U 1 ×ˢ U 2).filter fun Q => Q.1 + Q.2.1 + Q.2.2 = 0),
      (fun Q : Grp M r × Grp M r × Grp M r => (Q.1, Q.2.1)) Q ∈ U 0 ×ˢ U 1 := by
    intro Q hQ
    simp only [Finset.mem_filter, Finset.mem_product] at hQ ⊢
    exact ⟨hQ.1.1, hQ.1.2.1⟩
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Finset.card_product] at hc
  have h0 := (Finset.card_le_card (hsub 0)).trans (h.card_le 0)
  have h1 := (Finset.card_le_card (hsub 1)).trans (h.card_le 1)
  have : countZero U ≤ n * n := by
    unfold countZero
    exact hc.trans (Nat.mul_le_mul h0 h1)
  rw [sq]; exact_mod_cast this

lemma clause6 (h : Cert M r n S U k q e p) :
    5 / 6 ≤ uniformProb (fun u : Fin (k + q) → Grp M r =>
      GoodEvent n U (piHash h.p_dvd e u) (KHash e u)) := by
  classical
  have hR := R_pos M n
  have hσ := σ_pos h
  have hL := L_pos h
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := h.n_ge; omega : 0 < n)
  set X : ℝ := Lcard M * σ M n * (n : ℝ) ^ 2 with hX
  have hXpos : 0 < X := by positivity
  have hEF : uniformExp (fun u : Fin (k + q) → Grp M r => (countFalse U (KHash e u) : ℝ)) ≤
      2 * X / R M n := by
    have := (clause2 h).trans (clause3 h)
    rw [hX]; linarith [show 2 * (Lcard M : ℝ) * σ M n * n ^ 2 / R M n =
      2 * (Lcard M * σ M n * n ^ 2) / R M n by ring]
  have hpq : (p : ℝ) ^ q * uniformExp (fun u : Fin (k + q) → Grp M r =>
      (countFalse U (KHash e u) : ℝ)) ≤ 2 * X := by
    have hE0 : 0 ≤ uniformExp (fun u : Fin (k + q) → Grp M r =>
        (countFalse U (KHash e u) : ℝ)) := by unfold uniformExp; positivity
    calc _ ≤ (R M n : ℝ) * (2 * X / R M n) :=
          mul_le_mul (pq_le_R h) hEF hE0 hR.le
      _ = 2 * X := by field_simp
  have hEK := (clause4 h).trans hpq
  have m1 := markov (fun u : Fin (k + q) → Grp M r => (countFalse U (KHash e u) : ℝ))
    (fun _ => Nat.cast_nonneg _) (24 * X / R M n) (2 * X / R M n) (by positivity) hEF
  have m2 := markov (fun u : Fin (k + q) → Grp M r =>
      (countKer U (piHash h.p_dvd e u) : ℝ) - countZero U)
    (fun u => by rw [ker_sub_zero]; exact Nat.cast_nonneg _) (24 * X) (2 * X)
    (by positivity) hEK
  have c1 : 2 * X / R M n / (24 * X / R M n) = 1 / 12 := by field_simp; ring
  have c2 : 2 * X / (24 * X) = 1 / 12 := by field_simp; ring
  rw [c1] at m1
  rw [c2] at m2
  have hand := prob_and_ge (Ω := Fin (k + q) → Grp M r)
    (fun u => (countFalse U (KHash e u) : ℝ) ≤ 24 * X / R M n)
    (fun u => (countKer U (piHash h.p_dvd e u) : ℝ) - countZero U ≤ 24 * X)
  simp only [not_le] at hand
  have hG : (fun u : Fin (k + q) → Grp M r =>
      GoodEvent n U (piHash h.p_dvd e u) (KHash e u)) = fun u =>
      (countFalse U (KHash e u) : ℝ) ≤ 24 * X / R M n ∧
        (countKer U (piHash h.p_dvd e u) : ℝ) - countZero U ≤ 24 * X := by
    funext u
    simp only [GoodEvent, hX]
    congr 2 <;> ring
  rw [hG]
  linarith

end Sol_BX_eq_8_to_10

open Sol_BX_eq_8_to_10 in
open BddExp3SUM in
theorem solution {M r n k q e p : ℕ} [NeZero M] {S U : Fin 3 → Finset (Grp M r)}
    (h : Cert M r n S U k q e p) :
    (∀ d ∈ Nat.divisors e, 1 < d → (countOrder U d : ℝ) < 2 * sMin S U d * (n : ℝ) ^ 2) ∧
    uniformExp (fun u : Fin (k + q) → Grp M r => (countFalse U (KHash e u) : ℝ)) ≤
      ∑ d ∈ (Nat.divisors e).filter (fun d => 1 < d),
        2 * (sMin S U d : ℝ) * (n : ℝ) ^ 2 * ((d : ℝ) ^ (k + q))⁻¹ ∧
    ∑ d ∈ (Nat.divisors e).filter (fun d => 1 < d),
        2 * (sMin S U d : ℝ) * (n : ℝ) ^ 2 * ((d : ℝ) ^ (k + q))⁻¹ ≤
      2 * Lcard M * σ M n * (n : ℝ) ^ 2 / R M n ∧
    uniformExp (fun u : Fin (k + q) → Grp M r =>
        (countKer U (piHash h.p_dvd e u) : ℝ) - countZero U) ≤
      (p : ℝ) ^ q * uniformExp (fun u : Fin (k + q) → Grp M r => (countFalse U (KHash e u) : ℝ)) ∧
    (p : ℝ) ^ q * uniformExp (fun u : Fin (k + q) → Grp M r => (countFalse U (KHash e u) : ℝ)) ≤
      2 * Lcard M * σ M n * (n : ℝ) ^ 2 ∧
    5 / 6 ≤ uniformProb (fun u : Fin (k + q) → Grp M r =>
      GoodEvent n U (piHash h.p_dvd e u) (KHash e u)) ∧
    (countZero U : ℝ) ≤ (n : ℝ) ^ 2 := by
  refine ⟨clause1 h, clause2 h, clause3 h, clause4 h, ?_, clause6 h, clause7 h⟩
  have hR := R_pos M n
  have hE0 : 0 ≤ uniformExp (fun u : Fin (k + q) → Grp M r =>
      (countFalse U (KHash e u) : ℝ)) := by unfold uniformExp; positivity
  calc _ ≤ (R M n : ℝ) * (2 * Lcard M * σ M n * (n : ℝ) ^ 2 / R M n) :=
        mul_le_mul (pq_le_R h) ((clause2 h).trans (clause3 h)) hE0 hR.le
    _ = _ := by field_simp
