-- Prove2me | solution 1 for FoundationsML.MultiClass.kernel_class_rademacher_trace_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:04.062551+00:00
-- url     : https://prove2.me/submissions/408f33d5-b439-487c-b92b-c9029c19372c

import Mathlib
import Definitions.hex_8e.hex_2d.Def_FoundationsML_MultiClass_EmpiricalRademacherComplexity_v2

open FoundationsML.MultiClass

namespace KTRAux

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- the sign of a boolean -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- the Rademacher sum `∑ σᵢ xᵢ` -/
noncomputable def vsum {n : ℕ} (x : Fin n → E) (σ : Fin n → Bool) : E := ∑ i, sg (σ i) • x i

lemma sum_split {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ σ, f σ = ∑ τ : Fin n → Bool, (f (Fin.cons true τ) + f (Fin.cons false τ)) := by
  rw [← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
    ← Finset.sum_add_distrib]
  rfl

lemma vsum_cons {n : ℕ} (x : Fin (n + 1) → E) (b : Bool) (τ : Fin n → Bool) :
    vsum x (Fin.cons b τ) = sg b • x 0 + vsum (fun i => x i.succ) τ := by
  simp only [vsum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma pair_sq (a w : E) : ‖a + w‖ ^ 2 + ‖-a + w‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_left]; ring

lemma pair_four (a w : E) :
    (‖a + w‖ ^ 2) ^ 2 + (‖-a + w‖ ^ 2) ^ 2 ≤
      2 * (‖a‖ ^ 2 + ‖w‖ ^ 2) ^ 2 + 8 * (‖a‖ ^ 2 * ‖w‖ ^ 2) := by
  rw [norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_left]
  have hc := real_inner_mul_inner_self_le a w
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hc
  nlinarith [hc]

lemma moment2 : ∀ {n : ℕ} (x : Fin n → E),
    ∑ σ, ‖vsum x σ‖ ^ 2 = (2 : ℝ) ^ n * ∑ i, ‖x i‖ ^ 2
  | 0, x => by simp [vsum]
  | n + 1, x => by
    rw [sum_split]
    simp only [vsum_cons, sg, if_true, one_smul, Bool.false_eq_true, if_false, neg_smul,
      pair_sq]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, moment2 (fun i => x i.succ),
      Fin.sum_univ_succ, Finset.sum_const]
    simp only [ Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

lemma moment4 : ∀ {n : ℕ} (x : Fin n → E),
    ∑ σ, (‖vsum x σ‖ ^ 2) ^ 2 ≤ 3 * (2 : ℝ) ^ n * (∑ i, ‖x i‖ ^ 2) ^ 2
  | 0, x => by simp [vsum]
  | n + 1, x => by
    rw [sum_split]
    simp only [vsum_cons, sg, if_true, one_smul, Bool.false_eq_true, if_false, neg_smul]
    have h1 : ∑ τ : Fin n → Bool, ((‖x 0 + vsum (fun i => x i.succ) τ‖ ^ 2) ^ 2 +
        (‖-x 0 + vsum (fun i => x i.succ) τ‖ ^ 2) ^ 2) ≤
        ∑ τ : Fin n → Bool, (2 * (‖x 0‖ ^ 2 + ‖vsum (fun i => x i.succ) τ‖ ^ 2) ^ 2 +
          8 * (‖x 0‖ ^ 2 * ‖vsum (fun i => x i.succ) τ‖ ^ 2)) :=
      Finset.sum_le_sum fun τ _ => pair_four _ _
    refine h1.trans ?_
    have e : ∀ τ : Fin n → Bool,
        2 * (‖x 0‖ ^ 2 + ‖vsum (fun i => x i.succ) τ‖ ^ 2) ^ 2 +
          8 * (‖x 0‖ ^ 2 * ‖vsum (fun i => x i.succ) τ‖ ^ 2) =
        2 * (‖x 0‖ ^ 2) ^ 2 + 12 * ‖x 0‖ ^ 2 * ‖vsum (fun i => x i.succ) τ‖ ^ 2 +
          2 * (‖vsum (fun i => x i.succ) τ‖ ^ 2) ^ 2 := fun τ => by ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 := moment2 (fun i => x i.succ)
    have h4 := moment4 (fun i => x i.succ)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    rw [Fin.sum_univ_succ]
    rw [h2]
    set T := ∑ i : Fin n, ‖x i.succ‖ ^ 2
    set a := ‖x 0‖ ^ 2
    have hp : (0 : ℝ) < 2 ^ n := by positivity
    have ha : 0 ≤ a := by positivity
    have hT : 0 ≤ T := by positivity
    push_cast
    rw [show (2:ℝ) ^ (n + 1) = 2 ^ n * 2 from pow_succ 2 n]
    nlinarith [mul_nonneg hp.le (mul_nonneg ha ha), h4]

end KTRAux

open KTRAux in
open Finset in
theorem solution {X Hb : Type*} [NormedAddCommGroup Hb] [InnerProductSpace ℝ Hb]
    (Φ : X → Hb) (K : X → X → ℝ) (hK : ∀ x y, K x y = (inner (𝕜 := ℝ) (Φ x) (Φ y) : ℝ))
    {m : ℕ} (hm : 0 < m) (S : Fin m → X) (Λ : ℝ) (hΛ : 0 ≤ Λ) :
    let H : Set (X → ℝ) := {g | ∃ w : Hb, ‖w‖ ≤ Λ ∧ g = fun x => (inner (𝕜 := ℝ) w (Φ x) : ℝ)}
    Λ * Real.sqrt ((∑ i, K (S i) (S i)) / 3) / m ≤ EmpiricalRademacherComplexity H S ∧
      EmpiricalRademacherComplexity H S ≤ Λ * Real.sqrt (∑ i, K (S i) (S i)) / m := by
  intro H
  set x : Fin m → Hb := fun i => Φ (S i) with hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- the supremum for a fixed sign vector
  have hsup : ∀ σ : Fin m → Bool,
      sSup ((fun g : X → ℝ =>
        (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) * g (S i)) '' H) =
      Λ / m * ‖vsum x σ‖ := by
    intro σ
    have hval : ∀ w : Hb, (1 / (m : ℝ)) * ∑ i : Fin m, (if σ i then (1 : ℝ) else -1) *
        (inner (𝕜 := ℝ) w (Φ (S i)) : ℝ) = (1 / (m : ℝ)) * inner (𝕜 := ℝ) w (vsum x σ) := by
      intro w
      simp only [vsum, inner_sum, real_inner_smul_right, sg, hx]
    apply IsGreatest.csSup_eq
    constructor
    · by_cases hv : vsum x σ = 0
      · refine ⟨fun x => (inner (𝕜 := ℝ) (0 : Hb) (Φ x) : ℝ), ⟨0, by simpa using hΛ, rfl⟩, ?_⟩
        simp only
        rw [hval]; simp [hv]
      · have hn : 0 < ‖vsum x σ‖ := norm_pos_iff.2 hv
        refine ⟨fun y => (inner (𝕜 := ℝ) ((Λ / ‖vsum x σ‖) • vsum x σ) (Φ y) : ℝ),
          ⟨(Λ / ‖vsum x σ‖) • vsum x σ, ?_, rfl⟩, ?_⟩
        · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hΛ hn.le),
            div_mul_cancel₀ _ hn.ne']
        · simp only
          rw [hval, real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp
    · rintro _ ⟨g, ⟨w, hw, rfl⟩, rfl⟩
      simp only
      rw [hval]
      have := real_inner_le_norm w (vsum x σ)
      have h2 : ‖w‖ * ‖vsum x σ‖ ≤ Λ * ‖vsum x σ‖ :=
        mul_le_mul_of_nonneg_right hw (norm_nonneg _)
      rw [show Λ / m * ‖vsum x σ‖ = (1 / (m : ℝ)) * (Λ * ‖vsum x σ‖) by ring]
      exact mul_le_mul_of_nonneg_left (this.trans h2) (by positivity)
  have hR : EmpiricalRademacherComplexity H S =
      Λ / ((m : ℝ) * 2 ^ m) * ∑ σ : Fin m → Bool, ‖vsum x σ‖ := by
    unfold EmpiricalRademacherComplexity
    simp only [hsup, ← Finset.mul_sum]
    field_simp
  have hT : ∑ i, K (S i) (S i) = ∑ i, ‖x i‖ ^ 2 := by
    simp only [hK, real_inner_self_eq_norm_sq, hx]
  rw [hR, hT]
  set T := ∑ i, ‖x i‖ ^ 2 with hTdef
  set A := ∑ σ : Fin m → Bool, ‖vsum x σ‖ with hA
  have hT0 : 0 ≤ T := by positivity
  have hA0 : 0 ≤ A := by positivity
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hM2 := moment2 x
  have hM4 := moment4 x
  have hcard : (#(univ : Finset (Fin m → Bool)) : ℝ) = 2 ^ m := by
    simp [Fintype.card_bool]
  constructor
  · -- lower bound
    rcases hT0.lt_or_eq with hTp | hTz
    · set t := Real.sqrt (3 * T) with ht
      have htp : 0 < t := Real.sqrt_pos.2 (by linarith)
      have ht2 : t ^ 2 = 3 * T := Real.sq_sqrt (by linarith)
      have hpt : ∀ σ : Fin m → Bool, 3 * t ^ 2 * ‖vsum x σ‖ ^ 2 - (‖vsum x σ‖ ^ 2) ^ 2 ≤
          2 * t ^ 3 * ‖vsum x σ‖ := by
        intro σ
        have ha := norm_nonneg (vsum x σ)
        have : 2 * t ^ 3 * ‖vsum x σ‖ - (3 * t ^ 2 * ‖vsum x σ‖ ^ 2 - (‖vsum x σ‖ ^ 2) ^ 2) =
            ‖vsum x σ‖ * (‖vsum x σ‖ - t) ^ 2 * (‖vsum x σ‖ + 2 * t) := by ring
        have : 0 ≤ ‖vsum x σ‖ * (‖vsum x σ‖ - t) ^ 2 * (‖vsum x σ‖ + 2 * t) := by positivity
        linarith
      have hsum := Finset.sum_le_sum fun σ (_ : σ ∈ (univ : Finset (Fin m → Bool))) => hpt σ
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hM2] at hsum
      -- 2 t^3 A ≥ 3 t^2 2^m T - 3 2^m T^2 = 6 2^m T^2
      have key : (2 : ℝ) ^ m * T ≤ t * A := by
        have h3 : 2 * t ^ 3 * A ≥ 6 * 2 ^ m * T ^ 2 := by
          rw [ht2] at hsum
          nlinarith [hsum, hM4]
        have : t ^ 3 = t * (3 * T) := by rw [← ht2]; ring
        rw [this] at h3
        nlinarith [hTp, htp]
      have hs : t * Real.sqrt (T / 3) = T := by
        rw [ht, ← Real.sqrt_mul (by linarith), show 3 * T * (T / 3) = T ^ 2 by ring,
          Real.sqrt_sq hT0]
      have hfin : (2 : ℝ) ^ m * Real.sqrt (T / 3) ≤ A := by
        have : t * ((2 : ℝ) ^ m * Real.sqrt (T / 3)) ≤ t * A := by
          rw [mul_left_comm, hs]; exact key
        exact le_of_mul_le_mul_left this htp
      rw [div_le_iff₀ hmR]
      calc Λ * Real.sqrt (T / 3) = Λ / 2 ^ m * (2 ^ m * Real.sqrt (T / 3)) := by
            field_simp
        _ ≤ Λ / 2 ^ m * A := mul_le_mul_of_nonneg_left hfin (by positivity)
        _ = Λ / (↑m * 2 ^ m) * A * ↑m := by field_simp
    · rw [← hTz]
      simp only [zero_div, Real.sqrt_zero, mul_zero]
      positivity
  · -- upper bound
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin m → Bool)))
      (f := fun σ => ‖vsum x σ‖)
    rw [hcard, hM2] at hcs
    have hA : A ≤ 2 ^ m * Real.sqrt T := by
      have hsq : A ^ 2 ≤ (2 ^ m * Real.sqrt T) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hT0]; nlinarith [hcs]
      exact (sq_le_sq₀ hA0 (by positivity)).1 hsq
    rw [le_div_iff₀ hmR]
    calc Λ / (↑m * 2 ^ m) * A * ↑m = Λ / 2 ^ m * A := by field_simp
      _ ≤ Λ / 2 ^ m * (2 ^ m * Real.sqrt T) := mul_le_mul_of_nonneg_left hA (by positivity)
      _ = Λ * Real.sqrt T := by field_simp
