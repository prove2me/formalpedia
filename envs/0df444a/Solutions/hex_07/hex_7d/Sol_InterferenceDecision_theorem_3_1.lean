-- Prove2me | solution 1 for InterferenceDecision.theorem_3_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:59:54.092501+00:00
-- url     : https://prove2.me/submissions/c4750fb1-069e-47f6-9a72-6874cca01a32

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain
import Theorems.hex_98.hex_b8.Thm_InterferenceDecision_fmc_lln
import Theorems.hex_2f.hex_13.Thm_InterferenceDecision_fmc_mart_clt
import Theorems.hex_51.hex_ff.Thm_InterferenceDecision_conv_inProb_comp2
import Theorems.hex_80.hex_42.Thm_InterferenceDecision_conv_inLaw_congr
import Theorems.hex_7b.hex_cc.Thm_InterferenceDecision_bd_pasta
import Theorems.hex_58.hex_42.Thm_InterferenceDecision_bd_ctmcStationary_spec

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace LLNp

open InterferenceDecision Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

noncomputable def pw (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (s : Fin n → S) : ℝ :=
  (if h : 0 < n then μ (s ⟨0, h⟩) else 1) *
    ∏ i : Fin n, if h : (i : ℕ) + 1 < n then T (s i) (s ⟨i + 1, h⟩) else 1

lemma cons_mk_succ {n : ℕ} (x : S) (s : Fin n → S) (k : ℕ) (h : k + 1 < n + 1) :
    (Fin.cons x s : Fin (n + 1) → S) ⟨k + 1, h⟩ = s ⟨k, by omega⟩ := by
  have : (⟨k + 1, h⟩ : Fin (n + 1)) = Fin.succ ⟨k, by omega⟩ := rfl
  rw [this, Fin.cons_succ]

lemma pw_cons (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (x : S) (s : Fin n → S) :
    pw T μ (n + 1) (Fin.cons x s) = μ x * pw T (T x) n s := by
  unfold pw
  rw [Fin.prod_univ_succ]
  simp only [Nat.zero_lt_succ, dif_pos]
  have h0 : (Fin.cons x s : Fin (n + 1) → S) ⟨0, Nat.zero_lt_succ n⟩ = x := rfl
  rw [h0]
  have hsucc : ∀ i : Fin n,
      (if h : ((Fin.succ i : Fin (n + 1)) : ℕ) + 1 < n + 1 then
        T ((Fin.cons x s : Fin (n + 1) → S) (Fin.succ i))
          ((Fin.cons x s : Fin (n + 1) → S) ⟨(Fin.succ i : ℕ) + 1, h⟩) else 1) =
      (if h : (i : ℕ) + 1 < n then T (s i) (s ⟨i + 1, h⟩) else 1) := by
    intro i
    by_cases h : (i : ℕ) + 1 < n
    · have h' : ((Fin.succ i : Fin (n + 1)) : ℕ) + 1 < n + 1 := by simp; omega
      rw [dif_pos h', dif_pos h, Fin.cons_succ]
      try congr 1
      try exact cons_mk_succ x s (i + 1) (by simpa using h')
    · have h' : ¬ (((Fin.succ i : Fin (n + 1)) : ℕ) + 1 < n + 1) := by simp; omega
      rw [dif_neg h', dif_neg h]
  simp_rw [hsucc]
  by_cases hn : 0 < n
  · have h1 : ((0 : Fin (n + 1)) : ℕ) + 1 < n + 1 := by simp; omega
    rw [dif_pos h1, dif_pos hn]
    have : (Fin.cons x s : Fin (n + 1) → S) ⟨(0 : Fin (n + 1)) + 1, h1⟩ = s ⟨0, hn⟩ :=
      cons_mk_succ x s 0 h1
    rw [this]
    have h00 : (Fin.cons x s : Fin (n + 1) → S) 0 = x := rfl
    rw [h00]
    try ring
  · have h1 : ¬ (((0 : Fin (n + 1)) : ℕ) + 1 < n + 1) := by simp; omega
    rw [dif_neg h1, dif_neg hn]
    try ring

lemma sum_cons {n : ℕ} (F : (Fin (n + 1) → S) → ℝ) :
    ∑ s, F s = ∑ x, ∑ s' : Fin n → S, F (Fin.cons x s') := by
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  rfl

noncomputable def E (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (F : (Fin n → S) → ℝ) : ℝ :=
  ∑ s, pw T μ n s * F s

lemma E_succ (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (F : (Fin (n + 1) → S) → ℝ) :
    E T μ (n + 1) F = ∑ x, μ x * E T (T x) n (fun s => F (Fin.cons x s)) := by
  unfold E
  rw [sum_cons]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [pw_cons]; ring

lemma E_zero (T : Matrix S S ℝ) (μ : S → ℝ) (F : (Fin 0 → S) → ℝ) :
    E T μ 0 F = F Fin.elim0 := by
  unfold E pw
  rw [Fintype.sum_unique]
  simp only [lt_irrefl, dif_neg, not_false_eq_true, Finset.univ_eq_empty, Finset.prod_empty,
    mul_one, one_mul]
  exact congrArg F (Subsingleton.elim _ _)

lemma E_one (T : Matrix S S ℝ) (hT : IsStochastic T) (n : ℕ) (μ : S → ℝ) (hμ : ∑ x, μ x = 1) :
    E T μ n (fun _ => 1) = 1 := by
  induction n generalizing μ with
  | zero => rw [E_zero]
  | succ n ih =>
    rw [E_succ]
    have h1 : ∀ x, E T (T x) n (fun _ => 1) = 1 := fun x => ih (T x) (hT.2 x)
    simp only [h1, mul_one, hμ]

lemma pw_nonneg (T : Matrix S S ℝ) (hT : IsStochastic T) (n : ℕ) (μ : S → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (s : Fin n → S) : 0 ≤ pw T μ n s := by
  unfold pw
  apply mul_nonneg
  · split_ifs
    · exact hμ _
    · exact zero_le_one
  · apply Finset.prod_nonneg
    intro i _
    split_ifs
    · exact hT.1 _ _
    · exact zero_le_one

lemma E_add (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (F G : (Fin n → S) → ℝ) :
    E T μ n (fun s => F s + G s) = E T μ n F + E T μ n G := by
  unfold E; rw [← Finset.sum_add_distrib]; congr 1; funext s; ring

lemma E_smul (T : Matrix S S ℝ) (μ : S → ℝ) (n : ℕ) (c : ℝ) (F : (Fin n → S) → ℝ) :
    E T μ n (fun s => c * F s) = c * E T μ n F := by
  unfold E; rw [Finset.mul_sum]; congr 1; funext s; ring

lemma E_const (T : Matrix S S ℝ) (hT : IsStochastic T) (μ : S → ℝ) (hμ : ∑ x, μ x = 1) (n : ℕ)
    (c : ℝ) : E T μ n (fun _ => c) = c := by
  have := E_smul T μ n c (fun _ => 1)
  rw [E_one T hT n μ hμ] at this
  simpa using this

lemma step_bounds (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ)
    (hD : ∀ s, δ ≤ T s s₀) (h : S → ℝ) (L U : ℝ) (hL : ∀ b, L ≤ h b) (hU : ∀ b, h b ≤ U) (a : S) :
    δ * h s₀ + (1 - δ) * L ≤ (T *ᵥ h) a ∧ (T *ᵥ h) a ≤ δ * h s₀ + (1 - δ) * U := by

  set r : S → ℝ := fun b => T a b - if b = s₀ then δ else 0 with hr
  have hr0 : ∀ b, 0 ≤ r b := by
    intro b; simp only [hr]
    split_ifs with hb
    · subst hb; linarith [hD a]
    · simp [hT.1 a b]
  have hrs : ∑ b, r b = 1 - δ := by
    simp only [hr, Finset.sum_sub_distrib, hT.2 a, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hmv : (T *ᵥ h) a = δ * h s₀ + ∑ b, r b * h b := by
    simp only [Matrix.mulVec, dotProduct, hr, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hmv]
  constructor
  · have : ∑ b, r b * L ≤ ∑ b, r b * h b :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hL b) (hr0 b))
    rw [← Finset.sum_mul, hrs] at this
    linarith
  · have : ∑ b, r b * h b ≤ ∑ b, r b * U :=
      Finset.sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (hU b) (hr0 b))
    rw [← Finset.sum_mul, hrs] at this
    linarith

lemma iter_bounds (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hD : ∀ s, δ ≤ T s s₀) (g : S → ℝ) (L U : ℝ) (hL : ∀ b, L ≤ g b) (hU : ∀ b, g b ≤ U) (k : ℕ) :
    ∃ L' U', U' - L' ≤ (1 - δ) ^ k * (U - L) ∧ ∀ b, L' ≤ ((T ^ k) *ᵥ g) b ∧ ((T ^ k) *ᵥ g) b ≤ U' := by
  induction k with
  | zero => exact ⟨L, U, by simp, fun b => by simp [hL b, hU b]⟩
  | succ k ih =>
    obtain ⟨L', U', hLU, hb⟩ := ih
    refine ⟨δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * L', δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * U', ?_, ?_⟩
    · have h1 : 0 ≤ 1 - δ := by linarith
      calc δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * U' - (δ * ((T ^ k) *ᵥ g) s₀ + (1 - δ) * L')
          = (1 - δ) * (U' - L') := by ring
        _ ≤ (1 - δ) * ((1 - δ) ^ k * (U - L)) := mul_le_mul_of_nonneg_left hLU h1
        _ = (1 - δ) ^ (k + 1) * (U - L) := by ring
    · intro b
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact step_bounds T hT s₀ δ hD _ L' U' (fun c => (hb c).1) (fun c => (hb c).2) b

lemma stat_mulVec (T : Matrix S S ℝ) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (h : S → ℝ) :
    ∑ x, φ x * (T *ᵥ h) x = ∑ x, φ x * h x := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [← hφ.2.2 y, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

lemma stat_pow (T : Matrix S S ℝ) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (h : S → ℝ) (k : ℕ) :
    ∑ x, φ x * ((T ^ k) *ᵥ h) x = ∑ x, φ x * h x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, stat_mulVec T φ hφ, ih]

lemma decay (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ)
    (hg : ∑ x, φ x * g x = 0) (B : ℝ) (hB : ∀ b, |g b| ≤ B) (k : ℕ) (a : S) :
    |((T ^ k) *ᵥ g) a| ≤ (1 - δ) ^ k * (2 * B) := by
  obtain ⟨L', U', hLU, hb⟩ := iter_bounds T hT s₀ δ hδ1 hD g (-B) B
    (fun b => by linarith [neg_abs_le (g b), hB b]) (fun b => (le_abs_self _).trans (hB b)) k
  have hsum := stat_pow T φ hφ g k
  rw [hg] at hsum
  have hL0 : L' ≤ 0 := by
    have : ∑ x, φ x * L' ≤ ∑ x, φ x * ((T ^ k) *ᵥ g) x :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x).1 (hφ.1 x))
    rw [← Finset.sum_mul, hφ.2.1, hsum] at this; linarith
  have hU0 : 0 ≤ U' := by
    have : ∑ x, φ x * ((T ^ k) *ᵥ g) x ≤ ∑ x, φ x * U' :=
      Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (hb x).2 (hφ.1 x))
    rw [← Finset.sum_mul, hφ.2.1, hsum] at this; linarith
  have : U' - L' ≤ (1 - δ) ^ k * (2 * B) := by
    have := hLU; ring_nf at this ⊢; linarith
  rw [abs_le]
  constructor <;> linarith [(hb a).1, (hb a).2]

noncomputable def Ssum (g : S → ℝ) (n : ℕ) (s : Fin n → S) : ℝ := ∑ i, g (s i)

lemma Ssum_cons (g : S → ℝ) (n : ℕ) (x : S) (s : Fin n → S) :
    Ssum g (n + 1) (Fin.cons x s) = g x + Ssum g n s := by
  unfold Ssum; rw [Fin.sum_univ_succ]; simp

noncomputable def hsum (T : Matrix S S ℝ) (g : S → ℝ) (n : ℕ) : S → ℝ :=
  ∑ k ∈ Finset.range n, (T ^ k) *ᵥ g

lemma hsum_succ (T : Matrix S S ℝ) (g : S → ℝ) (n : ℕ) :
    hsum T g (n + 1) = g + T *ᵥ hsum T g n := by
  unfold hsum
  rw [Finset.sum_range_succ', Matrix.mulVec_sum]
  simp only [pow_zero, Matrix.one_mulVec, pow_succ', ← Matrix.mulVec_mulVec]
  abel

lemma E_Ssum (T : Matrix S S ℝ) (hT : IsStochastic T) (g : S → ℝ) (n : ℕ) (μ : S → ℝ) :
    E T μ n (Ssum g n) = ∑ x, μ x * hsum T g n x := by
  induction n generalizing μ with
  | zero => rw [E_zero]; simp [Ssum, hsum]
  | succ n ih =>
    rw [E_succ]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    simp_rw [Ssum_cons]
    rw [E_add, E_const T hT (T x) (hT.2 x), ih, hsum_succ]
    simp [Matrix.mulVec, dotProduct]

lemma hsum_bound (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ)
    (hg : ∑ x, φ x * g x = 0) (B : ℝ) (hB : ∀ b, |g b| ≤ B) (n : ℕ) (a : S) :
    |hsum T g n a| ≤ 2 * B / δ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s₀)
  unfold hsum
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ k ∈ Finset.range n, |((T ^ k) *ᵥ g) a| ≤ ∑ k ∈ Finset.range n, (1 - δ) ^ k * (2 * B) :=
        Finset.sum_le_sum (fun k _ => decay T hT s₀ δ hδ1 hD φ hφ g hg B hB k a)
    _ = (∑ k ∈ Finset.range n, (1 - δ) ^ k) * (2 * B) := by rw [Finset.sum_mul]
    _ ≤ (1 / δ) * (2 * B) := by
        gcongr
        have h1 : 0 ≤ 1 - δ := by linarith
        have h2 : 1 - δ < 1 := by linarith
        have := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h1 h2
        simp only [Finset.range_eq_Ico]
        refine this.trans (le_of_eq ?_)
        rw [pow_zero, sub_sub_cancel]
    _ = 2 * B / δ := by ring

lemma second_moment (T : Matrix S S ℝ) (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ)
    (hg : ∑ x, φ x * g x = 0) (B : ℝ) (hB : ∀ b, |g b| ≤ B) (n : ℕ) (μ : S → ℝ)
    (hμ : IsProbVec μ) :
    E T μ n (fun s => Ssum g n s ^ 2) ≤ n * (B ^ 2 + 2 * B * (2 * B / δ)) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB s₀)
  induction n generalizing μ with
  | zero => rw [E_zero]; simp [Ssum]
  | succ n ih =>
    rw [E_succ]
    have hrow : ∀ x, IsProbVec (T x) := fun x => ⟨fun y => hT.1 x y, hT.2 x⟩
    have key : ∀ x, E T (T x) n (fun s => Ssum g (n + 1) (Fin.cons x s) ^ 2) ≤
        (n + 1) * (B ^ 2 + 2 * B * (2 * B / δ)) := by
      intro x
      have e : (fun s => Ssum g (n + 1) (Fin.cons x s) ^ 2) =
          fun s => (g x ^ 2 + (2 * g x) * Ssum g n s) + Ssum g n s ^ 2 := by
        funext s; rw [Ssum_cons]; ring
      rw [e, E_add, E_add, E_const T hT (T x) (hT.2 x), E_smul, E_Ssum T hT]
      have h1 : g x ^ 2 ≤ B ^ 2 := by
        have := hB x; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
      have h2 : |∑ y, T x y * hsum T g n y| ≤ 2 * B / δ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y, |T x y * hsum T g n y| ≤ ∑ y, T x y * (2 * B / δ) := by
              refine Finset.sum_le_sum (fun y _ => ?_)
              rw [abs_mul, abs_of_nonneg (hT.1 x y)]
              exact mul_le_mul_of_nonneg_left
                (hsum_bound T hT s₀ δ hδ hδ1 hD φ hφ g hg B hB n y) (hT.1 x y)
          _ = 2 * B / δ := by rw [← Finset.sum_mul, hT.2 x, one_mul]
      have h3 : 2 * g x * ∑ y, T x y * hsum T g n y ≤ 2 * B * (2 * B / δ) := by
        have := abs_mul (2 * g x) (∑ y, T x y * hsum T g n y)
        have h4 : |2 * g x| ≤ 2 * B := by rw [abs_mul]; norm_num; exact hB x
        calc 2 * g x * ∑ y, T x y * hsum T g n y ≤ |2 * g x * ∑ y, T x y * hsum T g n y| :=
              le_abs_self _
          _ = |2 * g x| * |∑ y, T x y * hsum T g n y| := abs_mul _ _
          _ ≤ (2 * B) * (2 * B / δ) := mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
      have h5 := ih (T x) (hrow x)
      push_cast
      nlinarith
    calc ∑ x, μ x * E T (T x) n (fun s => Ssum g (n + 1) (Fin.cons x s) ^ 2)
        ≤ ∑ x, μ x * ((n + 1) * (B ^ 2 + 2 * B * (2 * B / δ))) :=
          Finset.sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (key x) (hμ.1 x))
      _ = ((n + 1 : ℕ) : ℝ) * (B ^ 2 + 2 * B * (2 * B / δ)) := by
          rw [← Finset.sum_mul, hμ.2]; push_cast; ring

end LLNp

namespace P32p
open InterferenceDecision

section generic
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma probOf_false {X : Type*} [Fintype X] (w : X → ℝ) : probOf w (fun _ => False) = 0 := by
  classical
  simp [probOf]

lemma convInProb_const (w : ∀ N, Ω N → ℝ) (d : ℕ → ℝ) (c : ℝ) (hd : Tendsto d atTop (𝓝 c)) :
    ConvInProb w (fun N _ => d N) c := by
  intro ε hε
  have : ∀ᶠ N in atTop, |d N - c| < ε := by
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.1 hd) ε hε
    exact eventually_atTop.2 ⟨N0, fun N hN => by simpa [Real.dist_eq] using hN0 N hN⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with N hN
  have : (fun _ : Ω N => ε < |d N - c|) = fun _ => False := by
    funext _; simp only [eq_iff_iff, iff_false, not_lt]; exact hN.le
  rw [this, probOf_false]

lemma cp2 (w : ∀ N, Ω N → ℝ) (hw0 : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c d : ℝ)
    (F : ℝ → ℝ → ℝ) (hF : ContinuousAt (Function.uncurry F) (c, d))
    (hf : ConvInProb w f c) (hg : ConvInProb w g d) (e : ℝ) (he : F c d = e) :
    ConvInProb w (fun N ω => F (f N ω) (g N ω)) e := by
  subst he; exact conv_inProb_comp2 w hw0 f g c d F hF hf hg

lemma convInProb_ev (w : ∀ N, Ω N → ℝ) (f g : ∀ N, Ω N → ℝ) (c : ℝ) (hf : ConvInProb w f c)
    (h : ∀ᶠ N in atTop, ∀ ω, f N ω = g N ω) : ConvInProb w g c := by
  intro ε hε
  refine (hf ε hε).congr' ?_
  filter_upwards [h] with N hN
  simp only [hN]

lemma convInProb_transport {Ω' : ℕ → Type*} [∀ N, Fintype (Ω' N)] (e : ∀ N, Ω N ≃ Ω' N)
    (w : ∀ N, Ω' N → ℝ) (f : ∀ N, Ω' N → ℝ) (c : ℝ)
    (h : ConvInProb (fun N s => w N (e N s)) (fun N s => f N (e N s)) c) : ConvInProb w f c := by
  classical
  intro ε hε
  refine (h ε hε).congr' (Eventually.of_forall fun N => ?_)
  unfold probOf
  exact Equiv.sum_comp (e N) (fun ω => if ε < |f N ω - c| then w N ω else 0)

end generic

variable {K : ℕ}

def extv (v : Fin (K + 1) → ℝ) (j : ℕ) : ℝ := if h : j < K + 1 then v ⟨j, h⟩ else 0

@[simp] lemma extv_coe (v : Fin (K + 1) → ℝ) (m : Fin (K + 1)) : extv v m = v m := by
  simp [extv, m.isLt]

noncomputable def Mn (lam : ℝ) (t : ℕ → ℝ) (m k : ℕ) : ℝ :=
  if k ≤ m then (∏ κ ∈ Ioc k m, t κ / (lam + t κ)) * (lam / (lam + t k)) else 0

lemma interKernel_eq (P : Platform K) (m k : Fin (K + 1)) :
    P.interKernel m k = Mn P.lam (extv P.tau) m k := by
  unfold Platform.interKernel Mn
  have hle : (k ≤ m) ↔ ((k : ℕ) ≤ m) := Fin.le_iff_val_le_val
  by_cases h : k ≤ m
  · rw [if_pos h, if_pos (hle.1 h), extv_coe]
    congr 1
    refine Finset.prod_bij (fun κ _ => (κ : ℕ)) ?_ ?_ ?_ ?_
    · intro κ hκ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
      simp only [Finset.mem_Ioc]
      exact ⟨hκ.1, hκ.2⟩
    · intro a _ b _ hab; exact Fin.ext hab
    · intro b hb
      simp only [Finset.mem_Ioc] at hb
      refine ⟨⟨b, by omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.lt_def.2 hb.1, Fin.le_iff_val_le_val.2 hb.2⟩
    · intro κ _; simp
  · rw [if_neg h, if_neg (fun h' => h (hle.2 h'))]

section nat
variable (lam : ℝ) (t : ℕ → ℝ)

lemma Mn_gt {m k : ℕ} (h : m < k) : Mn lam t m k = 0 := by
  simp [Mn]; omega

lemma Mn_self (m : ℕ) : Mn lam t m m = lam / (lam + t m) := by
  simp [Mn]

lemma Mn_succ {m k : ℕ} (h : k ≤ m) :
    Mn lam t (m + 1) k = t (m + 1) / (lam + t (m + 1)) * Mn lam t m k := by
  simp only [Mn, if_pos h, if_pos (Nat.le_succ_of_le h), Finset.prod_Ioc_succ_top h]
  ring

lemma Mn_nonneg (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (m k : ℕ) : 0 ≤ Mn lam t m k := by
  unfold Mn
  split_ifs
  · apply mul_nonneg
    · apply Finset.prod_nonneg; intro κ _
      exact div_nonneg (ht κ) (by linarith [ht κ])
    · exact div_nonneg hl.le (by linarith [ht k])
  · rfl

lemma Mn_rowsum (hl : 0 < lam) (ht : ∀ j, 0 ≤ t j) (ht0 : t 0 = 0) (m : ℕ) :
    ∑ k ∈ range (m + 1), Mn lam t m k = 1 := by
  induction m with
  | zero => simp [Mn, ht0, hl.ne']
  | succ m ih =>
    rw [Finset.sum_range_succ, Mn_self]
    rw [Finset.sum_congr rfl (fun k hk => Mn_succ lam t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))),
      ← Finset.mul_sum, ih]
    have : lam + t (m + 1) ≠ 0 := by linarith [ht (m + 1)]
    field_simp
    ring

end nat

section plat
variable (P : Platform K) (hP : P.Valid)
include hP

lemma tau_nonneg (k : Fin (K + 1)) : 0 ≤ P.tau k := by
  by_cases h : k = 0
  · rw [h, hP.2.2.2.2.1]
  · exact (hP.2.2.2.2.2.1 k h).le

lemma extv_tau_nonneg (j : ℕ) : 0 ≤ extv P.tau j := by
  unfold extv; split_ifs
  · exact tau_nonneg P hP _
  · rfl

lemma interKernel_nonneg (m k : Fin (K + 1)) : 0 ≤ P.interKernel m k := by
  rw [interKernel_eq]; exact Mn_nonneg _ _ hP.2.1 (extv_tau_nonneg P hP) _ _

lemma interKernel_rowsum (m : Fin (K + 1)) : ∑ k, P.interKernel m k = 1 := by
  simp_rw [interKernel_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => Mn P.lam (extv P.tau) m k) (K + 1)]
  have hm : (m : ℕ) + 1 ≤ K + 1 := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hm]
  rw [Mn_rowsum _ _ hP.2.1 (extv_tau_nonneg P hP) (by simp [extv, hP.2.2.2.2.1]) m]
  rw [Finset.sum_eq_zero (fun k hk => Mn_gt _ _ (by simp at hk; omega)), add_zero]

lemma interKernel_zero_pos (m : Fin (K + 1)) : 0 < P.interKernel m 0 := by
  unfold Platform.interKernel
  rw [if_pos (Fin.zero_le m)]
  apply mul_pos
  · apply Finset.prod_pos; intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ
    have := hP.2.2.2.2.2.1 κ (ne_of_gt hκ.1)
    exact div_pos this (by linarith [hP.2.1])
  · rw [hP.2.2.2.2.1, add_zero]; exact div_pos hP.2.1 hP.2.1

lemma p_nonneg (z : Bool) (k : Fin (K + 1)) : 0 ≤ P.p z k := by
  have hb : BookingAssumption (P.p z) := by
    cases z
    · exact hP.2.2.1
    · exact hP.2.2.2.1
  rw [← hb.2.1]; exact hb.1.antitone (Fin.le_last k)

lemma p_le_one (z : Bool) (k : Fin (K + 1)) : P.p z k ≤ 1 := by
  cases z
  · exact hP.2.2.1.2.2 k
  · exact hP.2.2.2.1.2.2 k

lemma p_pos (z : Bool) (k : Fin (K + 1)) (hk : (k : ℕ) < K) : 0 < P.p z k := by
  have hb : BookingAssumption (P.p z) := by
    cases z
    · exact hP.2.2.1
    · exact hP.2.2.2.1
  rw [← hb.2.1]; exact hb.1 (Fin.lt_iff_val_lt_val.2 (by simpa using hk))

lemma p_last (z : Bool) : P.p z (Fin.last K) = 0 := by
  cases z
  · exact hP.2.2.1.2.1
  · exact hP.2.2.2.1.2.1

end plat

lemma bernPmf_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (b : Bool) : 0 ≤ bernPmf r b := by
  cases b <;> simp [bernPmf] <;> linarith

lemma bernPmf_sum (r : ℝ) : ∑ b, bernPmf r b = 1 := by simp [bernPmf]

lemma book_conv (ν q f : Fin (K + 1) → ℝ) (hqK : q (Fin.last K) = 0) :
    ∑ x, ∑ y : Bool, ν x * bernPmf (q x) y * f (Platform.postState x y) =
      ∑ m, Platform.bookStep ν q m * f m := by
  have hL : ∀ x, ∑ y : Bool, ν x * bernPmf (q x) y * f (Platform.postState x y) =
      ν x * (1 - q x) * f x + ν x * q x * f (Platform.postState x true) := by
    intro x; simp [bernPmf, Platform.postState]; ring
  have hR : ∀ m, Platform.bookStep ν q m * f m =
      ν m * (1 - q m) * f m + (if m = 0 then 0 else ν (m - 1) * q (m - 1) * f m) := by
    intro m; unfold Platform.bookStep
    by_cases h : m = 0
    · subst h; simp
    · simp only [if_neg h]; ring
  simp_rw [hL, hR, Finset.sum_add_distrib]
  congr 1
  conv_lhs => rw [Fin.sum_univ_castSucc]
  conv_rhs => rw [Fin.sum_univ_succ]
  rw [if_pos rfl]
  simp only [hqK, mul_zero, zero_mul, add_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [if_neg (Fin.succ_ne_zero j)]
  have h1 : (j.succ - 1 : Fin (K + 1)) = j.castSucc := by
    ext; rw [Fin.coe_sub_one, if_neg (Fin.succ_ne_zero j)]; simp
  have h2 : Platform.postState j.castSucc true = j.succ := by
    ext; simp [Platform.postState]
  rw [h1, h2]

end P32p

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace P31p
open InterferenceDecision Matrix

variable {K : ℕ}

abbrev St (K : ℕ) := Fin (K + 1) × Bool × Bool

noncomputable def jT (P : Platform K) (a : ℝ) : Matrix (St K) (St K) ℝ :=
  fun s s' => P.interKernel (Platform.postState s.1 s.2.2) s'.1 * bernPmf a s'.2.1 *
    bernPmf (P.p s'.2.1 s'.1) s'.2.2

noncomputable def jμ (P : Platform K) (a : ℝ) (ν : Fin (K + 1) → ℝ) : St K → ℝ :=
  fun s => ν s.1 * bernPmf a s.2.1 * bernPmf (P.p s.2.1 s.1) s.2.2

noncomputable def jφ (P : Platform K) (a : ℝ) : St K → ℝ :=
  fun s => P.piA a s.1 * bernPmf a s.2.1 * bernPmf (P.p s.2.1 s.1) s.2.2

def toOut (N : ℕ) : (Fin N → St K) ≃ Platform.ExpOutcome K N where
  toFun s := (fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2)
  invFun ω := fun i => (ω.1 i, ω.2.1 i, ω.2.2 i)
  left_inv s := by funext i; rfl
  right_inv ω := rfl

lemma shift_prod {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    f ⟨0, hN⟩ * ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then f ⟨i + 1, h⟩ else 1) = ∏ i, f i := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
  have h1 : ∀ i : Fin n, (if h : ((Fin.castSucc i : Fin (n + 1)) : ℕ) + 1 < n + 1
      then f ⟨(Fin.castSucc i : ℕ) + 1, h⟩ else 1) = f i.succ := by
    intro i
    rw [dif_pos (by simp)]
    congr 1
  simp_rw [h1]
  rw [dif_neg (by simp)]
  simp

lemma ite_mul_one (p : Prop) [Decidable p] (A B : p → ℝ) :
    (if h : p then A h * B h else 1) = (if h : p then A h else 1) * (if h : p then B h else 1) := by
  split_ifs <;> simp

lemma weight_eq (P : Platform K) (a : ℝ) (ν : Fin (K + 1) → ℝ) (N : ℕ) (s : Fin N → St K) :
    P.expWeight a ν N (toOut N s) = LLNp.pw (jT P a) (jμ P a ν) N s := by
  unfold Platform.expWeight Platform.pathWeight LLNp.pw bernWeight
  simp only [toOut, Equiv.coe_fn_mk]
  by_cases hN : 0 < N
  · rw [dif_pos hN, dif_pos hN]
    set c : Fin N → ℝ := fun j => bernPmf a (s j).2.1 * bernPmf (P.p (s j).2.1 (s j).1) (s j).2.2
      with hc
    have hT : ∀ i : Fin N, (if h : (i : ℕ) + 1 < N then jT P a (s i) (s ⟨i + 1, h⟩) else 1) =
        (if h : (i : ℕ) + 1 < N then
          P.interKernel (Platform.postState (s i).1 (s i).2.2) (s ⟨i + 1, h⟩).1 else 1) *
        (if h : (i : ℕ) + 1 < N then c ⟨i + 1, h⟩ else 1) := by
      intro i
      unfold jT
      rw [← ite_mul_one]
      split_ifs
      · simp only [hc]; ring
      · rfl
    simp_rw [hT]
    rw [Finset.prod_mul_distrib]
    have hs := shift_prod hN c
    have hc' : ∏ i, c i = (∏ i, bernPmf a (s i).2.1) * ∏ i, bernPmf (P.p (s i).2.1 (s i).1) (s i).2.2 := by
      simp only [hc]; rw [Finset.prod_mul_distrib]
    unfold jμ
    calc (∏ i, bernPmf a (s i).2.1) * (ν (s ⟨0, hN⟩).1 * (∏ i, bernPmf (P.p (s i).2.1 (s i).1) (s i).2.2) *
          ∏ i : Fin N, if h : (i : ℕ) + 1 < N then
            P.interKernel (Platform.postState (s i).1 (s i).2.2) (s ⟨i + 1, h⟩).1 else 1)
        = ν (s ⟨0, hN⟩).1 * (c ⟨0, hN⟩ * ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then c ⟨i + 1, h⟩ else 1)) *
          ∏ i : Fin N, (if h : (i : ℕ) + 1 < N then
            P.interKernel (Platform.postState (s i).1 (s i).2.2) (s ⟨i + 1, h⟩).1 else 1) := by
          rw [hs, hc']; ring
      _ = _ := by simp only [hc]; ring
  · have : N = 0 := by omega
    subst this
    simp

section plat
variable (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
include hP

lemma piA_spec (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (∀ k, 0 < P.piA a k) ∧ ∑ k, P.piA a k = 1 := by
  have h := bd_ctmcStationary_spec (fun k => P.lam * P.qa a k) P.tau
    (fun k hk => by
      unfold Platform.qa
      have h0 := P32p.p_pos P hP false k hk
      have h1 := P32p.p_pos P hP true k hk
      simp only [Platform.p] at h0 h1
      simp at h0 h1
      have : 0 < (1 - a) * P.p0 k + a * P.p1 k := by
        rcases eq_or_lt_of_le ha0 with h | h
        · subst h; simp; exact h0
        · nlinarith
      exact mul_pos hP.2.1 this)
    (fun k hk => hP.2.2.2.2.2.1 k hk)
  exact ⟨h.1, h.2.1⟩

lemma qa_last : P.qa a (Fin.last K) = 0 := by
  unfold Platform.qa
  have h0 := P32p.p_last P hP false
  have h1 := P32p.p_last P hP true
  simp only [Platform.p] at h0 h1; simp at h0 h1
  rw [h0, h1]; ring

omit hP in
lemma bern_mix (k : Fin (K + 1)) (y : Bool) :
    ∑ z : Bool, bernPmf a z * bernPmf (P.p z k) y = bernPmf (P.qa a k) y := by
  cases y <;> simp [bernPmf, Platform.qa, Platform.p] <;> ring

lemma bern_p_nonneg (z : Bool) (k : Fin (K + 1)) (y : Bool) : 0 ≤ bernPmf (P.p z k) y :=
  P32p.bernPmf_nonneg _ (P32p.p_nonneg P hP z k) (P32p.p_le_one P hP z k) y

omit hP in
lemma bern_a_nonneg (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : Bool) : 0 ≤ bernPmf a z :=
  P32p.bernPmf_nonneg a ha0 ha1 z

lemma jT_stoch (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : IsStochastic (jT P a) := by
  refine ⟨fun s s' => ?_, fun s => ?_⟩
  · unfold jT
    exact mul_nonneg (mul_nonneg (P32p.interKernel_nonneg P hP _ _) (bern_a_nonneg a ha0 ha1 _))
      (bern_p_nonneg P hP _ _ _)
  · unfold jT
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    have : ∀ x : Fin (K + 1), ∑ z : Bool, bernPmf a z * ∑ y : Bool, bernPmf (P.p z x) y = 1 := by
      intro x; simp only [Fintype.sum_bool, bernPmf, if_true, Bool.false_eq_true, if_false]; ring
    simp_rw [this, mul_one]
    exact P32p.interKernel_rowsum P hP _

lemma jμ_prob (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ν : Fin (K + 1) → ℝ) (hν : IsProbVec ν) :
    IsProbVec (jμ P a ν) := by
  refine ⟨fun s => ?_, ?_⟩
  · unfold jμ
    exact mul_nonneg (mul_nonneg (hν.1 _) (bern_a_nonneg a ha0 ha1 _)) (bern_p_nonneg P hP _ _ _)
  · unfold jμ
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    have : ∀ x : Fin (K + 1), ∑ z : Bool, bernPmf a z * ∑ y : Bool, bernPmf (P.p z x) y = 1 := by
      intro x; simp only [Fintype.sum_bool, bernPmf, if_true, Bool.false_eq_true, if_false]; ring
    simp_rw [this, mul_one]
    exact hν.2

lemma jφ_stat (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : IsStationaryDist (jT P a) (jφ P a) := by
  obtain ⟨hpos, hsum⟩ := piA_spec P hP a ha0 ha1
  refine ⟨fun s => ?_, ?_, fun s' => ?_⟩
  · unfold jφ
    exact mul_nonneg (mul_nonneg (hpos _).le (bern_a_nonneg a ha0 ha1 _)) (bern_p_nonneg P hP _ _ _)
  · unfold jφ
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum]
    have : ∀ x : Fin (K + 1), ∑ z : Bool, bernPmf a z * ∑ y : Bool, bernPmf (P.p z x) y = 1 := by
      intro x; simp only [Fintype.sum_bool, bernPmf, if_true, Bool.false_eq_true, if_false]; ring
    simp_rw [this, mul_one]
    exact hsum
  ·
    have hq : ∀ k : Fin (K + 1), (k : ℕ) < K → 0 < P.qa a k := by
      intro k hk
      have h0 := P32p.p_pos P hP false k hk
      have h1 := P32p.p_pos P hP true k hk
      simp only [Platform.p] at h0 h1; simp at h0 h1
      unfold Platform.qa
      rcases eq_or_lt_of_le ha0 with h | h
      · subst h; simp; exact h0
      · nlinarith
    have hpasta := bd_pasta P hP (P.qa a) hq (qa_last P hP a) s'.1
    have hbook := P32p.book_conv (P.piA a) (P.qa a) (fun m => P.interKernel m s'.1) (qa_last P hP a)
    unfold jφ jT
    have e : ∀ s : St K, P.piA a s.1 * bernPmf a s.2.1 * bernPmf (P.p s.2.1 s.1) s.2.2 *
        (P.interKernel (Platform.postState s.1 s.2.2) s'.1 * bernPmf a s'.2.1 *
          bernPmf (P.p s'.2.1 s'.1) s'.2.2) =
        (bernPmf a s'.2.1 * bernPmf (P.p s'.2.1 s'.1) s'.2.2) *
          (P.piA a s.1 * (bernPmf a s.2.1 * bernPmf (P.p s.2.1 s.1) s.2.2) *
            P.interKernel (Platform.postState s.1 s.2.2) s'.1) := by intro s; ring
    simp_rw [e]
    rw [← Finset.mul_sum, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    have e2 : ∀ x : Fin (K + 1), ∑ z : Bool, ∑ y : Bool,
        P.piA a x * (bernPmf a z * bernPmf (P.p z x) y) * P.interKernel (Platform.postState x y) s'.1 =
        ∑ y : Bool, P.piA a x * bernPmf (P.qa a x) y * P.interKernel (Platform.postState x y) s'.1 := by
      intro x
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← bern_mix P a x y, Finset.mul_sum, Finset.sum_mul]
    simp_rw [e2]
    rw [hbook, show (∑ m, Platform.bookStep (P.piA a) (P.qa a) m * P.interKernel m s'.1) = P.piA a s'.1 from hpasta]
    ring

lemma doeblin (ha0 : 0 < a) :
    ∃ δ > 0, ∀ s : St K, δ ≤ jT P a s (0, true, true) := by
  have hne : (Finset.univ : Finset (Fin (K + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨m0, -, hm0⟩ := Finset.exists_mem_eq_inf' hne (fun m => P.interKernel m 0)
  have hp1 : 0 < P.p true 0 := P32p.p_pos P hP true 0 (by simp; exact hP.1)
  refine ⟨P.interKernel m0 0 * a * P.p true 0, ?_, fun s => ?_⟩
  · exact mul_pos (mul_pos (P32p.interKernel_zero_pos P hP m0) ha0) hp1
  · unfold jT
    have : P.interKernel m0 0 ≤ P.interKernel (Platform.postState s.1 s.2.2) 0 := by
      rw [← hm0]; exact Finset.inf'_le _ (Finset.mem_univ _)
    simp only [bernPmf, if_true]
    have hp : 0 ≤ a * P.p true 0 := by positivity
    nlinarith

end plat

end P31p

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace P31p
open InterferenceDecision Matrix

section gen
variable {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ)

lemma delta_le_one (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hD : ∀ s, δ ≤ T s s₀) : δ ≤ 1 := by
  refine (hD s₀).trans ?_
  have := Finset.single_le_sum (f := fun x => T s₀ x) (fun x _ => hT.1 s₀ x) (Finset.mem_univ s₀)
  rw [hT.2] at this; exact this

lemma gbound (g : S → ℝ) (b : S) : |g b| ≤ ∑ x, |g x| :=
  Finset.single_le_sum (f := fun x => |g x|) (fun x _ => abs_nonneg _) (mem_univ b)

lemma summ_pow (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ : 0 < δ) (hD : ∀ s, δ ≤ T s s₀)
    (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ) (hg : ∑ x, φ x * g x = 0) (s : S) :
    Summable (fun n => ((T ^ n) *ᵥ g) s) := by
  have h1 := delta_le_one T hT s₀ δ hD
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (r := 1 - δ) (by linarith) (by linarith)).mul_right (2 * ∑ x, |g x|))
    (fun n => ?_)
  rw [Real.norm_eq_abs]
  exact LLNp.decay T hT s₀ δ h1 hD φ hφ g hg _ (gbound g) n s

noncomputable def hPo (g : S → ℝ) : S → ℝ := fun s => ∑' n, ((T ^ n) *ᵥ g) s

lemma pow_succ_apply (g : S → ℝ) (n : ℕ) (s : S) :
    ((T ^ (n + 1)) *ᵥ g) s = ∑ x, T s x * ((T ^ n) *ᵥ g) x := by
  rw [pow_succ', ← mulVec_mulVec]; rfl

section hyp
variable (hT : IsStochastic T) (s₀ : S) (δ : ℝ) (hδ : 0 < δ) (hD : ∀ s, δ ≤ T s s₀)
    (φ : S → ℝ) (hφ : IsStationaryDist T φ) (g : S → ℝ) (hg : ∑ x, φ x * g x = 0)
include hT hδ hD hφ hg

lemma mulVec_hPo (s : S) : ∑ x, T s x * hPo T g x = ∑' n, ((T ^ (n + 1)) *ᵥ g) s := by
  simp_rw [pow_succ_apply T g _ s]
  rw [Summable.tsum_finsetSum (fun x _ => (summ_pow T hT s₀ δ hδ hD φ hφ g hg x).mul_left (T s x))]
  refine sum_congr rfl fun x _ => ?_
  rw [tsum_mul_left]; rfl

lemma poisson (s : S) : hPo T g s = g s + ∑ x, T s x * hPo T g x := by
  rw [mulVec_hPo T hT s₀ δ hδ hD φ hφ g hg s]
  show ∑' n, ((T ^ n) *ᵥ g) s = _
  rw [(summ_pow T hT s₀ δ hδ hD φ hφ g hg s).tsum_eq_zero_add]
  simp

lemma summ_cov (c : S → ℝ) :
    Summable (fun n => ∑ s, φ s * c s * ((T ^ (n + 1)) *ᵥ g) s) := by
  refine summable_sum fun s _ => ?_
  exact ((summable_nat_add_iff 1).2 (summ_pow T hT s₀ δ hδ hD φ hφ g hg s)).mul_left _

lemma tsum_cov (c : S → ℝ) :
    ∑' n, ∑ s, φ s * c s * ((T ^ (n + 1)) *ᵥ g) s = ∑ s, φ s * c s * ∑ x, T s x * hPo T g x := by
  rw [Summable.tsum_finsetSum (fun s _ =>
    ((summable_nat_add_iff 1).2 (summ_pow T hT s₀ δ hδ hD φ hφ g hg s)).mul_left (φ s * c s))]
  refine sum_congr rfl fun s _ => ?_
  rw [tsum_mul_left, mulVec_hPo T hT s₀ δ hδ hD φ hφ g hg s]

lemma var_id : ∑ s, φ s * (∑ x, T s x * hPo T g x ^ 2 - (∑ x, T s x * hPo T g x) ^ 2)
    = ∑ s, φ s * g s ^ 2 + 2 * ∑ s, φ s * g s * ∑ x, T s x * hPo T g x := by
  have h1 := LLNp.stat_mulVec T φ hφ (fun x => hPo T g x ^ 2)
  simp only [mulVec, dotProduct] at h1
  have key : ∀ s, φ s * hPo T g s ^ 2 - φ s * (∑ x, T s x * hPo T g x) ^ 2
      = φ s * g s ^ 2 + 2 * (φ s * g s * ∑ x, T s x * hPo T g x) := by
    intro s
    rw [poisson T hT s₀ δ hδ hD φ hφ g hg s]
    ring
  rw [show (∑ s, φ s * (∑ x, T s x * hPo T g x ^ 2 - (∑ x, T s x * hPo T g x) ^ 2)) =
      ∑ s, (φ s * hPo T g s ^ 2 - φ s * (∑ x, T s x * hPo T g x) ^ 2) by
    rw [Finset.sum_sub_distrib, ← h1, ← Finset.sum_sub_distrib]
    refine sum_congr rfl fun s _ => by ring]
  rw [Finset.sum_congr rfl fun s _ => key s, Finset.sum_add_distrib, Finset.mul_sum]

end hyp

lemma v_eq (hT : IsStochastic T) (h : S → ℝ) (s : S) :
    ∑ x, T s x * h x ^ 2 - (∑ x, T s x * h x) ^ 2 =
      ∑ x, T s x * (h x - ∑ y, T s y * h y) ^ 2 := by
  have e : ∀ c : ℝ, ∑ x, T s x * (h x - c) ^ 2 =
      ∑ x, T s x * h x ^ 2 - 2 * c * ∑ x, T s x * h x + c ^ 2 * ∑ x, T s x := by
    intro c
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun x _ => by ring
  rw [e, hT.2 s]; ring

lemma v_nonneg (hT : IsStochastic T) (h : S → ℝ) (s : S) :
    0 ≤ ∑ x, T s x * h x ^ 2 - (∑ x, T s x * h x) ^ 2 := by
  rw [v_eq T hT h s]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hT.1 s x) (sq_nonneg _)

lemma v_pos (hT : IsStochastic T) (h : S → ℝ) (s x1 x2 : S) (h1 : 0 < T s x1) (h2 : 0 < T s x2)
    (hne : h x1 ≠ h x2) : 0 < ∑ x, T s x * h x ^ 2 - (∑ x, T s x * h x) ^ 2 := by
  rw [v_eq T hT h s]
  have hnn : ∀ x ∈ (univ : Finset S), 0 ≤ T s x * (h x - ∑ y, T s y * h y) ^ 2 :=
    fun x _ => mul_nonneg (hT.1 s x) (sq_nonneg _)
  by_cases hc : h x1 = ∑ y, T s y * h y
  · have : h x2 - ∑ y, T s y * h y ≠ 0 := by intro e; apply hne; linarith
    exact Finset.sum_pos' hnn ⟨x2, mem_univ _,
      mul_pos h2 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this)))⟩
  · have : h x1 - ∑ y, T s y * h y ≠ 0 := by intro e; apply hc; linarith
    exact Finset.sum_pos' hnn ⟨x1, mem_univ _,
      mul_pos h1 (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 this)))⟩

end gen

variable {K : ℕ}

section var
variable (P : Platform K) (a : ℝ)

noncomputable def Fs : St K → ℝ := fun s =>
  zr s.2.1 * (zr s.2.2 - P.meanA a true) / a -
    (1 - zr s.2.1) * (zr s.2.2 - P.meanA a false) / (1 - a)

noncomputable def Lk (g : Fin (K + 1) → ℝ) (k : Fin (K + 1)) (y : Bool) : ℝ :=
  ∑ j, P.interKernel (Platform.postState k y) j * g j

noncomputable def bar (u : St K → ℝ) (j : Fin (K + 1)) : ℝ :=
  ∑ z : Bool, ∑ y : Bool, bernPmf a z * bernPmf (P.p z j) y * u (j, z, y)

noncomputable def gz (z : Bool) (k : Fin (K + 1)) : ℝ := P.p z k - P.meanA a z

lemma jT_mulVec (u : St K → ℝ) (s : St K) :
    (jT P a *ᵥ u) s = Lk P (bar P a u) s.1 s.2.2 := by
  simp only [mulVec, dotProduct, Lk, bar, jT, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun z _ =>
    Finset.sum_congr rfl fun y _ => ?_
  ring

lemma bar_jT (u : St K → ℝ) : bar P a (jT P a *ᵥ u) = P.custKernel a *ᵥ bar P a u := by
  funext j
  have e1 : bar P a (jT P a *ᵥ u) j = ∑ y : Bool, bernPmf (P.qa a j) y * Lk P (bar P a u) j y := by
    simp only [bar, jT_mulVec]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← bern_mix P a j y, Finset.sum_mul]
  rw [e1]
  simp only [mulVec, dotProduct, Platform.custKernel, Lk, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun k _ => ?_
  ring

lemma bar_pow (u : St K → ℝ) (n : ℕ) :
    bar P a ((jT P a ^ n) *ᵥ u) = (P.custKernel a ^ n) *ᵥ bar P a u := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', ← mulVec_mulVec, bar_jT, ih, pow_succ', ← mulVec_mulVec]

lemma bar_F (ha0 : a ≠ 0) (ha1 : 1 - a ≠ 0) :
    bar P a (Fs P a) = gz P a true - gz P a false := by
  funext j
  simp only [bar, Fs, gz, Fintype.sum_bool, bernPmf, zr, Platform.p, Pi.sub_apply]
  simp only [if_true, Bool.false_eq_true, if_false]
  field_simp
  ring

lemma pow_succ_F (ha0 : a ≠ 0) (ha1 : 1 - a ≠ 0) (n : ℕ) (s : St K) :
    ((jT P a ^ (n + 1)) *ᵥ Fs P a) s =
      Lk P ((P.custKernel a ^ n) *ᵥ gz P a true) s.1 s.2.2 -
        Lk P ((P.custKernel a ^ n) *ᵥ gz P a false) s.1 s.2.2 := by
  rw [pow_succ', ← mulVec_mulVec, jT_mulVec, bar_pow, bar_F P a ha0 ha1, mulVec_sub]
  simp only [Lk, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma C_eq (z z' : Bool) (n : ℕ) : P.C a z z' (n + 2) =
    ∑ k, ∑ y : Bool, P.piA a k * bernPmf (P.p z k) y * (zr y - P.meanA a z) *
      Lk P ((P.custKernel a ^ n) *ᵥ gz P a z') k y := by
  unfold Platform.C
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  congr 1
  have := Matrix.dotProduct_mulVec (fun k'' => P.interKernel (Platform.postState k y) k'')
    (P.custKernel a ^ n) (gz P a z')
  simp only [dotProduct] at this
  simp only [Lk]
  rw [this]
  rfl

lemma stat_F_mul (Φ : Fin (K + 1) → Bool → ℝ) (ha0 : a ≠ 0) (ha1 : 1 - a ≠ 0) :
    ∑ s, jφ P a s * Fs P a s * Φ s.1 s.2.2 =
      ∑ k, ∑ y : Bool, P.piA a k * (bernPmf (P.p true k) y * (zr y - P.meanA a true) -
        bernPmf (P.p false k) y * (zr y - P.meanA a false)) * Φ k y := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, jφ, Fs, bernPmf, zr]
  simp only [if_true, Bool.false_eq_true, if_false]
  refine sum_congr rfl fun k _ => ?_
  field_simp
  ring

lemma covTerm_eq (ha0 : a ≠ 0) (ha1 : 1 - a ≠ 0) (n : ℕ) :
    P.covTerm a (n + 2) = ∑ s, jφ P a s * Fs P a s * ((jT P a ^ (n + 1)) *ᵥ Fs P a) s := by
  simp_rw [pow_succ_F P a ha0 ha1 n]
  have h := stat_F_mul P a (fun k y => Lk P ((P.custKernel a ^ n) *ᵥ gz P a true) k y -
        Lk P ((P.custKernel a ^ n) *ᵥ gz P a false) k y) ha0 ha1
  beta_reduce at h
  rw [h]
  unfold Platform.covTerm
  rw [C_eq, C_eq, C_eq, C_eq]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun k _ => sum_congr rfl fun y _ => ?_
  ring

lemma statF2 (ha0 : a ≠ 0) (ha1 : 1 - a ≠ 0) :
    ∑ s, jφ P a s * Fs P a s ^ 2 = P.V a false / (1 - a) + P.V a true / a := by
  simp only [Platform.V, Finset.sum_div, ← Finset.sum_add_distrib, Fintype.sum_prod_type,
    Fintype.sum_bool, jφ, Fs, bernPmf, zr]
  simp only [if_true, Bool.false_eq_true, if_false]
  refine sum_congr rfl fun k _ => ?_
  field_simp
  ring

lemma statF (hP : P.Valid) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (ha0' : a ≠ 0) (ha1' : 1 - a ≠ 0) :
    ∑ s, jφ P a s * Fs P a s = 0 := by
  have hsum := (piA_spec P hP a ha0 ha1).2
  have h := stat_F_mul P a (fun _ _ => 1) ha0' ha1'
  simp only [mul_one] at h
  rw [h]
  simp only [Fintype.sum_bool, bernPmf, zr, if_true, Bool.false_eq_true, if_false]
  simp only [Platform.meanA]
  calc _ = ∑ k, (P.piA a k * P.p true k - P.piA a k * (∑ k, P.piA a k * P.p true k) -
        (P.piA a k * P.p false k - P.piA a k * (∑ k, P.piA a k * P.p false k))) :=
        sum_congr rfl fun k _ => by ring
    _ = 0 := by simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum]; ring

end var

end P31p

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace P31p
open InterferenceDecision Matrix

variable {K : ℕ}

section sig
variable (P : Platform K) (a : ℝ)

lemma interKernel_self_pos (hP : P.Valid) (m : Fin (K + 1)) : 0 < P.interKernel m m := by
  unfold Platform.interKernel
  rw [if_pos le_rfl]
  have : (univ.filter fun κ : Fin (K + 1) => m < κ ∧ κ ≤ m) = ∅ := by
    ext κ
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty, iff_false, not_and, not_le]
    intro h; exact h
  rw [this, prod_empty, one_mul]
  exact div_pos hP.2.1 (by linarith [hP.2.1, P32p.tau_nonneg P hP m])

lemma meanA_pos (hP : P.Valid) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (z : Bool) : 0 < P.meanA a z := by
  obtain ⟨hpos, -⟩ := piA_spec P hP a ha0 ha1
  unfold Platform.meanA
  refine Finset.sum_pos' (fun k _ => mul_nonneg (hpos k).le (P32p.p_nonneg P hP z k))
    ⟨0, mem_univ _, mul_pos (hpos 0) (P32p.p_pos P hP z 0 (by simp; exact hP.1))⟩

noncomputable def hF : St K → ℝ := hPo (jT P a) (Fs P a)

theorem sig_main (hP : P.Valid) (ha0 : 0 < a) (ha1 : a < 1) :
    Summable (fun j : ℕ => P.covTerm a (j + 2)) ∧
    P.sigmaTildeSq a = ∑ s, jφ P a s *
      (∑ x, jT P a s x * hF P a x ^ 2 - (∑ x, jT P a s x * hF P a x) ^ 2) ∧
    0 < P.sigmaTildeSq a ∧
    (∀ s, hF P a s = Fs P a s + ∑ x, jT P a s x * hF P a x) := by
  obtain ⟨δ, hδ, hD⟩ := doeblin P hP a ha0
  have hT := jT_stoch P hP a ha0.le ha1.le
  have hφ := jφ_stat P hP a ha0.le ha1.le
  have ha0' : a ≠ 0 := ha0.ne'
  have ha1' : 1 - a ≠ 0 := by intro h; linarith
  have hg := statF P a hP ha0.le ha1.le ha0' ha1'
  have hcov : (fun j : ℕ => P.covTerm a (j + 2)) =
      fun n => ∑ s, jφ P a s * Fs P a s * ((jT P a ^ (n + 1)) *ᵥ Fs P a) s :=
    funext fun n => covTerm_eq P a ha0' ha1' n
  have hpois : ∀ s, hF P a s = Fs P a s + ∑ x, jT P a s x * hF P a x :=
    fun s => poisson (jT P a) hT _ δ hδ hD _ hφ _ hg s
  have hsig : P.sigmaTildeSq a = ∑ s, jφ P a s *
      (∑ x, jT P a s x * hF P a x ^ 2 - (∑ x, jT P a s x * hF P a x) ^ 2) := by
    unfold hF
    rw [Platform.sigmaTildeSq, congrArg tsum hcov,
      tsum_cov (jT P a) hT _ δ hδ hD _ hφ _ hg (Fs P a),
      var_id (jT P a) hT _ δ hδ hD _ hφ _ hg, statF2 P a ha0' ha1']
  refine ⟨hcov ▸ summ_cov (jT P a) hT _ δ hδ hD _ hφ _ hg (Fs P a), hsig, ?_, hpois⟩

  rw [hsig]
  set s1 : St K := (Fin.last K, true, false)
  set s2 : St K := (Fin.last K, false, false)
  obtain ⟨hpi, -⟩ := piA_spec P hP a ha0.le ha1.le
  have hp1 := P32p.p_last P hP true
  have hp0 := P32p.p_last P hP false
  have hMK := interKernel_self_pos P hP (Fin.last K)
  have hpost : Platform.postState (Fin.last K) false = Fin.last K := by
    simp [Platform.postState]
  refine Finset.sum_pos' (fun s _ => mul_nonneg (hφ.1 s) (v_nonneg _ hT _ s))
    ⟨s1, mem_univ _, mul_pos ?_ ?_⟩
  · simp only [s1, jφ, bernPmf, if_true, Bool.false_eq_true, if_false, hp1]
    have := hpi (Fin.last K)
    rw [sub_zero, mul_one]; exact mul_pos this ha0
  · have h11 : 0 < jT P a s1 s1 := by
      simp only [s1, jT, bernPmf, if_true, Bool.false_eq_true, if_false, hp1, hpost]
      rw [sub_zero, mul_one]; exact mul_pos hMK ha0
    have h12 : 0 < jT P a s1 s2 := by
      simp only [s1, s2, jT, bernPmf, if_true, Bool.false_eq_true, if_false, hp0, hpost]
      rw [sub_zero, mul_one]; exact mul_pos hMK (by linarith)
    refine v_pos _ hT _ s1 s1 s2 h11 h12 ?_
    have hrow : ∀ x, jT P a s1 x = jT P a s2 x := fun x => rfl
    have hF1 : Fs P a s1 = -(P.meanA a true / a) := by
      simp only [s1, Fs, zr, if_true, Bool.false_eq_true, if_false]; ring
    have hF2 : Fs P a s2 = P.meanA a false / (1 - a) := by
      simp only [s2, Fs, zr, if_true, Bool.false_eq_true, if_false]; ring
    rw [hpois s1, hpois s2, hF1, hF2]
    simp only [hrow]
    have m1 := meanA_pos P a hP ha0.le ha1.le true
    have m0 := meanA_pos P a hP ha0.le ha1.le false
    have : 0 < P.meanA a true / a := div_pos m1 ha0
    have : 0 < P.meanA a false / (1 - a) := div_pos m0 (by linarith)
    intro h; linarith

end sig

end P31p

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace P31p
open InterferenceDecision Matrix

section genp
variable {Ω : ℕ → Type*} [∀ N, Fintype (Ω N)]

lemma probOf_nonneg {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E : X → Prop) :
    0 ≤ probOf w E := by
  classical
  unfold probOf
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> simp [hw x]

lemma probOf_le_add {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E A B : X → Prop)
    (h : ∀ x, E x → A x ∨ B x) : probOf w E ≤ probOf w A + probOf w B := by
  classical
  unfold probOf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have := hw x
  by_cases hE : E x
  · rcases h x hE with hA | hB
    · rw [if_pos hE, if_pos hA]; split_ifs <;> linarith
    · rw [if_pos hE, if_pos hB]; split_ifs <;> linarith
  · rw [if_neg hE]; split_ifs <;> linarith

lemma probOf_mono {X : Type*} [Fintype X] (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (E A : X → Prop)
    (h : ∀ x, E x → A x) : probOf w E ≤ probOf w A := by
  refine (probOf_le_add w hw E A (fun _ => False) fun x hx => Or.inl (h x hx)).trans ?_
  rw [P32p.probOf_false, add_zero]

lemma convInProb_off (w : ∀ N, Ω N → ℝ) (hw : ∀ N ω, 0 ≤ w N ω) (f g : ∀ N, Ω N → ℝ) (c : ℝ)
    (D : ∀ N, Ω N → Prop) (hf : ConvInProb w f c)
    (hD : Tendsto (fun N => probOf (w N) (D N)) atTop (𝓝 0))
    (heq : ∀ N ω, ¬ D N ω → f N ω = g N ω) : ConvInProb w g c := by
  intro ε hε
  have h0 : Tendsto (fun N => probOf (w N) (fun ω => ε < |f N ω - c|) + probOf (w N) (D N))
      atTop (𝓝 0) := by
    simpa using (hf ε hε).add hD
  refine squeeze_zero (fun N => probOf_nonneg _ (hw N) _) (fun N => ?_) h0
  refine probOf_le_add _ (hw N) _ _ _ fun ω hω => ?_
  by_cases hd : D N ω
  · exact Or.inr hd
  · left; rw [heq N ω hd]; exact hω

lemma tight_mul (w : ∀ N, Ω N → ℝ) (hw : ∀ N ω, 0 ≤ w N ω) (X R : ∀ N, Ω N → ℝ) (Kc : ℝ)
    (hK : 0 ≤ Kc) (hX : ∀ N, ∑ ω, w N ω * X N ω ^ 2 ≤ Kc) (hR : ConvInProb w R 0) :
    ConvInProb w (fun N ω => X N ω * R N ω) 0 := by
  classical
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro η hη
  set M : ℝ := 2 * Kc / η + 1 with hM
  have hM1 : 1 ≤ M := by have : 0 ≤ 2 * Kc / η := by positivity
                         linarith
  have hM0 : 0 < M := by linarith
  have hKM : Kc / M ^ 2 < η / 2 := by
    have h1 : Kc / M ^ 2 ≤ Kc / M := div_le_div_of_nonneg_left hK hM0 (by nlinarith)
    have h2 : Kc / M < η / 2 := by
      rw [div_lt_iff₀ hM0, hM]
      have : η / 2 * (2 * Kc / η + 1) = Kc + η / 2 := by field_simp
      rw [this]; linarith
    linarith
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hR (ε / M) (by positivity)) (η / 2) (by linarith)
  refine ⟨N0, fun N hN => ?_⟩
  have hN0' := hN0 N hN
  rw [Real.dist_eq, sub_zero] at hN0' ⊢
  have hp0 := probOf_nonneg (w N) (hw N) (fun ω => ε < |X N ω * R N ω - 0|)
  have hpR := probOf_nonneg (w N) (hw N) (fun ω => ε / M < |R N ω - 0|)
  rw [abs_of_nonneg hp0]
  rw [abs_of_nonneg hpR] at hN0'
  have hs : probOf (w N) (fun ω => ε < |X N ω * R N ω - 0|) ≤
      probOf (w N) (fun ω => ε / M < |R N ω - 0|) + ∑ ω, w N ω * X N ω ^ 2 / M ^ 2 := by
    unfold probOf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ω _ => ?_
    have hw0 := hw N ω
    have hq : 0 ≤ w N ω * X N ω ^ 2 / M ^ 2 := by positivity
    by_cases h1 : ε < |X N ω * R N ω - 0|
    · rw [if_pos h1]
      by_cases h2 : ε / M < |R N ω - 0|
      · rw [if_pos h2]; linarith
      · rw [if_neg h2, zero_add]
        push_neg at h2
        rw [sub_zero] at h1 h2
        have hXM : M < |X N ω| := by
          by_contra hc; push_neg at hc
          have : |X N ω * R N ω| ≤ M * (ε / M) := by
            rw [abs_mul]; exact mul_le_mul hc h2 (abs_nonneg _) hM0.le
          rw [mul_div_cancel₀ _ hM0.ne'] at this; linarith
        have : M ^ 2 ≤ X N ω ^ 2 := by rw [← sq_abs (X N ω)]; nlinarith
        rw [le_div_iff₀ (by positivity)]
        nlinarith [mul_nonneg hw0 (sub_nonneg.2 this)]
    · rw [if_neg h1]; split_ifs <;> linarith
  have : ∑ ω, w N ω * X N ω ^ 2 / M ^ 2 ≤ Kc / M ^ 2 := by
    rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right (hX N) (by positivity)
  linarith

lemma convInLaw_transport {Ω' : ℕ → Type*} [∀ N, Fintype (Ω' N)] (e : ∀ N, Ω N ≃ Ω' N)
    (w : ∀ N, Ω' N → ℝ) (f : ∀ N, Ω' N → ℝ) (μ : Measure ℝ)
    (h : ConvInLaw (fun N s => w N (e N s)) (fun N s => f N (e N s)) μ) : ConvInLaw w f μ := by
  intro g
  refine (h g).congr' (Eventually.of_forall fun N => ?_)
  exact Equiv.sum_comp (e N) (fun ω => w N ω * g (f N ω))

end genp

lemma tight_chain {S : Type*} [Fintype S] [DecidableEq S] (T : Matrix S S ℝ) (hT : IsStochastic T)
    (s₀ : S) (δ : ℝ) (hδ : 0 < δ) (hD : ∀ s, δ ≤ T s s₀) (φ : S → ℝ) (hφ : IsStationaryDist T φ)
    (g : S → ℝ) (hg : ∑ x, φ x * g x = 0) (μ : S → ℝ) (hμ : IsProbVec μ) (N : ℕ) :
    ∑ s, LLNp.pw T μ N s * ((∑ i, g (s i)) / Real.sqrt N) ^ 2 ≤
      (∑ x, |g x|) ^ 2 + 2 * (∑ x, |g x|) * (2 * (∑ x, |g x|) / δ) := by
  have hm := LLNp.second_moment T hT s₀ δ hδ (delta_le_one T hT s₀ δ hD) hD φ hφ g hg _
    (gbound g) N μ hμ
  unfold LLNp.E LLNp.Ssum at hm
  have hB : 0 ≤ ∑ x, |g x| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hC : 0 ≤ (∑ x, |g x|) ^ 2 + 2 * (∑ x, |g x|) * (2 * (∑ x, |g x|) / δ) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hB)
      (div_nonneg (mul_nonneg zero_le_two hB) hδ.le))
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    calc _ = (0 : ℝ) := by simp
      _ ≤ _ := hC
  · have hNr : (0 : ℝ) < N := by exact_mod_cast hpos
    have e : ∀ s : Fin N → S, LLNp.pw T μ N s * ((∑ i, g (s i)) / Real.sqrt N) ^ 2 =
        LLNp.pw T μ N s * (∑ i, g (s i)) ^ 2 / N := by
      intro s; rw [div_pow, Real.sq_sqrt hNr.le]; ring
    rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.sum_div, div_le_iff₀ hNr]
    linarith

variable {K : ℕ}

noncomputable def fZ : St K → ℝ := fun s => zr s.2.1
noncomputable def fZY : St K → ℝ := fun s => zr s.2.1 * zr s.2.2
noncomputable def fCY : St K → ℝ := fun s => (1 - zr s.2.1) * zr s.2.2
noncomputable def fA (m : ℝ) : St K → ℝ := fun s => zr s.2.1 * (zr s.2.2 - m)
noncomputable def fB (m : ℝ) : St K → ℝ := fun s => (1 - zr s.2.1) * (zr s.2.2 - m)

lemma nTreat_eq' {N : ℕ} (ζ : Fin N → Bool) : (nTreat ζ : ℝ) = ∑ i, zr (ζ i) := by
  unfold nTreat; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  cases ζ i <;> simp [zr]

lemma nCtrl_eq'' {N : ℕ} (ζ : Fin N → Bool) : (nCtrl ζ : ℝ) = N - ∑ i, zr (ζ i) := by
  have : (nCtrl ζ : ℝ) = ∑ i, (1 - zr (ζ i)) := by
    unfold nCtrl; rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    cases ζ i <;> simp [zr]
  rw [this, Finset.sum_sub_distrib]; simp

lemma G_eq {N : ℕ} (s : Fin N → St K) : ExpGTE (toOut N s) =
    (∑ i, fZY (s i)) / (∑ i, fZ (s i)) - (∑ i, fCY (s i)) / ((N : ℝ) - ∑ i, fZ (s i)) := by
  unfold ExpGTE gteHat ybar1 ybar0
  rw [nCtrl_eq'', nTreat_eq']
  simp only [toOut, Equiv.coe_fn_mk, fZY, fZ, fCY]

section stat
variable (P : Platform K) (a : ℝ)

lemma jφ_sum (f : St K → ℝ) : ∑ s, jφ P a s * f s =
    ∑ k, P.piA a k * (a * (P.p1 k * f (k, true, true) + (1 - P.p1 k) * f (k, true, false)) +
      (1 - a) * (P.p0 k * f (k, false, true) + (1 - P.p0 k) * f (k, false, false))) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, jφ, bernPmf, Platform.p, if_true,
    Bool.false_eq_true, if_false]
  refine sum_congr rfl fun k _ => by ring

lemma meanA_t : P.meanA a true = ∑ k, P.piA a k * P.p1 k := by
  simp [Platform.meanA, Platform.p]

lemma meanA_f : P.meanA a false = ∑ k, P.piA a k * P.p0 k := by
  simp [Platform.meanA, Platform.p]

lemma ADE_eq : P.ADE a = P.meanA a true - P.meanA a false := by
  rw [meanA_t, meanA_f]; rfl

lemma stat_means (hpi : ∑ k, P.piA a k = 1) :
    ∑ x, jφ P a x * fZ x = a ∧ ∑ x, jφ P a x * fZY x = a * P.meanA a true ∧
    ∑ x, jφ P a x * fCY x = (1 - a) * P.meanA a false ∧
    ∑ x, jφ P a x * fA (P.meanA a true) x = 0 ∧ ∑ x, jφ P a x * fB (P.meanA a false) x = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [jφ_sum]; trans ∑ k, a * P.piA a k
    · exact sum_congr rfl fun k _ => by
        simp only [fZ, zr, if_true, Bool.false_eq_true, if_false]; ring
    · rw [← mul_sum, hpi, mul_one]
  · rw [jφ_sum]; trans ∑ k, a * (P.piA a k * P.p1 k)
    · exact sum_congr rfl fun k _ => by
        simp only [fZY, zr, if_true, Bool.false_eq_true, if_false]; ring
    · rw [← mul_sum, meanA_t]
  · rw [jφ_sum]; trans ∑ k, (1 - a) * (P.piA a k * P.p0 k)
    · exact sum_congr rfl fun k _ => by
        simp only [fCY, zr, if_true, Bool.false_eq_true, if_false]; ring
    · rw [← mul_sum, meanA_f]
  · rw [jφ_sum]; trans ∑ k, (a * (P.piA a k * P.p1 k) - a * P.meanA a true * P.piA a k)
    · exact sum_congr rfl fun k _ => by
        simp only [fA, zr, if_true, Bool.false_eq_true, if_false]; ring
    · rw [Finset.sum_sub_distrib, ← mul_sum, ← mul_sum, hpi, ← meanA_t]; ring
  · rw [jφ_sum]; trans ∑ k, ((1 - a) * (P.piA a k * P.p0 k) - (1 - a) * P.meanA a false * P.piA a k)
    · exact sum_congr rfl fun k _ => by
        simp only [fB, zr, if_true, Bool.false_eq_true, if_false]; ring
    · rw [Finset.sum_sub_distrib, ← mul_sum, ← mul_sum, hpi, ← meanA_f]; ring

end stat

lemma cont_div (c d : ℝ) (hd : d ≠ 0) :
    ContinuousAt (Function.uncurry fun x y : ℝ => x / y) (c, d) :=
  continuous_fst.continuousAt.div continuous_snd.continuousAt hd

lemma cont_div1 (c d : ℝ) (hd : 1 - d ≠ 0) :
    ContinuousAt (Function.uncurry fun x y : ℝ => x / (1 - y)) (c, d) :=
  continuous_fst.continuousAt.div (continuous_const.sub continuous_snd).continuousAt hd

lemma cont_sub (c d : ℝ) : ContinuousAt (Function.uncurry fun x y : ℝ => x - y) (c, d) :=
  (continuous_fst.sub continuous_snd).continuousAt

lemma cont_inv (c d e : ℝ) (hc : c ≠ 0) :
    ContinuousAt (Function.uncurry fun x (_ : ℝ) => x⁻¹ - e) (c, d) :=
  (continuous_fst.continuousAt.inv₀ hc).sub continuousAt_const

lemma cont_inv1 (c d e : ℝ) (hc : 1 - c ≠ 0) :
    ContinuousAt (Function.uncurry fun x (_ : ℝ) => (1 - x)⁻¹ - e) (c, d) :=
  ((continuous_const.sub continuous_fst).continuousAt.inv₀ hc).sub continuousAt_const

end P31p

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace P31p
open InterferenceDecision Matrix

variable {K : ℕ}

theorem main31 (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁) :
    ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun _ ω => ExpGTE ω) (P.ADE a) ∧
    Summable (fun j : ℕ => P.covTerm a (j + 2)) ∧
    ConvInLaw (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => Real.sqrt N * (ExpGTE ω - P.ADE a))
      (gaussianReal 0 (P.sigmaTildeSq a).toNNReal) ∧
    0 < P.sigmaTildeSq a := by
  obtain ⟨hsum, hsig, hpos, hpois⟩ := sig_main P a hP ha0 ha1
  obtain ⟨δ, hδ, hD⟩ := doeblin P hP a ha0
  have hT := jT_stoch P hP a ha0.le ha1.le
  have hφ := jφ_stat P hP a ha0.le ha1.le
  have hμ := jμ_prob P hP a ha0.le ha1.le ν₁ hν₁
  have hpi := (piA_spec P hP a ha0.le ha1.le).2
  obtain ⟨mZ, mZY, mCY, mA, mB⟩ := stat_means P a hpi
  have ha0' : a ≠ 0 := ha0.ne'
  have ha1' : 1 - a ≠ 0 := by intro h; linarith
  have hw0 : ∀ N (s : Fin N → St K), 0 ≤ LLNp.pw (jT P a) (jμ P a ν₁) N s :=
    fun N s => LLNp.pw_nonneg _ hT N _ hμ.1 s
  have hw1 : ∀ N, ∑ s : Fin N → St K, LLNp.pw (jT P a) (jμ P a ν₁) N s = 1 := fun N => by
    have := LLNp.E_one _ hT N _ hμ.2
    simpa [LLNp.E] using this
  have lln : ∀ f : St K → ℝ, ConvInProb (fun N => LLNp.pw (jT P a) (jμ P a ν₁) N)
      (fun N s => (∑ i, f (s i)) / N) (∑ x, jφ P a x * f x) :=
    fun f => fmc_lln (jT P a) hT (0, true, true) δ hδ hD (jφ P a) hφ (jμ P a ν₁) hμ f
  have hZ := lln fZ
  rw [mZ] at hZ
  have hZY := lln fZY
  rw [mZY] at hZY
  have hCY := lln fCY
  rw [mCY] at hCY
  set w : ∀ N, (Fin N → St K) → ℝ := fun N => LLNp.pw (jT P a) (jμ P a ν₁) N with hwdef

  have h1 : ConvInProb w (fun N s => ((∑ i, fZY (s i)) / N) / ((∑ i, fZ (s i)) / N))
      (P.meanA a true) :=
    P32p.cp2 w hw0 _ _ _ _ (fun x y => x / y) (cont_div _ _ ha0') hZY hZ _
      (by field_simp)
  have h2 : ConvInProb w (fun N s => ((∑ i, fCY (s i)) / N) / (1 - (∑ i, fZ (s i)) / N))
      (P.meanA a false) :=
    P32p.cp2 w hw0 _ _ _ _ (fun x y => x / (1 - y)) (cont_div1 _ _ ha1') hCY hZ _
      (by field_simp)
  have h3 := P32p.cp2 w hw0 _ _ _ _ (fun x y => x - y) (cont_sub _ _) h1 h2 (P.ADE a)
    (ADE_eq P a).symm
  have hG : ConvInProb w (fun N s => ExpGTE (toOut N s)) (P.ADE a) := by
    refine P32p.convInProb_ev w _ _ _ h3 ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    intro s
    have hNr : (N : ℝ) ≠ 0 := by positivity
    rw [G_eq, div_div_div_cancel_right₀ hNr, one_sub_div hNr, div_div_div_cancel_right₀ hNr]

  have hv := lln (fun s => ∑ x, jT P a s x * hF P a x ^ 2 - (∑ x, jT P a s x * hF P a x) ^ 2)
  rw [← hsig] at hv
  have hU := fmc_mart_clt (jT P a) hT (jμ P a ν₁) hμ (hF P a) (P.sigmaTildeSq a) hpos.le hv
  have hU' : ConvInLaw w (fun N s => (∑ i, Fs P a (s i)) / Real.sqrt N)
      (gaussianReal 0 (P.sigmaTildeSq a).toNNReal) := by
    have e : (fun N (s : Fin N → St K) => (∑ i, Fs P a (s i)) / Real.sqrt N) = fun (N : ℕ) (s : Fin N → St K) =>
        (∑ i, (hF P a (s i) - ∑ x', jT P a (s i) x' * hF P a x')) / Real.sqrt N := by
      funext N s; congr 1; refine sum_congr rfl fun i _ => ?_; rw [hpois (s i)]; ring
    rw [e]; exact hU

  have hid : ∀ N (s : Fin N → St K), (∑ i, fZ (s i)) ≠ 0 → (N : ℝ) - ∑ i, fZ (s i) ≠ 0 →
      (∑ i, fA (P.meanA a true) (s i)) / Real.sqrt N * (((∑ i, fZ (s i)) / N)⁻¹ - 1 / a) -
        (∑ i, fB (P.meanA a false) (s i)) / Real.sqrt N *
          ((1 - (∑ i, fZ (s i)) / N)⁻¹ - 1 / (1 - a)) =
      Real.sqrt N * (ExpGTE (toOut N s) - P.ADE a) - (∑ i, Fs P a (s i)) / Real.sqrt N := by
    intro N s hn1 hn0
    have hN : (N : ℝ) ≠ 0 := by
      rintro hN
      have : N = 0 := by exact_mod_cast hN
      subst this; exact hn1 (by simp)
    have eA : ∑ i, fA (P.meanA a true) (s i) =
        ∑ i, fZY (s i) - P.meanA a true * ∑ i, fZ (s i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_; simp only [fA, fZY, fZ]; ring
    have eB : ∑ i, fB (P.meanA a false) (s i) =
        ∑ i, fCY (s i) - P.meanA a false * ((N : ℝ) - ∑ i, fZ (s i)) := by
      have : (N : ℝ) = ∑ _i : Fin N, (1 : ℝ) := by simp
      rw [this, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_; simp only [fB, fCY, fZ]; ring
    have eF : ∑ i, Fs P a (s i) =
        (∑ i, fA (P.meanA a true) (s i)) / a - (∑ i, fB (P.meanA a false) (s i)) / (1 - a) := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_; simp only [Fs, fA, fB]
    rw [G_eq, ADE_eq, inv_div, one_sub_div hN, inv_div, eF, eA, eB]
    have hr : (N : ℝ) = Real.sqrt N * Real.sqrt N := (Real.mul_self_sqrt (Nat.cast_nonneg N)).symm
    have hr0 : Real.sqrt N ≠ 0 := by intro h; rw [h, mul_zero] at hr; exact hN hr
    set r := Real.sqrt N
    set n1 := ∑ i, fZ (s i)
    rw [hr] at hn0 ⊢
    have hn0' : r ^ 2 - n1 ≠ 0 := by rw [sq]; exact hn0
    have hn0'' : -n1 + r ^ 2 ≠ 0 := by rw [neg_add_eq_sub]; exact hn0'
    field_simp
    ring

  have hDp : Tendsto (fun N => probOf (w N)
      (fun s => ¬ ((∑ i, fZ (s i)) ≠ 0 ∧ (N : ℝ) - ∑ i, fZ (s i) ≠ 0))) atTop (𝓝 0) := by
    set ε0 := min a (1 - a) / 2 with hε0d
    have hm1 : ε0 < a := by have := min_le_left a (1 - a); linarith [lt_min ha0 (sub_pos.2 ha1)]
    have hm2 : ε0 < 1 - a := by
      have := min_le_right a (1 - a); linarith [lt_min ha0 (sub_pos.2 ha1)]
    have hε0 : 0 < ε0 := by have := lt_min ha0 (sub_pos.2 ha1); positivity
    refine squeeze_zero' (Eventually.of_forall fun N => probOf_nonneg _ (hw0 N) _) ?_ (hZ ε0 hε0)
    filter_upwards [eventually_ge_atTop 1] with N hN
    refine probOf_mono _ (hw0 N) _ _ fun s hs => ?_
    have hNr : (N : ℝ) ≠ 0 := by positivity
    rw [not_and_or, not_not, not_not] at hs
    rcases hs with h | h
    · rw [h, zero_div, zero_sub, abs_neg, abs_of_pos ha0]; exact hm1
    · have : (∑ i, fZ (s i)) / N = 1 := by rw [div_eq_one_iff_eq hNr]; linarith
      rw [this, abs_of_pos (by linarith)]; exact hm2
  have hR1 : ConvInProb w (fun N s => ((∑ i, fZ (s i)) / N)⁻¹ - 1 / a) 0 :=
    P32p.cp2 w hw0 _ _ _ _ (fun x _ => x⁻¹ - 1 / a) (cont_inv _ _ _ ha0') hZ hZ 0
      (by simp)
  have hR2 : ConvInProb w (fun N s => (1 - (∑ i, fZ (s i)) / N)⁻¹ - 1 / (1 - a)) 0 :=
    P32p.cp2 w hw0 _ _ _ _ (fun x _ => (1 - x)⁻¹ - 1 / (1 - a)) (cont_inv1 _ _ _ ha1') hZ hZ 0
      (by simp)
  have hX1 := tight_chain (jT P a) hT (0, true, true) δ hδ hD (jφ P a) hφ
    (fA (P.meanA a true)) mA (jμ P a ν₁) hμ
  have hX2 := tight_chain (jT P a) hT (0, true, true) δ hδ hD (jφ P a) hφ
    (fB (P.meanA a false)) mB (jμ P a ν₁) hμ
  have hC : ∀ g : St K → ℝ,
      0 ≤ (∑ x, |g x|) ^ 2 + 2 * (∑ x, |g x|) * (2 * (∑ x, |g x|) / δ) := fun g => by
    have hB : 0 ≤ ∑ x, |g x| := Finset.sum_nonneg fun x _ => abs_nonneg _
    exact add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg zero_le_two hB)
      (div_nonneg (mul_nonneg zero_le_two hB) hδ.le))
  have hT1 := tight_mul w hw0 (fun N s => (∑ i, fA (P.meanA a true) (s i)) / Real.sqrt N)
    _ _ (hC _) hX1 hR1
  have hT2 := tight_mul w hw0 (fun N s => (∑ i, fB (P.meanA a false) (s i)) / Real.sqrt N)
    _ _ (hC _) hX2 hR2
  have hdiff := P32p.cp2 w hw0 _ _ 0 0 (fun x y => x - y) (cont_sub _ _) hT1 hT2 0 (sub_zero 0)
  have hVU := convInProb_off w hw0 _
    (fun N s => Real.sqrt N * (ExpGTE (toOut N s) - P.ADE a) - (∑ i, Fs P a (s i)) / Real.sqrt N)
    0 _ hdiff hDp (fun N s hs => by
      rw [not_not] at hs
      exact hid N s hs.1 hs.2)
  have hV := conv_inLaw_congr w _
    (fun N s => Real.sqrt N * (ExpGTE (toOut N s) - P.ADE a)) hw0 hw1 _ hU' hVU
  refine ⟨?_, hsum, ?_, hpos⟩
  · refine P32p.convInProb_transport (fun N => toOut N) _ _ _ ?_
    simp only [weight_eq]
    exact hG
  · refine convInLaw_transport (fun N => toOut N) _ _ _ ?_
    simp only [weight_eq]
    exact hV

end P31p

open InterferenceDecision

theorem solution {K : ℕ} (P : Platform K) (hP : P.Valid) (a : ℝ) (ha0 : 0 < a) (ha1 : a < 1)
    (ν₁ : Fin (K + 1) → ℝ) (hν₁ : IsProbVec ν₁) :
    ConvInProb (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun _ ω => ExpGTE ω) (P.ADE a) ∧
    Summable (fun j : ℕ => P.covTerm a (j + 2)) ∧
    ConvInLaw (Ω := fun N => Platform.ExpOutcome K N) (fun N => P.expWeight a ν₁ N)
      (fun N ω => Real.sqrt N * (ExpGTE ω - P.ADE a))
      (gaussianReal 0 (P.sigmaTildeSq a).toNNReal) ∧
    0 < P.sigmaTildeSq a :=
  P31p.main31 P hP a ha0 ha1 ν₁ hν₁
