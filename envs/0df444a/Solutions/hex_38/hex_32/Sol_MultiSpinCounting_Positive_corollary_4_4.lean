-- Prove2me | solution 1 for MultiSpinCounting.Positive.corollary_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:49.048126+00:00
-- url     : https://prove2.me/submissions/34162e88-9240-4128-9276-378b6038baf7

import Mathlib
import Theorems.hex_02.hex_1b.Thm_MultiSpinCounting_Positive_proposition_4_3
import Theorems.hex_af.hex_4e.Thm_MultiSpinCounting_Positive_soundness

namespace C44
open MultiSpinCounting.Positive

variable {n q : ℕ}

theorem child_active (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    (child Φ v i a b).active = Φ.active.erase v := rfl

theorem child_graph (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    (child Φ v i a b).graph = Φ.graph := rfl

theorem child_interaction (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    (child Φ v i a b).interaction = Φ.interaction := rfl

theorem mem_neighbors {Φ : Instance n q ℚ} {v u : Fin n} :
    u ∈ neighbors Φ v ↔ u ∈ Φ.active ∧ Φ.graph.Adj v u := by
  unfold neighbors; simp

theorem child_pos (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (v : Fin n) (hv : v ∈ Φ.active)
    (i : Fin n) (a b : Fin q) : IsPositive (child Φ v i a b) := by
  obtain ⟨hf, hA⟩ := hΦ
  refine ⟨?_, ?_⟩
  · intro u hu c
    rw [child_active, Finset.mem_erase] at hu
    unfold child
    simp only
    split_ifs with h1 h2 h3
    · have := (hA v hv u (mem_neighbors.1 h1).1 (mem_neighbors.1 h1).2).1 a c
      exact mul_pos this (hf u hu.2 c)
    · have := (hA v hv u (mem_neighbors.1 h1).1 (mem_neighbors.1 h1).2).1 b c
      exact mul_pos this (hf u hu.2 c)
    · exact hf u hu.2 c
    · exact hf u hu.2 c
  · intro u hu w hw huw
    rw [child_active, Finset.mem_erase] at hu hw
    exact hA u hu.2 w hw.2 huw

theorem mem_edges {Φ : Instance n q ℚ} {e : Fin n × Fin n} :
    e ∈ edges Φ ↔ (e.1 ∈ Φ.active ∧ e.2 ∈ Φ.active) ∧ e.1 < e.2 ∧ Φ.graph.Adj e.1 e.2 := by
  unfold edges; simp

theorem child_edges_sub (Φ : Instance n q ℚ) (v i : Fin n) (a b : Fin q) :
    edges (child Φ v i a b) ⊆ edges Φ := by
  intro e he
  rw [mem_edges, child_active, child_graph] at he
  rw [mem_edges]
  simp only [Finset.mem_erase] at he
  exact ⟨⟨he.1.1.2, he.1.2.2⟩, he.2⟩

theorem child_coeff (Φ : Instance n q ℚ) (c : ℝ)
    (hc : ∀ e ∈ edges Φ, cB ((realInstance Φ).interaction e.1 e.2) ≤ c) (v i : Fin n) (a b : Fin q) :
    ∀ e ∈ edges (child Φ v i a b), cB ((realInstance (child Φ v i a b)).interaction e.1 e.2) ≤ c :=
  fun e he => hc e (child_edges_sub Φ v i a b he)

theorem nbr_cB (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (c : ℝ)
    (hc : ∀ e ∈ edges Φ, cB ((realInstance Φ).interaction e.1 e.2) ≤ c) (v : Fin n) (hv : v ∈ Φ.active)
    (i : Fin n) (hi : i ∈ neighbors Φ v) : cB ((realInstance Φ).interaction v i) ≤ c := by
  obtain ⟨hia, hadj⟩ := mem_neighbors.1 hi
  rcases lt_trichotomy v i with h | h | h
  · apply hc (v, i)
    rw [mem_edges]; exact ⟨⟨hv, hia⟩, h, hadj⟩
  · subst h; exact absurd hadj (Φ.graph.irrefl)
  · have he : (i, v) ∈ edges Φ := by
      rw [mem_edges]; exact ⟨⟨hia, hv⟩, h, hadj.symm⟩
    have := hc _ he
    have hsym : (realInstance Φ).interaction v i = (realInstance Φ).interaction i v := by
      funext x y
      show ((Φ.interaction v i x y : ℚ) : ℝ) = ((Φ.interaction i v x y : ℚ) : ℝ)
      rw [(hΦ.2 v hv i hia hadj).2.1 x y]
    rw [hsym]; exact this

theorem deltaB_le {q : ℕ} (A : Fin q → Fin q → ℝ) (c : ℝ) (hc1 : c < 1) (h : cB A ≤ c) :
    deltaB A ≤ 4 * Real.artanh c := by
  unfold cB at h
  have := Real.artanh_le_artanh (Real.neg_one_lt_tanh _) hc1 h
  rw [Real.artanh_tanh] at this
  linarith

open Classical in
theorem mem_saw {Φ : Instance n q ℚ} {v : Fin n} {l : ℕ} :
    sawCount Φ v l = (Finset.univ.filter (fun f : Fin (l+1) → Fin n =>
      f 0 = v ∧ Function.Injective f ∧ (∀ k, f k ∈ Φ.active) ∧
      ∀ k : Fin l, Φ.graph.Adj (f k.castSucc) (f k.succ))).card := by
  unfold sawCount; convert rfl

theorem saw_zero (Φ : Instance n q ℚ) (v : Fin n) (hv : v ∈ Φ.active) : sawCount Φ v 0 = 1 := by
  rw [mem_saw, Finset.card_eq_one]
  refine ⟨fun _ => v, ?_⟩
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨h0, -, -, -⟩; funext k; rw [Fin.fin_one_eq_zero k, h0]
  · rintro rfl
    exact ⟨rfl, fun x y _ => by rw [Fin.fin_one_eq_zero x, Fin.fin_one_eq_zero y], fun _ => hv, fun k => k.elim0⟩

theorem saw_succ (Φ : Instance n q ℚ) (v : Fin n) (hv : v ∈ Φ.active) (a b : Fin q) (l : ℕ) :
    ∑ i ∈ neighbors Φ v, sawCount (child Φ v i a b) i l = sawCount Φ v (l+1) := by
  rw [mem_saw]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 1) (t := neighbors Φ v)]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [mem_saw]
    symm
    apply Finset.card_nbij' (fun g => fun k => g k.succ) (fun f => Fin.cons v f)
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
        Set.mem_ofPred_eq] at hg ⊢
      obtain ⟨⟨h0, hinj, hact, hadj⟩, h1⟩ := hg
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← h1]; rfl
      · intro x y hxy; exact Fin.succ_injective _ (hinj hxy)
      · intro k
        rw [child_active, Finset.mem_erase]
        refine ⟨?_, hact _⟩
        intro h; rw [← h0] at h; exact Fin.succ_ne_zero k (hinj h)
      · intro k
        have := hadj k.succ
        rw [← Fin.succ_castSucc] at this
        exact this
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
        Set.mem_ofPred_eq] at hf ⊢
      obtain ⟨h0, hinj, hact, hadj⟩ := hf
      have hact' : ∀ k, f k ∈ Φ.active ∧ f k ≠ v := by
        intro k; have := hact k; rw [child_active, Finset.mem_erase] at this; exact ⟨this.2, this.1⟩
      refine ⟨⟨rfl, ?_, ?_, ?_⟩, ?_⟩
      · rw [Fin.cons_injective_iff]
        exact ⟨fun ⟨k, hk⟩ => (hact' k).2 hk, hinj⟩
      · intro k
        refine Fin.cases ?_ ?_ k
        · exact hv
        · intro j; exact (hact' j).1
      · intro k
        refine Fin.cases ?_ ?_ k
        · show Φ.graph.Adj v (f 0)
          rw [h0]; exact (mem_neighbors.1 hi).2
        · intro j
          have := hadj j
          rw [child_graph] at this
          simpa [← Fin.succ_castSucc] using this
      · show f 0 = i; exact h0
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter,
        Set.mem_ofPred_eq] at hg
      rw [← hg.1.1]; exact Fin.cons_self_tail g
    · intro f _; rfl
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_filter] at hg
    obtain ⟨h0, hinj, hact, hadj⟩ := hg
    show g 1 ∈ (neighbors Φ v : Set (Fin n))
    rw [Finset.mem_coe, mem_neighbors]
    refine ⟨hact 1, ?_⟩
    have := hadj 0
    rw [← h0]; exact this


theorem diam_nonneg {q : ℕ} (hq : 0 < q) {T : Set (Fin q → ℝ)} (hT : PolyWellDefined T) :
    0 ≤ hilbertDiameter T := by
  obtain ⟨⟨x, hx⟩, -, hpos, hbdd, -⟩ := hT
  have h0 : CompOT.Sinkhorn.hilbertMetric x x = 0 := by
    unfold CompOT.Sinkhorn.hilbertMetric
    have : ∀ i j : Fin q, x i * x j / (x j * x i) = 1 := by
      intro i j
      have := hpos x hx i; have := hpos x hx j
      rw [mul_comm (x j)]; exact div_self (by positivity)
    simp only [this]
    have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
    simp
  unfold hilbertDiameter
  exact le_csSup hbdd ⟨x, hx, x, hx, h0.symm⟩

/-- algebra of the inductive step -/
theorem step_alg {ι : Type} (N : Finset ι) (S : ι → ℕ → ℝ) (c Δ ξ : ℝ) (s : ℕ) :
    ∑ i ∈ N, (c * (Δ * c ^ s * S i (s+1) + 2 * ξ * ∑ r ∈ Finset.range s, c ^ r * S i (r+1)) + 2 * ξ)
      = Δ * c ^ (s+1) * ∑ i ∈ N, S i (s+1)
        + 2 * ξ * (∑ r ∈ Finset.range s, c ^ (r+1) * ∑ i ∈ N, S i (r+1)) + 2 * ξ * N.card := by
  simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ i ∈ N, c * (Δ * c ^ s * S i (s + 1)) = Δ * c ^ (s+1) * S i (s+1) := by
    intro i _; ring
  have h2 : ∀ i ∈ N, ∀ r ∈ Finset.range s, c * (2 * ξ * (c ^ r * S i (r + 1))) =
      2 * ξ * (c ^ (r + 1) * S i (r + 1)) := by intro i _ r _; ring
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_congr rfl (fun r hr => Finset.sum_congr rfl (fun i hi => h2 i hi r hr))]
  ring

section Main
variable (P : ℕ) (c : ℝ)

/-- weighted walk bound -/
noncomputable def Bnd (Ψ : Instance n q ℚ) (v : Fin n) (t : ℕ) : ℝ :=
  4 * Real.artanh c * c ^ t * (sawCount Ψ v (t+1) : ℝ) +
    2 * roundingAccuracy P * ∑ r ∈ Finset.range t, c ^ r * (sawCount Ψ v (r+1) : ℝ)

theorem Bnd_nonneg (hc : 0 < c) (Ψ : Instance n q ℚ) (v : Fin n) (t : ℕ) : 0 ≤ Bnd P c Ψ v t := by
  unfold Bnd roundingAccuracy
  have : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.le
  have : 0 ≤ (2:ℝ) ^ ((2:ℤ) - P) := by positivity
  apply add_nonneg
  · positivity
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg (fun r _ => by positivity)

theorem card_nbr_eq (Ψ : Instance n q ℚ) (v : Fin n) (hv : v ∈ Ψ.active) (a b : Fin q) :
    ((neighbors Ψ v).card : ℝ) = (sawCount Ψ v 1 : ℝ) := by
  rw [← saw_succ Ψ v hv a b 0]
  rw [Finset.card_eq_sum_ones, Finset.sum_congr rfl (fun i hi => (saw_zero (child Ψ v i a b) i
    (by rw [child_active, Finset.mem_erase]; exact ⟨fun h => by
          subst h; exact Ψ.graph.irrefl (mem_neighbors.1 hi).2, (mem_neighbors.1 hi).1⟩)).symm)]

theorem main_ind (hq : 3 ≤ q) (hP : 3 ≤ P) (hc : 0 < c) (hc1 : c < 1) :
    ∀ (t : ℕ) (Ψ : Instance n q ℚ), IsPositive Ψ →
      (∀ e ∈ edges Ψ, cB ((realInstance Ψ).interaction e.1 e.2) ≤ c) →
      ∀ v ∈ Ψ.active, PolyWellDefined (polytope P t Ψ v) ∧
        hilbertDiameter (polytope P t Ψ v) ≤ Bnd P c Ψ v t := by
  have hq0 : 0 < q := by omega
  intro t
  induction t with
  | zero =>
    intro Ψ hΨ hcoef v hv
    obtain ⟨hw, h⟩ := proposition_4_3 hq Ψ hΨ P 0 hP v hv
    refine ⟨hw, ?_⟩
    split_ifs at h with hne
    · refine h.trans ?_
      have : ∑ i ∈ neighbors Ψ v, deltaB ((realInstance Ψ).interaction v i) ≤
          ∑ i ∈ neighbors Ψ v, 4 * Real.artanh c :=
        Finset.sum_le_sum (fun i hi => deltaB_le _ c hc1 (nbr_cB Ψ hΨ c hcoef v hv i hi))
      refine this.trans (le_of_eq ?_)
      rw [Finset.sum_const, nsmul_eq_mul, card_nbr_eq Ψ v hv ⟨0, hq0⟩ ⟨0, hq0⟩]
      unfold Bnd; simp; ring
    · rw [h]; exact Bnd_nonneg P c hc Ψ v 0
  | succ s ih =>
    intro Ψ hΨ hcoef v hv
    obtain ⟨hw, h⟩ := proposition_4_3 hq Ψ hΨ P (s+1) hP v hv
    refine ⟨hw, ?_⟩
    split_ifs at h with hne
    · obtain ⟨-, h⟩ := h
      refine h.trans ?_
      apply csSup_le
      · exact ⟨_, ⟨0, hq0⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], rfl⟩
      · rintro r ⟨a, b, -, rfl⟩
        have hchild : ∀ i ∈ neighbors Ψ v,
            cB ((realInstance Ψ).interaction v i) * hilbertDiameter (polytope P s (child Ψ v i a b) i)
              + 2 * roundingAccuracy P ≤
            c * Bnd P c (child Ψ v i a b) i s + 2 * roundingAccuracy P := by
          intro i hi
          have hia : i ∈ (child Ψ v i a b).active := by
            rw [child_active, Finset.mem_erase]
            exact ⟨fun h => by subst h; exact Ψ.graph.irrefl (mem_neighbors.1 hi).2,
              (mem_neighbors.1 hi).1⟩
          obtain ⟨hw', hd'⟩ := ih (child Ψ v i a b) (child_pos Ψ hΨ v hv i a b)
            (child_coeff Ψ c hcoef v i a b) i hia
          have hdn := diam_nonneg hq0 hw'
          have := nbr_cB Ψ hΨ c hcoef v hv i hi
          gcongr
        refine (Finset.sum_le_sum hchild).trans (le_of_eq ?_)
        unfold Bnd
        rw [step_alg (neighbors Ψ v) (fun i m => (sawCount (child Ψ v i a b) i m : ℝ)) c
          (4 * Real.artanh c) (roundingAccuracy P) s]
        simp only [← Nat.cast_sum, saw_succ Ψ v hv a b]
        rw [card_nbr_eq Ψ v hv a b, Finset.sum_range_succ']
        push_cast
        ring
    · rw [h]; exact Bnd_nonneg P c hc Ψ v (s+1)

end Main


theorem saw_le (Φ : Instance n q ℚ) (N : ℕ) (K α D : ℝ) (hw : WalkBound Φ N K α D)
    (v : Fin n) (hv : v ∈ Φ.active) (l : ℕ) :
    (sawCount Φ v (l+1) : ℝ) ≤ K * (N:ℝ)^α * D^(l+1) := by
  refine le_trans ?_ (hw (l+1))
  unfold sawMax
  rw [if_neg (by omega)]
  exact_mod_cast Finset.le_sup (f := fun u => sawCount Φ u (l+1)) hv

theorem geom_le (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) (R : ℕ) :
    ∑ r ∈ Finset.range R, ρ ^ r ≤ 1 / (1 - ρ) := by
  rw [geom_sum_eq h1.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  apply div_le_div_of_nonneg_right _ (by linarith)
  have := pow_nonneg h0 R
  linarith

theorem Bnd_le (P : ℕ) (c : ℝ) (hc : 0 < c) (Φ : Instance n q ℚ) (N : ℕ) (K α D : ℝ)
    (hK : 1 ≤ K) (hD : 1 ≤ D) (hDc : D * c < 1)
    (hw : WalkBound Φ N K α D) (v : Fin n) (hv : v ∈ Φ.active) (R : ℕ) :
    Bnd P c Φ v R ≤ K*(N:ℝ)^α*D * (4*Real.artanh c*(D*c)^R + 2*roundingAccuracy P/(1-D*c)) := by
  have hA : 0 ≤ Real.artanh c := Real.artanh_nonneg hc.le
  have hξ : 0 ≤ roundingAccuracy P := by unfold roundingAccuracy; positivity
  have hKN : 0 ≤ K * (N:ℝ)^α := by positivity
  unfold Bnd
  have h1 : 4 * Real.artanh c * c ^ R * (sawCount Φ v (R+1) : ℝ) ≤
      K*(N:ℝ)^α*D * (4*Real.artanh c*(D*c)^R) := by
    calc _ ≤ 4 * Real.artanh c * c ^ R * (K * (N:ℝ)^α * D^(R+1)) :=
          mul_le_mul_of_nonneg_left (saw_le Φ N K α D hw v hv R) (by positivity)
      _ = _ := by rw [mul_pow, pow_succ]; ring
  have h2 : ∑ r ∈ Finset.range R, c ^ r * (sawCount Φ v (r+1) : ℝ) ≤
      K*(N:ℝ)^α*D * (1 / (1 - D*c)) := by
    calc _ ≤ ∑ r ∈ Finset.range R, K*(N:ℝ)^α*D * (D*c)^r := by
          apply Finset.sum_le_sum; intro r _
          calc _ ≤ c ^ r * (K * (N:ℝ)^α * D^(r+1)) :=
                mul_le_mul_of_nonneg_left (saw_le Φ N K α D hw v hv r) (by positivity)
            _ = _ := by rw [mul_pow, pow_succ]; ring
      _ = K*(N:ℝ)^α*D * ∑ r ∈ Finset.range R, (D*c)^r := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (geom_le _ (by positivity) hDc R) (by positivity)
  have h3 : 2 * roundingAccuracy P * ∑ r ∈ Finset.range R, c ^ r * (sawCount Φ v (r+1) : ℝ) ≤
      K*(N:ℝ)^α*D * (2*roundingAccuracy P/(1-D*c)) := by
    calc _ ≤ 2 * roundingAccuracy P * (K*(N:ℝ)^α*D * (1 / (1 - D*c))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  linarith

/-- every point of a computed polytope is a probability vector -/
theorem sum_eq_one (Φ : Instance n q ℚ) (hΦ : IsPositive Φ) (hq : 0 < q) (v : Fin n)
    (hv : v ∈ Φ.active) (P t : ℕ) (z : Fin q → ℝ) (hz : z ∈ polytope P t Φ v) :
    ∑ a, z a = 1 := by
  have key : ∀ L U : Fin q → Fin q → ℚ, z ∈ polySet (makePoly Φ v L U) → ∑ a, z a = 1 := by
    intro L U hz
    unfold polySet at hz
    unfold makePoly at hz
    split_ifs at hz with hne
    · have h1 := hz (fun _ => 1, 1) (by simp)
      have h2 := hz (fun _ => -1, -1) (by simp)
      simp only [Rat.cast_one, one_mul, Rat.cast_neg, neg_mul, Finset.sum_neg_distrib] at h1 h2
      linarith
    · have hpt : ∀ a, z a = ((Φ.field v a / ∑ c, Φ.field v c : ℚ) : ℝ) := by
        intro a
        have h1 := hz (fun c => if c = a then 1 else 0, Φ.field v a / ∑ c, Φ.field v c)
          (by simp only [List.mem_flatMap, List.mem_finRange, true_and]; exact ⟨a, by simp⟩)
        have h2 := hz (fun c => if c = a then -1 else 0, -(Φ.field v a / ∑ c, Φ.field v c))
          (by simp only [List.mem_flatMap, List.mem_finRange, true_and]; exact ⟨a, by simp⟩)
        simp only [apply_ite (fun x : ℚ => (x : ℝ)), Rat.cast_one, Rat.cast_zero, Rat.cast_neg,
          ite_mul, one_mul, zero_mul, neg_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1 h2
        linarith
      simp only [hpt]
      rw [← Rat.cast_sum, ← Finset.sum_div, div_self]
      · simp
      · apply ne_of_gt
        exact Finset.sum_pos (fun c _ => hΦ.1 v hv c) ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  cases t with
  | zero => exact key _ _ hz
  | succ s => exact key _ _ hz

theorem term_le {q : ℕ} (x y : Fin q → ℝ) (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a) (ε : ℝ)
    (h : CompOT.Sinkhorn.hilbertMetric x y ≤ ε) (i j : Fin q) :
    x i * y j / (x j * y i) ≤ Real.exp ε := by
  have hpos : 0 < x i * y j / (x j * y i) := by
    have := hx i; have := hx j; have := hy i; have := hy j; positivity
  have hle : x i * y j / (x j * y i) ≤ ⨆ i, ⨆ j, x i * y j / (x j * y i) := by
    refine le_trans ?_ (le_ciSup (Set.finite_range _).bddAbove i)
    exact le_ciSup (f := fun j => x i * y j / (x j * y i)) (Set.finite_range _).bddAbove j
  rw [← Real.log_le_iff_le_exp hpos]
  exact (Real.log_le_log hpos hle).trans h

theorem close_of_hilbert {q : ℕ} (x y : Fin q → ℝ) (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a)
    (hsx : ∑ a, x a = 1) (hsy : ∑ a, y a = 1) (ε : ℝ)
    (h : CompOT.Sinkhorn.hilbertMetric x y ≤ ε) (a : Fin q) :
    Real.exp (-ε) * y a ≤ x a ∧ x a ≤ Real.exp ε * y a := by
  constructor
  · have hj : ∀ j, x j * y a ≤ Real.exp ε * (x a * y j) := by
      intro j
      have := term_le x y hx hy ε h j a
      have hd : 0 < x a * y j := mul_pos (hx a) (hy j)
      rw [div_le_iff₀ hd] at this; linarith
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
    rw [← Finset.sum_mul, hsx, ← Finset.mul_sum, ← Finset.mul_sum, hsy] at this
    have he := Real.exp_pos ε
    rw [Real.exp_neg]
    rw [inv_mul_le_iff₀ he]; linarith
  · have hj : ∀ j, x a * y j ≤ Real.exp ε * (x j * y a) := by
      intro j
      have := term_le x y hx hy ε h a j
      have hd : 0 < x j * y a := mul_pos (hx j) (hy a)
      rw [div_le_iff₀ hd] at this; linarith
    have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hj j)
    rw [← Finset.mul_sum, hsy, ← Finset.mul_sum, ← Finset.sum_mul, hsx] at this
    linarith


theorem depth_pow (ρ X : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hX : 0 < X) (R : ℕ)
    (hR : ⌈Real.log X / Real.log (1/ρ)⌉₊ ≤ R) : ρ ^ R ≤ 1 / X := by
  have hl : 0 < Real.log (1/ρ) := Real.log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  have h1 : Real.log X / Real.log (1/ρ) ≤ R := Nat.ceil_le.1 hR
  rw [div_le_iff₀ hl] at h1
  have h2 : Real.log (ρ ^ R) ≤ Real.log (1 / X) := by
    rw [Real.log_pow, one_div, Real.log_inv]
    rw [one_div, Real.log_inv] at h1
    linarith
  exact (Real.log_le_log_iff (pow_pos hρ0 R) (by positivity)).1 h2

theorem prec_pow (Y : ℝ) (hY : 0 < Y) (P : ℕ) (hP : ⌈Real.log Y / Real.log 2⌉₊ ≤ P) :
    Y ≤ 2 ^ P := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1 : Real.log Y / Real.log 2 ≤ P := Nat.ceil_le.1 hP
  rw [div_le_iff₀ hl] at h1
  have h2 : Real.log Y ≤ Real.log ((2:ℝ) ^ P) := by rw [Real.log_pow]; linarith
  exact (Real.log_le_log_iff hY (by positivity)).1 h2

theorem eps_arith (N : ℕ) (hN : 1 ≤ N) (K α D c : ℝ) (hK : 1 ≤ K) (hD : 1 ≤ D)
    (hc : 0 < c) (hDc : D*c < 1) (ε : ℝ) (hε : 0 < ε) (R P : ℕ)
    (hR : accuracyDepth N K α D c ε ≤ R) (hP : accuracyPrecision N K α D c ε ≤ P) :
    K*(N:ℝ)^α*D * (4*Real.artanh c*(D*c)^R + 2*roundingAccuracy P/(1-D*c)) ≤ ε := by
  set A := K*(N:ℝ)^α*D with hAdef
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hA : 0 < A := by
    have : 0 < (N:ℝ)^α := Real.rpow_pos_of_pos (by linarith) α
    positivity
  set Δ := 4 * Real.artanh c with hΔ
  have hΔ0 : 0 ≤ Δ := by have := Real.artanh_nonneg hc.le; rw [hΔ]; linarith
  set M := max 1 Δ with hM
  have hM1 : 1 ≤ M := le_max_left _ _
  have hΔM : Δ ≤ M := le_max_right _ _
  have hρ0 : 0 < D * c := by positivity
  have hX : 0 < 4 * K * (N:ℝ)^α * D * M / ε := by
    have : 0 < (N:ℝ)^α := Real.rpow_pos_of_pos (by linarith) α
    positivity
  have h1 := depth_pow (D*c) _ hρ0 hDc hX R (by unfold accuracyDepth at hR; exact hR)
  have hY : 0 < 32*K*(N:ℝ)^α*D/(ε*(1-D*c)) := by
    have : 0 < (N:ℝ)^α := Real.rpow_pos_of_pos (by linarith) α
    have : 0 < 1 - D*c := by linarith
    positivity
  have h2 := prec_pow _ hY P (le_trans (le_max_right _ _) (by unfold accuracyPrecision at hP; exact hP))
  have hξ : roundingAccuracy P = 4 / (2:ℝ)^P := by
    unfold roundingAccuracy
    rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  have t1 : A * (Δ * (D*c)^R) ≤ ε / 4 := by
    calc A * (Δ * (D*c)^R) ≤ A * (Δ * (1 / (4 * K * (N:ℝ)^α * D * M / ε))) := by
          gcongr
      _ = Δ * ε / (4 * M) := by rw [hAdef]; field_simp
      _ ≤ M * ε / (4 * M) := by gcongr
      _ = ε / 4 := by field_simp
  have t2 : A * (2 * roundingAccuracy P / (1 - D*c)) ≤ ε / 4 := by
    have hρ1 : 0 < 1 - D*c := by linarith
    have h2' : 4 / (2:ℝ)^P ≤ 4 / (32*K*(N:ℝ)^α*D/(ε*(1-D*c))) := by gcongr
    calc A * (2 * roundingAccuracy P / (1 - D*c))
        ≤ A * (2 * (4 / (32*K*(N:ℝ)^α*D/(ε*(1-D*c)))) / (1 - D*c)) := by
          rw [hξ]; gcongr
      _ = ε / 4 := by rw [hAdef]; field_simp; ring
  rw [mul_add]
  have : A * (Δ * (D*c)^R) = A * (4 * Real.artanh c * (D*c)^R) := by rw [hΔ]
  linarith

end C44

open MultiSpinCounting.Positive in
theorem solution {n q : ℕ} (hq : 3 ≤ q) (N : ℕ) (hN : 1 ≤ N)
    (K α D c : ℝ) (hK : 1 ≤ K) (hα : 0 ≤ α) (hD : 1 ≤ D)
    (hc : 0 < c) (hDc : D*c < 1) (Φ : Instance n q ℚ) (hΦ : IsPositive Φ)
    (hw : WalkBound Φ N K α D)
    (hcoeff : ∀ e ∈ edges Φ, cB ((realInstance Φ).interaction e.1 e.2) ≤ c)
    (v : Fin n) (hv : v ∈ Φ.active) (R P : ℕ) (hP : 3 ≤ P) :
    PolyWellDefined (polytope P R Φ v) ∧
    hilbertDiameter (polytope P R Φ v) ≤ K*(N:ℝ)^α*D *
      (4*Real.artanh c*(D*c)^R + 2*roundingAccuracy P/(1-D*c)) ∧
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∀ R' P' : ℕ,
      accuracyDepth N K α D c ε ≤ R' → accuracyPrecision N K α D c ε ≤ P' →
      ∀ z ∈ polytope P' R' Φ v, ∀ a : Fin q,
        Real.exp (-ε)*marginal (realInstance Φ) v a ≤ z a ∧
        z a ≤ Real.exp ε*marginal (realInstance Φ) v a) := by
  have hc1 : c < 1 := by nlinarith
  have hD0 : 0 < D := by linarith
  obtain ⟨hw1, hd1⟩ := C44.main_ind P c hq hP hc hc1 R Φ hΦ hcoeff v hv
  refine ⟨hw1, hd1.trans (C44.Bnd_le P c hc Φ N K α D hK hD hDc hw v hv R), ?_⟩
  intro ε hε hε1 R' P' hR' hP' z hz a
  have hP3 : 3 ≤ P' := le_trans (le_max_left _ _) (by unfold accuracyPrecision at hP'; exact hP')
  obtain ⟨hw2, hd2⟩ := C44.main_ind P' c hq hP3 hc hc1 R' Φ hΦ hcoeff v hv
  have hdiam := (hd2.trans (C44.Bnd_le P' c hc Φ N K α D hK hD hDc hw v hv R')).trans
    (C44.eps_arith N hN K α D c hK hD hc hDc ε hε R' P' hR' hP')
  obtain ⟨-, -, hμ⟩ := soundness hq Φ hΦ P' R' hP3 v hv
  obtain ⟨-, -, hpos, hbdd, -⟩ := hw2
  have hm : CompOT.Sinkhorn.hilbertMetric z (fun a => marginal (realInstance Φ) v a) ≤ ε :=
    (le_csSup hbdd ⟨z, hz, _, hμ, rfl⟩).trans hdiam
  have hq0 : 0 < q := by omega
  exact C44.close_of_hilbert z _ (hpos z hz) (hpos _ hμ)
    (C44.sum_eq_one Φ hΦ hq0 v hv P' R' z hz) (C44.sum_eq_one Φ hΦ hq0 v hv P' R' _ hμ) ε hm a
