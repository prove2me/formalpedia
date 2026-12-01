-- Prove2me | solution 2 for ConstRegretMatch.Upper.theorem_3_1_upper
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:44:56.857327+00:00
-- url     : https://prove2.me/submissions/97890cd5-8509-41bd-9099-1f25adecbf04

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving

open ConstRegretMatch.Upper

namespace CexLib

variable {n : ℕ}

lemma pos_of_rates (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; have := hlam.2; simp at this
  · exact h

lemma expect_mono (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (t : ℕ)
    (F G : (ℕ → Fin n) → ℝ) (h : ∀ ω, F ω ≤ G ω) : expect lam t F ≤ expect lam t G := by
  unfold expect
  split_ifs with hn
  · apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left (h _)
    exact Finset.prod_nonneg (fun s _ => (hlam.1 _).le)
  · exact le_refl _

lemma expect_add (lam : Fin n → ℝ) (t : ℕ) (F G : (ℕ → Fin n) → ℝ) :
    expect lam t (fun ω => F ω + G ω) = expect lam t F + expect lam t G := by
  unfold expect
  split_ifs
  · rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro w _; ring
  · simp

lemma expect_const_mul (lam : Fin n → ℝ) (t : ℕ) (c : ℝ) (F : (ℕ → Fin n) → ℝ) :
    expect lam t (fun ω => c * F ω) = c * expect lam t F := by
  unfold expect
  split_ifs
  · rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro w _; ring
  · simp

lemma extendPath_snoc (t : ℕ) (w : Fin t → Fin n) (a : Fin n) (i0 : Fin n) :
    extendPath (Fin.snoc (α := fun _ => Fin n) w a) i0 =
      Function.update (extendPath w i0) t a := by
  funext s
  unfold extendPath
  rcases lt_trichotomy s t with h | h | h
  · have h1 : s < t + 1 := by omega
    rw [dif_pos h1, Function.update_of_ne (by omega), dif_pos h]
    have : (⟨s, h1⟩ : Fin (t + 1)) = Fin.castSucc ⟨s, h⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · subst h
    rw [dif_pos (by omega), Function.update_self]
    have : (⟨s, by omega⟩ : Fin (s + 1)) = Fin.last s := rfl
    rw [this, Fin.snoc_last]
  · rw [dif_neg (by omega), Function.update_of_ne (by omega), dif_neg (by omega)]

lemma expect_succ_last (lam : Fin n → ℝ) (t : ℕ) (F : (ℕ → Fin n) → ℝ) :
    expect lam (t + 1) F =
      expect lam t (fun ω => ∑ a, lam a * F (Function.update ω t a)) := by
  unfold expect
  split_ifs with hn
  · rw [← (Fin.snocEquiv (fun _ => Fin n)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro w' _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fin.prod_univ_castSucc]
    have he : (Fin.snocEquiv fun _ => Fin n) (a, w') = Fin.snoc (α := fun _ => Fin n) w' a := rfl
    rw [he, extendPath_snoc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    ring
  · rfl

lemma expect_const (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (t : ℕ) (c : ℝ) :
    expect lam t (fun _ => c) = c := by
  induction t with
  | zero =>
    unfold expect
    rw [dif_pos (pos_of_rates lam hlam)]
    simp
  | succ t ih =>
    rw [expect_succ_last]
    have : (fun ω : ℕ → Fin n => ∑ a, lam a * c) = fun _ => c := by
      funext ω; rw [← Finset.sum_mul, hlam.2, one_mul]
    rw [this, ih]

/-- The score sum `∑_{s < t} ζ(ω_s)`. -/
def ssum (ζ : Fin n → ℝ) (t : ℕ) (ω : ℕ → Fin n) : ℝ := ∑ s ∈ Finset.range t, ζ (ω s)

lemma ssum_update (ζ : Fin n → ℝ) (t : ℕ) (ω : ℕ → Fin n) (a : Fin n) :
    ssum ζ (t + 1) (Function.update ω t a) = ssum ζ t ω + ζ a := by
  unfold ssum
  rw [Finset.sum_range_succ, Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro s hs
  rw [Function.update_of_ne (Finset.mem_range.mp hs).ne]

lemma mom1 (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (ζ : Fin n → ℝ) (t : ℕ) :
    expect lam t (ssum ζ t) = t * ∑ a, lam a * ζ a := by
  induction t with
  | zero =>
    have : ssum ζ 0 = fun _ => 0 := by funext ω; simp [ssum]
    rw [this, expect_const lam hlam]; simp
  | succ t ih =>
    rw [expect_succ_last]
    have : (fun ω : ℕ → Fin n => ∑ a, lam a * ssum ζ (t + 1) (Function.update ω t a)) =
        fun ω => ssum ζ t ω + ∑ a, lam a * ζ a := by
      funext ω
      simp_rw [ssum_update, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam.2, one_mul]
    rw [this, expect_add, ih, expect_const lam hlam]
    push_cast; ring

lemma mom2 (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (ζ : Fin n → ℝ)
    (h0 : ∑ a, lam a * ζ a = 0) (t : ℕ) :
    expect lam t (fun ω => ssum ζ t ω ^ 2) = t * ∑ a, lam a * ζ a ^ 2 := by
  induction t with
  | zero =>
    have : (fun ω => ssum ζ 0 ω ^ 2) = fun _ => 0 := by funext ω; simp [ssum]
    rw [this, expect_const lam hlam]; simp
  | succ t ih =>
    rw [expect_succ_last]
    have : (fun ω : ℕ → Fin n => ∑ a, lam a * ssum ζ (t + 1) (Function.update ω t a) ^ 2) =
        fun ω => ssum ζ t ω ^ 2 + (2 * ssum ζ t ω * ∑ a, lam a * ζ a + ∑ a, lam a * ζ a ^ 2) := by
      funext ω
      simp_rw [ssum_update]
      have e : ∀ a, lam a * (ssum ζ t ω + ζ a) ^ 2 =
          lam a * ssum ζ t ω ^ 2 + (2 * ssum ζ t ω * (lam a * ζ a) + lam a * ζ a ^ 2) := by
        intro a; ring
      simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul, hlam.2, one_mul, ← Finset.mul_sum]
    rw [this, expect_add, ih, h0]
    simp only [mul_zero, zero_add]
    rw [expect_const lam hlam]
    push_cast; ring

lemma mom4 (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (ζ : Fin n → ℝ)
    (h0 : ∑ a, lam a * ζ a = 0) (t : ℕ) :
    expect lam t (fun ω => ssum ζ t ω ^ 4) =
      3 * t * (t - 1) * (∑ a, lam a * ζ a ^ 2) ^ 2 + t * ∑ a, lam a * ζ a ^ 4 := by
  induction t with
  | zero =>
    have : (fun ω => ssum ζ 0 ω ^ 4) = fun _ => 0 := by funext ω; simp [ssum]
    rw [this, expect_const lam hlam]; simp
  | succ t ih =>
    rw [expect_succ_last]
    set v := ∑ a, lam a * ζ a ^ 2
    set m3 := ∑ a, lam a * ζ a ^ 3
    set m4 := ∑ a, lam a * ζ a ^ 4
    have : (fun ω : ℕ → Fin n => ∑ a, lam a * ssum ζ (t + 1) (Function.update ω t a) ^ 4) =
        fun ω => ssum ζ t ω ^ 4 + ((6 * v) * ssum ζ t ω ^ 2 + ((4 * m3) * ssum ζ t ω + m4)) := by
      funext ω
      simp_rw [ssum_update]
      have e : ∀ a, lam a * (ssum ζ t ω + ζ a) ^ 4 =
          lam a * ssum ζ t ω ^ 4 + (4 * ssum ζ t ω ^ 3 * (lam a * ζ a) +
            (6 * ssum ζ t ω ^ 2 * (lam a * ζ a ^ 2) +
              (4 * ssum ζ t ω * (lam a * ζ a ^ 3) + lam a * ζ a ^ 4))) := by
        intro a; ring
      simp_rw [e, Finset.sum_add_distrib, ← Finset.sum_mul, hlam.2, one_mul, ← Finset.mul_sum, h0]
      ring
    rw [this, expect_add, expect_add, expect_const_mul, mom2 lam hlam ζ h0, expect_add,
      expect_const_mul, mom1 lam hlam, h0, expect_const lam hlam, ih]
    push_cast; ring

end CexLib

open ConstRegretMatch.Upper

namespace CexLib

/-- Matches `m₀ = {0,2}` and `m₁ = {1,2,3}` on four agent types. -/
def cexA : Fin 2 → Finset (Fin 4) := ![{0, 2}, {1, 2, 3}]

def cexN : MatchingNetwork 4 2 where
  A := cexA
  two_le_card := by intro m; fin_cases m <;> decide
  covers := by
    intro i
    fin_cases i
    exacts [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]

def cexr : Fin 2 → ℝ := ![2, 1]

/-- Serve type `0` first, then type `1` with what is left of type `2`. -/
def cexSel (u : Fin 4 → ℕ) : Fin 2 → ℕ :=
  ![min (u 0) (u 2), min (min (u 1) (u 3)) (u 2 - min (u 0) (u 2))]

noncomputable def cexLam (β : ℝ) : Fin 4 → ℝ :=
  ![(1 - 2 * β) / 5, (1 - 2 * β) / 5, 2 * ((1 - 2 * β) / 5) + β, (1 - 2 * β) / 5 + β]

noncomputable def cexZ (β : ℝ) : Fin 2 → ℝ := ![(1 - 2 * β) / 5, (1 - 2 * β) / 5]

noncomputable def cexS (β : ℝ) : Fin 4 → ℝ := ![0, 0, β, β]

def cexθ : Fin 4 → ℝ := ![2, 1, 0, 0]

lemma inc00 : cexN.inc 0 0 = 1 := by decide
lemma inc01 : cexN.inc 0 1 = 0 := by decide
lemma inc10 : cexN.inc 1 0 = 0 := by decide
lemma inc11 : cexN.inc 1 1 = 1 := by decide
lemma inc20 : cexN.inc 2 0 = 1 := by decide
lemma inc21 : cexN.inc 2 1 = 1 := by decide
lemma inc30 : cexN.inc 3 0 = 0 := by decide
lemma inc31 : cexN.inc 3 1 = 1 := by decide

lemma M_eval (i : Fin 4) (m : Fin 2) : cexN.M i m = (cexN.inc i m : ℝ) := rfl

lemma feas_iff (u : Fin 4 → ℕ) (y : Fin 2 → ℕ) :
    StaticFeasible cexN u y ↔ y 0 ≤ u 0 ∧ y 1 ≤ u 1 ∧ y 0 + y 1 ≤ u 2 ∧ y 1 ≤ u 3 := by
  unfold StaticFeasible
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [Fin.sum_univ_two, inc00, inc01, inc10, inc11, inc20, inc21, inc30, inc31] at h0 h1 h2 h3
    omega
  · rintro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [Fin.sum_univ_two, MatchingNetwork.inc, cexN, cexA] <;> omega

lemma sel0 (u : Fin 4 → ℕ) : cexSel u 0 = min (u 0) (u 2) := rfl
lemma sel1 (u : Fin 4 → ℕ) : cexSel u 1 = min (min (u 1) (u 3)) (u 2 - min (u 0) (u 2)) := rfl

section params
variable (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 10)
include hβ hβ1
set_option linter.unusedSectionVars false

lemma alpha_pos : 0 < (1 - 2 * β) / 5 := by linarith

lemma Mplus_eq : Mplus (cexZ β) = Finset.univ := by
  ext m
  simp only [Mplus, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  fin_cases m <;> simp [cexZ] <;> linarith

lemma Mzero_eq : Mzero (cexZ β) = ∅ := by
  ext m
  simp only [Mzero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_not]
  fin_cases m <;> simp [cexZ] <;> linarith

lemma Qplus_eq : Qplus (cexS β) = {2, 3} := by
  ext j
  simp only [Qplus, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases j <;> simp [cexS, hβ]

lemma Qzero_eq : Qzero (cexS β) = {0, 1} := by
  ext j
  simp only [Qzero, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  fin_cases j <;> simp [cexS, hβ]

lemma rates : IsArrivalRates (cexLam β) := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> simp [cexLam] <;> linarith
  · simp [cexLam, Fin.sum_univ_four]; ring

lemma feasSPP_iff (z' : Fin 2 → ℝ) (s' : Fin 4 → ℝ) :
    SPPFeasible cexN (cexLam β) z' s' ↔
      (∀ m, 0 ≤ z' m) ∧ (∀ i, 0 ≤ s' i) ∧ z' 0 + s' 0 = (1 - 2 * β) / 5 ∧
        z' 1 + s' 1 = (1 - 2 * β) / 5 ∧ z' 0 + z' 1 + s' 2 = 2 * ((1 - 2 * β) / 5) + β ∧
        z' 1 + s' 3 = (1 - 2 * β) / 5 + β := by
  unfold SPPFeasible
  have e : ∀ i, ∑ m, cexN.M i m * z' m = (cexN.inc i 0 : ℝ) * z' 0 + (cexN.inc i 1 : ℝ) * z' 1 := by
    intro i; rw [Fin.sum_univ_two]; rfl
  simp only [e]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · have := h3 0; simp [cexLam, MatchingNetwork.inc, cexN, cexA] at this; linarith
    · have := h3 1; simp [cexLam, MatchingNetwork.inc, cexN, cexA] at this; linarith
    · have := h3 2; simp [cexLam, MatchingNetwork.inc, cexN, cexA] at this; linarith
    · have := h3 3; simp [cexLam, MatchingNetwork.inc, cexN, cexA] at this; linarith
  · rintro ⟨h1, h2, a, b, c, d⟩
    refine ⟨h1, h2, ?_⟩
    intro i; fin_cases i <;> simp [cexLam, MatchingNetwork.inc, cexN, cexA] <;> linarith

lemma gp : IsGP cexN cexr (cexLam β) (cexZ β) (cexS β) := by
  have hα := alpha_pos β hβ hβ1
  have hfeas : SPPFeasible cexN (cexLam β) (cexZ β) (cexS β) := by
    rw [feasSPP_iff β hβ hβ1]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m; fin_cases m <;> simp [cexZ] <;> linarith
    · intro i; fin_cases i <;> simp [cexS] <;> linarith
    all_goals simp [cexZ, cexS]; try ring
  have hopt : ∀ z' s', SPPFeasible cexN (cexLam β) z' s' →
      ∑ m, cexr m * z' m ≤ ∑ m, cexr m * cexZ β m := by
    intro z' s' h
    rw [feasSPP_iff β hβ hβ1] at h
    obtain ⟨h1, h2, a, b, c, d⟩ := h
    have := h2 0; have := h2 1
    simp [Fin.sum_univ_two, cexr, cexZ]
    linarith
  refine ⟨⟨hfeas, hopt⟩, ?_, ?_⟩
  · intro z' s' ⟨hf', ho'⟩
    have hge := ho' (cexZ β) (cexS β) hfeas
    rw [feasSPP_iff β hβ hβ1] at hf'
    obtain ⟨h1, h2, a, b, c, d⟩ := hf'
    have := h2 0; have := h2 1
    simp [Fin.sum_univ_two, cexr, cexZ] at hge
    have hz0 : z' 0 = (1 - 2 * β) / 5 := by linarith
    have hz1 : z' 1 = (1 - 2 * β) / 5 := by linarith
    refine ⟨?_, ?_⟩
    · funext m; fin_cases m <;> simp [cexZ] <;> linarith
    · funext i; fin_cases i <;> simp [cexS] <;> linarith
  · rw [Mplus_eq β hβ hβ1, Qplus_eq β hβ hβ1]; decide

lemma gap_eq : gpGap (cexZ β) (cexS β) = β := by
  have hα := alpha_pos β hβ hβ1
  have hmem : β ∈ gapValues (cexZ β) (cexS β) := by
    unfold gapValues
    rw [Finset.mem_union]; right
    rw [Finset.mem_image]
    exact ⟨2, by rw [Qplus_eq β hβ hβ1]; decide, rfl⟩
  unfold gpGap
  rw [dif_pos ⟨β, hmem⟩]
  apply le_antisymm (Finset.min'_le _ _ hmem)
  apply Finset.le_min'
  intro x hx
  unfold gapValues at hx
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
  rcases hx with ⟨m, _, rfl⟩ | ⟨j, hj, rfl⟩
  · fin_cases m <;> simp [cexZ] <;> linarith
  · rw [Qplus_eq β hβ hβ1] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [cexS]

lemma dual : IsSPPDual cexN cexr (cexZ β) (cexS β) cexθ := by
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [Qplus_eq β hβ hβ1] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [cexθ]
  · intro m _
    rw [Fin.sum_univ_four]
    fin_cases m <;> simp [M_eval, inc00, inc01, inc10, inc11, inc20, inc21, inc30, inc31, cexθ, cexr]

lemma resolving : IsResolvingSelection cexN cexr (Mzero (cexZ β)) cexSel := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · rw [feas_iff, sel0, sel1]; omega
  · intro m hm; rw [Mzero_eq β hβ hβ1] at hm; simp at hm
  · intro y hy _
    rw [feas_iff] at hy
    simp only [Fin.sum_univ_two, cexr, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h0 : 2 * y 0 + y 1 ≤ 2 * cexSel u 0 + cexSel u 1 := by rw [sel0, sel1]; omega
    have h' : ((2 * y 0 + y 1 : ℕ) : ℝ) ≤ ((2 * cexSel u 0 + cexSel u 1 : ℕ) : ℝ) := by
      exact_mod_cast h0
    push_cast at h'
    linarith

/-- `h*(u) ≥ u₁ - u₃` on the counterexample network. -/
lemma hstar_lb (u : Fin 4 → ℕ) :
    (u 1 : ℝ) - u 3 ≤ hstar cexN (cexZ β) (cexS β) cexθ u := by
  unfold hstar
  apply Finset.le_min'
  intro x hx
  rw [Finset.mem_insert, Finset.mem_image] at hx
  rw [Qzero_eq β hβ hβ1] at hx
  rcases hx with rfl | ⟨y, hy, rfl⟩
  · rw [Finset.sum_pair (by decide)]
    simp [cexθ]
    have := Nat.cast_nonneg (α := ℝ) (u 0); have := Nat.cast_nonneg (α := ℝ) (u 3)
    linarith
  · rw [Finset.mem_filter] at hy
    have hf := (feas_iff u y).mp hy.2.1
    rw [Finset.sum_pair (by decide)]
    simp only [Fin.sum_univ_two, M_eval, inc00, inc01, inc10, inc11, cexθ]
    simp
    have a0 : (y 0 : ℝ) ≤ u 0 := by exact_mod_cast hf.1
    have a3 : (y 1 : ℝ) ≤ u 3 := by exact_mod_cast hf.2.2.2
    linarith

end params

end CexLib

open ConstRegretMatch.Upper

namespace CexLib

variable {n d : ℕ}

/-! ### Splicing a block of arrivals (generic) -/

def splice (ω : ℕ → Fin n) (t : ℕ) {τ : ℕ} (w : Fin τ → Fin n) : ℕ → Fin n :=
  fun s => if s < t then ω s else if h : s - t < τ then w ⟨s - t, h⟩ else ω s

lemma extendPath_append (t τ : ℕ) (w1 : Fin t → Fin n) (w2 : Fin τ → Fin n) (i0 : Fin n) :
    extendPath (Fin.append w1 w2) i0 = splice (extendPath w1 i0) t w2 := by
  funext s
  simp only [extendPath, splice]
  by_cases h1 : s < t
  · rw [dif_pos (by omega), if_pos h1, dif_pos h1]
    have : (⟨s, by omega⟩ : Fin (t + τ)) = Fin.castAdd τ ⟨s, h1⟩ := rfl
    rw [this, Fin.append_left]
  · rw [if_neg h1]
    by_cases h2 : s < t + τ
    · rw [dif_pos h2, dif_pos (by omega)]
      have : (⟨s, h2⟩ : Fin (t + τ)) = Fin.natAdd t ⟨s - t, by omega⟩ := by
        ext; simp; omega
      rw [this, Fin.append_right]
    · rw [dif_neg h2, dif_neg (show ¬ (s - t < τ) by omega), dif_neg h1]

lemma expect_block (lam : Fin n → ℝ) (t τ : ℕ) (F : (ℕ → Fin n) → ℝ) :
    expect lam (t + τ) F =
      expect lam t (fun ω => ∑ w : Fin τ → Fin n, (∏ s, lam (w s)) * F (splice ω t w)) := by
  unfold expect
  split_ifs with hn
  · rw [← (Fin.appendEquiv t τ).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w2 _
    rw [Fin.prod_univ_add]
    have he : (Fin.appendEquiv t τ) (w1, w2) = Fin.append w1 w2 := rfl
    rw [he, extendPath_append]
    simp only [Fin.append_left, Fin.append_right]
    ring
  · rfl

lemma between_congr (ω ω' : ℕ → Fin n) (a b : ℕ) (h : ∀ s < b, ω s = ω' s) :
    arrivalsBetween ω a b = arrivalsBetween ω' a b := by
  funext i
  unfold arrivalsBetween
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_Ico] at hx
  rw [h x hx.2]

lemma epochQueue_congr (N : MatchingNetwork n d) (sel : (Fin n → ℕ) → Fin d → ℕ)
    (Qp : Finset (Fin n)) (τ : ℕ) : ∀ k (ω ω' : ℕ → Fin n), (∀ s < k * τ, ω s = ω' s) →
    epochQueue N sel Qp τ k ω = epochQueue N sel Qp τ k ω' := by
  intro k
  induction k with
  | zero => intro ω ω' _; rfl
  | succ k ih =>
    intro ω ω' h
    have h1 : ∀ s < k * τ, ω s = ω' s := fun s hs =>
      h s (lt_of_lt_of_le hs (Nat.mul_le_mul_right τ (Nat.le_succ k)))
    funext i
    simp only [epochQueue]
    rw [ih ω ω' h1, between_congr ω ω' _ _ h]

/-- The number of type-`i` arrivals in a block. -/
def bcount {τ : ℕ} (w : Fin τ → Fin n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun s => w s = i)).card

lemma between_splice (ω : ℕ → Fin n) (t τ : ℕ) (w : Fin τ → Fin n) (i : Fin n) :
    arrivalsBetween (splice ω t w) t (t + τ) i = bcount w i := by
  unfold arrivalsBetween bcount
  apply Finset.card_bij (fun s _ => (⟨s - t, by
      have := (Finset.mem_filter.mp ‹_›).1; rw [Finset.mem_Ico] at this; omega⟩ : Fin τ))
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨hs1, hs2⟩ := hs
    rw [Finset.mem_Ico] at hs1
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold splice at hs2
    rw [if_neg (by omega), dif_pos (by omega)] at hs2
    exact hs2
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_Ico] at ha hb
    simp only [Fin.mk.injEq] at hab
    omega
  · intro j hj
    refine ⟨t + j.1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Finset.mem_filter] at hj
      unfold splice
      rw [if_neg (by omega), dif_pos (by omega)]
      have : (⟨t + j.1 - t, by omega⟩ : Fin τ) = j := by ext; simp
      rw [this]; exact hj.2
    · ext; simp

lemma epochQueue_splice (N : MatchingNetwork n d) (sel : (Fin n → ℕ) → Fin d → ℕ)
    (Qp : Finset (Fin n)) (τ k : ℕ) (ω : ℕ → Fin n) (w : Fin τ → Fin n) :
    epochQueue N sel Qp τ (k + 1) (splice ω (k * τ) w) =
      fun i => postMatch N sel Qp (epochQueue N sel Qp τ k ω) i + bcount w i := by
  funext i
  simp only [epochQueue]
  rw [epochQueue_congr N sel Qp τ k (splice ω (k * τ) w) ω (fun s hs => by
    unfold splice; rw [if_pos hs])]
  congr 1
  rw [Nat.succ_mul, between_splice]

lemma bcount_eq (τ : ℕ) (w : Fin τ → Fin n) (i0 : Fin n) (i : Fin n) :
    bcount w i = arrivals (extendPath w i0) τ i := by
  unfold arrivals
  rw [← between_splice (extendPath w i0) 0 τ w i, zero_add,
    between_congr (splice (extendPath w i0) 0 w) (extendPath w i0) 0 τ
      (fun s hs => by simp [splice, extendPath, hs])]

lemma sum_weights (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (τ : ℕ) :
    ∑ w : Fin τ → Fin n, ∏ s, lam (w s) = 1 := by
  have := expect_const lam hlam τ 1
  unfold expect at this
  rw [dif_pos (pos_of_rates lam hlam)] at this
  simpa using this

lemma expect_block_g (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (τ : ℕ)
    (g : (Fin n → ℕ) → ℝ) :
    ∑ w : Fin τ → Fin n, (∏ s, lam (w s)) * g (bcount w) =
      expect lam τ (fun ω => g (fun i => arrivals ω τ i)) := by
  unfold expect
  rw [dif_pos (pos_of_rates lam hlam)]
  apply Finset.sum_congr rfl
  intro w _
  congr 2
  funext i
  exact bcount_eq τ w _ i

lemma ssum_eq (ζ : Fin n → ℝ) (t : ℕ) (ω : ℕ → Fin n) :
    ssum ζ t ω = ∑ i, ζ i * (arrivals ω t i : ℝ) := by
  unfold ssum arrivals arrivalsBetween
  rw [← Finset.range_eq_Ico, ← Finset.sum_fiberwise (Finset.range t) ω]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_congr rfl (fun s hs => by rw [(Finset.mem_filter.mp hs).2]), Finset.sum_const,
    nsmul_eq_mul, mul_comm]

end CexLib

open ConstRegretMatch.Upper

namespace CexLib

/-! ### Real-arithmetic facts -/

lemma min_lb (b0 b2 b3 : ℕ) : ((min b3 (b2 - b0) : ℕ) : ℝ) ≤
    ((b3 : ℝ) + b2 - b0) / 2 - |(b0 : ℝ) - b2 + b3| / 2 + max ((b0 : ℝ) - b2) 0 := by
  rcases le_or_gt b0 b2 with h | h
  · rw [Nat.cast_min, Nat.cast_sub h]
    rcases abs_cases ((b0 : ℝ) - b2 + b3) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
    rcases min_cases (b3 : ℝ) ((b2 : ℝ) - b0) with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
    rcases max_cases ((b0 : ℝ) - b2) 0 with ⟨hx, _⟩ | ⟨hx, _⟩ <;>
    linarith
  · have h0 : b2 - b0 = 0 := by omega
    rw [h0, Nat.min_zero, Nat.cast_zero]
    have hb : (b2 : ℝ) < b0 := by exact_mod_cast h
    have h3 : (0 : ℝ) ≤ b3 := Nat.cast_nonneg _
    rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
    linarith

lemma sq_le_abs_quart (x c : ℝ) (hc : 0 < c) : x ^ 2 ≤ c * |x| + x ^ 4 / c ^ 2 := by
  have hx := abs_nonneg x
  have e2 : x ^ 2 = |x| ^ 2 := (sq_abs x).symm
  have e4 : x ^ 4 = (|x| ^ 2) ^ 2 := by rw [← e2]; ring
  rcases le_or_gt |x| c with h | h
  · have : x ^ 2 ≤ c * |x| := by rw [e2]; nlinarith
    have : 0 ≤ x ^ 4 / c ^ 2 := by positivity
    linarith
  · have hc2 : c ^ 2 ≤ |x| ^ 2 := by nlinarith
    have : x ^ 2 ≤ x ^ 4 / c ^ 2 := by
      rw [le_div_iff₀ (by positivity), e4, e2]; nlinarith
    have : 0 ≤ c * |x| := by positivity
    linarith

lemma pos_part_le (x μ : ℝ) (hμ : 0 < μ) : max x 0 ≤ (x + μ) ^ 2 / (4 * μ) := by
  rw [le_div_iff₀ (by positivity)]
  rcases max_cases x 0 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> nlinarith [sq_nonneg (x - μ), sq_nonneg (x + μ)]

lemma ssum_add_const {n : ℕ} (ζ : Fin n → ℝ) (c : ℝ) (t : ℕ) (ω : ℕ → Fin n) :
    ssum (fun i => ζ i + c) t ω = ssum ζ t ω + t * c := by
  unfold ssum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma expect_neg_part {n : ℕ} (lam : Fin n → ℝ) (t : ℕ) (F G : (ℕ → Fin n) → ℝ) :
    expect lam t (fun ω => F ω - G ω) = expect lam t F - expect lam t G := by
  have : (fun ω => F ω - G ω) = fun ω => F ω + (-1) * G ω := by funext ω; ring
  rw [this, expect_add, expect_const_mul]; ring

/-! ### The counterexample dynamics -/

section dyn
variable (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 10)
include hβ hβ1
set_option linter.unusedSectionVars false

lemma post_eval (q : Fin 4 → ℕ) :
    postMatch cexN cexSel (Qplus (cexS β)) q 1 = q 1 - cexSel q 1 ∧
    postMatch cexN cexSel (Qplus (cexS β)) q 0 = q 0 - cexSel q 0 ∧
    postMatch cexN cexSel (Qplus (cexS β)) q 2 = 0 ∧
    postMatch cexN cexSel (Qplus (cexS β)) q 3 = 0 := by
  rw [Qplus_eq β hβ hβ1]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [postMatch, Fin.sum_univ_two, inc00, inc01, inc10, inc11]

/-- The post-match type-1 queue after epoch `k`. -/
noncomputable def P1 (τ k : ℕ) (ω : ℕ → Fin 4) : ℝ :=
  (postMatch cexN cexSel (Qplus (cexS β)) (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) 1 : ℝ)

def gfun (b : Fin 4 → ℕ) : ℝ := (b 1 : ℝ) - ((min (b 3) (b 2 - b 0) : ℕ) : ℝ)

omit hβ hβ1 in
lemma P1_nonneg (τ k : ℕ) (ω : ℕ → Fin 4) : 0 ≤ P1 β τ k ω := Nat.cast_nonneg _

lemma step (τ k : ℕ) (ω : ℕ → Fin 4) (w : Fin τ → Fin 4) :
    P1 β τ k ω + gfun (bcount w) ≤ P1 β τ (k + 1) (splice ω (k * τ) w) := by
  unfold P1 gfun
  obtain ⟨_, _, hp2, hp3⟩ := post_eval β hβ hβ1 (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω)
  rw [epochQueue_splice]
  rw [(post_eval β hβ hβ1 (fun i => postMatch cexN cexSel (Qplus (cexS β))
    (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) i + bcount w i)).1, sel1]
  rw [hp2, hp3, zero_add, zero_add]
  generalize postMatch cexN cexSel (Qplus (cexS β)) (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) = p
  have key : p 1 + bcount w 1 ≤ (p 1 + bcount w 1 - min (min (p 1 + bcount w 1) (bcount w 3))
      (bcount w 2 - min (p 0 + bcount w 0) (bcount w 2))) + min (bcount w 3) (bcount w 2 - bcount w 0) := by
    omega
  have key' : ((p 1 + bcount w 1 : ℕ) : ℝ) ≤ ((p 1 + bcount w 1 - min (min (p 1 + bcount w 1) (bcount w 3))
      (bcount w 2 - min (p 0 + bcount w 0) (bcount w 2)) : ℕ) : ℝ) +
        ((min (bcount w 3) (bcount w 2 - bcount w 0) : ℕ) : ℝ) := by
    exact_mod_cast key
  push_cast at key' ⊢
  linarith

/-- The drift of one epoch. -/
noncomputable def drift (τ : ℕ) : ℝ :=
  ∑ w : Fin τ → Fin 4, (∏ s, cexLam β (w s)) * gfun (bcount w)

lemma growth (τ : ℕ) : ∀ K : ℕ, K * drift β τ ≤ expect (cexLam β) (K * τ) (P1 β τ K) := by
  have hl := rates β hβ hβ1
  intro K
  induction K with
  | zero =>
    have : P1 β τ 0 = fun _ => 0 := by
      funext ω
      unfold P1
      rw [(post_eval β hβ hβ1 _).1]
      simp [epochQueue]
    rw [this, expect_const _ hl]; simp
  | succ K ih =>
    rw [Nat.succ_mul, expect_block]
    have e : expect (cexLam β) (K * τ) (P1 β τ K) + drift β τ =
        expect (cexLam β) (K * τ) (fun ω => ∑ w : Fin τ → Fin 4, (∏ s, cexLam β (w s)) *
          (P1 β τ K ω + gfun (bcount w))) := by
      have : (fun ω => ∑ w : Fin τ → Fin 4, (∏ s, cexLam β (w s)) *
          (P1 β τ K ω + gfun (bcount w))) = fun ω => P1 β τ K ω + drift β τ := by
        funext ω
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_weights _ hl, one_mul]
        rfl
      rw [this, expect_add, expect_const _ hl]
    have hm : expect (cexLam β) (K * τ) (fun ω => ∑ w : Fin τ → Fin 4, (∏ s, cexLam β (w s)) *
          (P1 β τ K ω + gfun (bcount w))) ≤
        expect (cexLam β) (K * τ) (fun ω => ∑ w : Fin τ → Fin 4, (∏ s, cexLam β (w s)) *
          P1 β τ (K + 1) (splice ω (K * τ) w)) := by
      apply expect_mono _ hl
      intro ω
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_left (step β hβ hβ1 τ K ω w)
      exact Finset.prod_nonneg (fun s _ => (hl.1 _).le)
    push_cast
    linarith

noncomputable def ζL : Fin 4 → ℝ := ![1 / 2, 1, -1 / 2, -1 / 2]
noncomputable def ζZ : Fin 4 → ℝ := ![1, 0, -1, 1]
noncomputable def ζW : Fin 4 → ℝ := ![1, 0, -1, 0]

omit hβ hβ1 in
lemma gfun_lb (ω : ℕ → Fin 4) (τ : ℕ) :
    ssum ζL τ ω + |ssum ζZ τ ω| / 2 - max (ssum ζW τ ω) 0 ≤ gfun (fun i => arrivals ω τ i) := by
  have h := min_lb (arrivals ω τ 0) (arrivals ω τ 2) (arrivals ω τ 3)
  have hL : ssum ζL τ ω = 1 / 2 * (arrivals ω τ 0 : ℝ) + arrivals ω τ 1 - 1 / 2 * (arrivals ω τ 2 : ℝ)
      - 1 / 2 * (arrivals ω τ 3 : ℝ) := by
    rw [ssum_eq, Fin.sum_univ_four]; simp [ζL]; ring
  have hZ : ssum ζZ τ ω = (arrivals ω τ 0 : ℝ) - arrivals ω τ 2 + arrivals ω τ 3 := by
    rw [ssum_eq, Fin.sum_univ_four]; simp [ζZ]; ring
  have hW : ssum ζW τ ω = (arrivals ω τ 0 : ℝ) - arrivals ω τ 2 := by
    rw [ssum_eq, Fin.sum_univ_four]; simp [ζW]; ring
  rw [hL, hZ, hW]
  unfold gfun
  linarith

lemma sumL : ∑ a, cexLam β a * ζL a = -β := by
  simp [Fin.sum_univ_four, cexLam, ζL]; ring

lemma sumZ : ∑ a, cexLam β a * ζZ a = 0 := by
  simp [Fin.sum_univ_four, cexLam, ζZ]; ring

lemma sumZ2 : ∑ a, cexLam β a * ζZ a ^ 2 = (4 + 2 * β) / 5 := by
  simp [Fin.sum_univ_four, cexLam, ζZ]; ring

lemma sumZ4 : ∑ a, cexLam β a * ζZ a ^ 4 = (4 + 2 * β) / 5 := by
  simp [Fin.sum_univ_four, cexLam, ζZ]; ring

lemma sumW' : ∑ a, cexLam β a * (ζW a + ((1 - 2 * β) / 5 + β)) = 0 := by
  simp [Fin.sum_univ_four, cexLam, ζW]; ring

lemma sumW'2 : ∑ a, cexLam β a * (ζW a + ((1 - 2 * β) / 5 + β)) ^ 2 =
    3 * ((1 - 2 * β) / 5) + β - ((1 - 2 * β) / 5 + β) ^ 2 := by
  simp [Fin.sum_univ_four, cexLam, ζW]; ring

lemma E_absZ (τ : ℕ) (c : ℝ) (hc : 0 < c) :
    τ * ((4 + 2 * β) / 5) ≤ c * expect (cexLam β) τ (fun ω => |ssum ζZ τ ω|) +
      (3 * τ * (τ - 1) * ((4 + 2 * β) / 5) ^ 2 + τ * ((4 + 2 * β) / 5)) / c ^ 2 := by
  have hl := rates β hβ hβ1
  have h2 := mom2 _ hl ζZ (sumZ β hβ hβ1) τ
  have h4 := mom4 _ hl ζZ (sumZ β hβ hβ1) τ
  rw [sumZ2 β hβ hβ1] at h2 h4
  rw [sumZ4 β hβ hβ1] at h4
  have hm := expect_mono _ hl τ _ _ (fun ω => sq_le_abs_quart (ssum ζZ τ ω) c hc)
  have e : (fun ω => c * |ssum ζZ τ ω| + ssum ζZ τ ω ^ 4 / c ^ 2) =
      fun ω => c * |ssum ζZ τ ω| + (1 / c ^ 2) * ssum ζZ τ ω ^ 4 := by funext ω; ring
  rw [e, expect_add, expect_const_mul, expect_const_mul, h4, h2] at hm
  have : 1 / c ^ 2 * (3 * τ * (τ - 1) * ((4 + 2 * β) / 5) ^ 2 + τ * ((4 + 2 * β) / 5)) =
      (3 * τ * (τ - 1) * ((4 + 2 * β) / 5) ^ 2 + τ * ((4 + 2 * β) / 5)) / c ^ 2 := by ring
  linarith

lemma E_posW (τ : ℕ) (hτ : 1 ≤ τ) :
    expect (cexLam β) τ (fun ω => max (ssum ζW τ ω) 0) ≤ 3 / 4 := by
  have hl := rates β hβ hβ1
  have hα := alpha_pos β hβ hβ1
  set μ := (τ : ℝ) * ((1 - 2 * β) / 5 + β) with hμ
  have hτr : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  have hμ0 : 0 < μ := by rw [hμ]; nlinarith
  have hm := expect_mono _ hl τ _ _ (fun ω => pos_part_le (ssum ζW τ ω) μ hμ0)
  have e : (fun ω => (ssum ζW τ ω + μ) ^ 2 / (4 * μ)) =
      fun ω => (1 / (4 * μ)) * ssum (fun i => ζW i + ((1 - 2 * β) / 5 + β)) τ ω ^ 2 := by
    funext ω; rw [ssum_add_const]; ring
  rw [e, expect_const_mul, mom2 _ hl _ (sumW' β hβ hβ1), sumW'2 β hβ hβ1] at hm
  refine hm.trans ?_
  rw [hμ]
  have hv : 3 * ((1 - 2 * β) / 5) + β - ((1 - 2 * β) / 5 + β) ^ 2 ≤ 3 * ((1 - 2 * β) / 5 + β) := by
    nlinarith
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  nlinarith

lemma drift_eq (τ : ℕ) :
    drift β τ = expect (cexLam β) τ (fun ω => gfun (fun i => arrivals ω τ i)) := by
  unfold drift
  exact expect_block_g _ (rates β hβ hβ1) τ gfun

lemma drift_lb (τ : ℕ) (hτ : 1 ≤ τ) (c : ℝ) (hc : 0 < c) :
    -(τ * β) + (τ * ((4 + 2 * β) / 5) -
      (3 * τ * (τ - 1) * ((4 + 2 * β) / 5) ^ 2 + τ * ((4 + 2 * β) / 5)) / c ^ 2) / (2 * c) - 3 / 4
      ≤ drift β τ := by
  have hl := rates β hβ hβ1
  rw [drift_eq β hβ hβ1]
  have hm := expect_mono _ hl τ _ _ (fun ω => gfun_lb ω τ)
  have e : (fun ω => ssum ζL τ ω + |ssum ζZ τ ω| / 2 - max (ssum ζW τ ω) 0) =
      fun ω => ssum ζL τ ω + ((1 / 2) * |ssum ζZ τ ω| + (-1) * max (ssum ζW τ ω) 0) := by
    funext ω; ring
  rw [e, expect_add, expect_add, expect_const_mul, expect_const_mul, mom1 _ hl, sumL β hβ hβ1] at hm
  have hZ := E_absZ β hβ hβ1 τ c hc
  have hW := E_posW β hβ hβ1 τ hτ
  set EZ := expect (cexLam β) τ (fun ω => |ssum ζZ τ ω|)
  have hEZ : (τ * ((4 + 2 * β) / 5) -
      (3 * τ * (τ - 1) * ((4 + 2 * β) / 5) ^ 2 + τ * ((4 + 2 * β) / 5)) / c ^ 2) / (2 * c) ≤ EZ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith

end dyn

end CexLib

open ConstRegretMatch.Upper

namespace CexLib

lemma drift_ge_one (κ : ℝ) (hκ : 0 < κ) (m : ℕ) (hm : 16 * κ + 30 ≤ (m : ℝ)) :
    1 ≤ drift (κ / (m : ℝ) ^ 2) (m ^ 2) := by
  have hM : (0 : ℝ) < m := by linarith
  set M : ℝ := (m : ℝ) with hMdef
  set β := κ / M ^ 2 with hβdef
  have hβ : 0 < β := by positivity
  have hM2 : 30 * M ≤ M ^ 2 := by nlinarith
  have hβ1 : β ≤ 1 / 10 := by
    rw [hβdef, div_le_iff₀ (by positivity)]; nlinarith
  have hτ : 1 ≤ m ^ 2 := by
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by rw [← hMdef]; linarith
    have : 1 ≤ m := by exact_mod_cast h1
    exact Nat.one_le_pow _ _ this
  have h := drift_lb β hβ hβ1 (m ^ 2) hτ (2 * M) (by positivity)
  push_cast at h
  rw [← hMdef] at h
  set v := (4 + 2 * β) / 5 with hv
  have hv1 : 4 / 5 ≤ v := by rw [hv]; linarith
  have hv2 : v ≤ 21 / 25 := by rw [hv]; linarith
  have hMβ : M ^ 2 * β = κ := by rw [hβdef]; field_simp
  have e : -(M ^ 2 * β) + (M ^ 2 * v - (3 * M ^ 2 * (M ^ 2 - 1) * v ^ 2 + M ^ 2 * v) / (2 * M) ^ 2) /
      (2 * (2 * M)) - 3 / 4 =
      -κ + (4 * M ^ 2 * v - 3 * (M ^ 2 - 1) * v ^ 2 - v) / (16 * M) - 3 / 4 := by
    rw [hMβ]; field_simp; ring
  rw [e] at h
  have hq : κ + 7 / 4 ≤ (4 * M ^ 2 * v - 3 * (M ^ 2 - 1) * v ^ 2 - v) / (16 * M) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : 6 / 5 ≤ 4 * v - 3 * v ^ 2 := by nlinarith
    have h2 : 0 ≤ 3 * v ^ 2 - v := by nlinarith
    have h3 : M * (16 * κ + 28) ≤ 6 / 5 * M ^ 2 := by nlinarith
    have h4 : 6 / 5 * M ^ 2 ≤ M ^ 2 * (4 * v - 3 * v ^ 2) := by nlinarith
    nlinarith
  linarith

lemma Q3_le (β : ℝ) (τ K : ℕ) (ω : ℕ → Fin 4) (hβ : 0 < β) (hβ1 : β ≤ 1 / 10) :
    epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω 3 ≤ τ := by
  simp only [epochQueue]
  rw [(post_eval β hβ hβ1 _).2.2.2, zero_add]
  unfold arrivalsBetween
  calc _ ≤ (Finset.Ico (K * τ) ((K + 1) * τ)).card := Finset.card_filter_le _ _
    _ = τ := by rw [Nat.card_Ico, Nat.succ_mul]; omega

lemma hstar_ge_P1 (β : ℝ) (τ K : ℕ) (ω : ℕ → Fin 4) (hβ : 0 < β) (hβ1 : β ≤ 1 / 10) :
    P1 β τ (K + 1) ω - τ ≤
      hstar cexN (cexZ β) (cexS β) cexθ (epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω) := by
  refine le_trans ?_ (hstar_lb β hβ hβ1 _)
  unfold P1
  rw [(post_eval β hβ hβ1 _).1]
  have h3 := Q3_le β τ K ω hβ hβ1
  have h3' : ((epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω 3 : ℕ) : ℝ) ≤ τ := by
    exact_mod_cast h3
  have h1 : ((epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω 1 -
      cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω) 1 : ℕ) : ℝ) ≤
      ((epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le _ _
  linarith

end CexLib

open CexLib in
theorem appD_neg : ¬ (∀ {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ), IsMatchValues r →
    ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (lam : Fin n → ℝ), IsArrivalRates lam →
      ∀ (z : Fin d → ℝ) (s : Fin n → ℝ), IsGP N r lam z s →
      ∀ sel : (Fin n → ℕ) → Fin d → ℕ, IsResolvingSelection N r (Mzero z) sel →
      ∀ θ : Fin n → ℝ, IsSPPDual N r z s θ →
      ∀ k : ℕ, 1 ≤ k →
        expect lam (k * ⌈κ / gpGap z s⌉₊)
            (fun ω => hstar N z s θ (epochQueue N sel (Qplus s) ⌈κ / gpGap z s⌉₊ k ω))
          ≤ C / gpGap z s) := by
  intro h
  have hr : IsMatchValues cexr := by intro m; fin_cases m <;> simp [cexr]
  obtain ⟨κ, hκ, C, hC, hall⟩ := h cexN cexr hr
  set m : ℕ := ⌈16 * κ⌉₊ + 30 with hmdef
  have hm : 16 * κ + 30 ≤ (m : ℝ) := by
    rw [hmdef]; push_cast; linarith [Nat.le_ceil (16 * κ)]
  have hM : (0 : ℝ) < m := by linarith
  set β : ℝ := κ / (m : ℝ) ^ 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 10 := by
    rw [hβdef, div_le_iff₀ (by positivity)]; nlinarith
  have hgap := gap_eq β hβ hβ1
  have hceil : ⌈κ / gpGap (cexZ β) (cexS β)⌉₊ = m ^ 2 := by
    rw [hgap, hβdef]
    have : κ / (κ / (m : ℝ) ^ 2) = ((m ^ 2 : ℕ) : ℝ) := by push_cast; field_simp
    rw [this, Nat.ceil_natCast]
  set K : ℕ := m ^ 2 + ⌈C / β⌉₊ + 1 with hK
  have hall' := hall (cexLam β) (rates β hβ hβ1) (cexZ β) (cexS β) (gp β hβ hβ1) cexSel
    (resolving β hβ hβ1) cexθ (dual β hβ hβ1) K (by omega)
  rw [hceil, hgap] at hall'
  -- lower bound
  have hl := rates β hβ hβ1
  have hd := drift_ge_one κ hκ m hm
  have hg := growth β hβ hβ1 (m ^ 2) K
  have hK1 : K = (m ^ 2 + ⌈C / β⌉₊) + 1 := rfl
  have hlow : expect (cexLam β) (K * m ^ 2) (P1 β (m ^ 2) K) - ((m ^ 2 : ℕ) : ℝ) ≤
      expect (cexLam β) (K * m ^ 2) (fun ω => hstar cexN (cexZ β) (cexS β) cexθ
        (epochQueue cexN cexSel (Qplus (cexS β)) (m ^ 2) K ω)) := by
    rw [← expect_const (cexLam β) hl (K * m ^ 2) ((m ^ 2 : ℕ) : ℝ), ← expect_neg_part]
    apply expect_mono _ hl
    intro ω
    rw [hK1]
    exact hstar_ge_P1 β (m ^ 2) (m ^ 2 + ⌈C / β⌉₊) ω hβ hβ1
  have hKr : (K : ℝ) = (m : ℝ) ^ 2 + (⌈C / β⌉₊ : ℝ) + 1 := by rw [hK]; push_cast; ring
  have hc := Nat.le_ceil (C / β)
  have hKd : (K : ℝ) ≤ K * drift β (m ^ 2) := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  push_cast at hlow
  linarith

open ConstRegretMatch.Upper

namespace CexLib

lemma arrivals_split {n : ℕ} (ω : ℕ → Fin n) (a b : ℕ) (hab : a ≤ b) (i : Fin n) :
    arrivals ω b i = arrivals ω a i + arrivalsBetween ω a b i := by
  unfold arrivals arrivalsBetween
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.filter_union, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab]
  · exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive 0 a b)

lemma natsub_cast_le (a b : ℕ) : ((a - b : ℕ) : ℝ) ≤ max ((a : ℝ) - b) 0 := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h]; simp
  · rw [Nat.cast_sub h]; exact le_max_left _ _

lemma E_pos_generic {n : ℕ} (lam : Fin n → ℝ) (hlam : IsArrivalRates lam) (ζ : Fin n → ℝ)
    (μ0 : ℝ) (hμ0 : 0 < μ0) (hmean : ∑ a, lam a * ζ a = -μ0) (t : ℕ) (ht : 1 ≤ t) :
    expect lam t (fun ω => max (ssum ζ t ω) 0) ≤
      (∑ a, lam a * (ζ a + μ0) ^ 2) / (4 * μ0) := by
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht
  set μ := (t : ℝ) * μ0 with hμ
  have hμpos : 0 < μ := by rw [hμ]; nlinarith
  have hc : ∑ a, lam a * (ζ a + μ0) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hlam.2, hmean]; ring
  have hm := expect_mono _ hlam t _ _ (fun ω => pos_part_le (ssum ζ t ω) μ hμpos)
  have e : (fun ω => (ssum ζ t ω + μ) ^ 2 / (4 * μ)) =
      fun ω => (1 / (4 * μ)) * ssum (fun i => ζ i + μ0) t ω ^ 2 := by
    funext ω; rw [ssum_add_const]; ring
  rw [e, expect_const_mul, mom2 _ hlam _ hc] at hm
  refine hm.trans (le_of_eq ?_)
  rw [hμ]; field_simp

section main
variable (β : ℝ) (hβ : 0 < β) (hβ1 : β ≤ 1 / 10)
include hβ hβ1
set_option linter.unusedSectionVars false

/-- Bookkeeping of the matches performed in epochs `1, …, K`. -/
lemma val_id (τ : ℕ) : ∀ (K : ℕ) (ω : ℕ → Fin 4),
    2 * (∑ k ∈ Finset.Icc 1 K, cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) 0) +
      (∑ k ∈ Finset.Icc 1 K, cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) 1) +
      2 * postMatch cexN cexSel (Qplus (cexS β)) (epochQueue cexN cexSel (Qplus (cexS β)) τ K ω) 0 +
      postMatch cexN cexSel (Qplus (cexS β)) (epochQueue cexN cexSel (Qplus (cexS β)) τ K ω) 1 =
      2 * arrivals ω (K * τ) 0 + arrivals ω (K * τ) 1 := by
  intro K
  induction K with
  | zero =>
    intro ω
    obtain ⟨h1, h0, _, _⟩ := post_eval β hβ hβ1 (epochQueue cexN cexSel (Qplus (cexS β)) τ 0 ω)
    rw [h1, h0]
    simp [epochQueue, arrivals, arrivalsBetween]
  | succ K ih =>
    intro ω
    have hK := ih ω
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    obtain ⟨h1, h0, _, _⟩ := post_eval β hβ hβ1 (epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω)
    rw [h1, h0, sel0, sel1]
    have hQ : epochQueue cexN cexSel (Qplus (cexS β)) τ (K + 1) ω = fun i =>
        postMatch cexN cexSel (Qplus (cexS β)) (epochQueue cexN cexSel (Qplus (cexS β)) τ K ω) i +
          arrivalsBetween ω (K * τ) ((K + 1) * τ) i := rfl
    rw [hQ, arrivals_split ω (K * τ) ((K + 1) * τ) (Nat.mul_le_mul_right τ (Nat.le_succ K)) 0,
      arrivals_split ω (K * τ) ((K + 1) * τ) (Nat.mul_le_mul_right τ (Nat.le_succ K)) 1]
    simp only
    omega

lemma staticOpt_ge (u : Fin 4 → ℕ) :
    2 * ((cexSel u 0 : ℕ) : ℝ) + ((cexSel u 1 : ℕ) : ℝ) ≤ staticOpt cexN cexr u := by
  have hf : StaticFeasible cexN u (cexSel u) := by rw [feas_iff, sel0, sel1]; omega
  have hval : ∑ m, cexr m * ((cexSel u m : ℕ) : ℝ) =
      2 * ((cexSel u 0 : ℕ) : ℝ) + ((cexSel u 1 : ℕ) : ℝ) := by
    simp [Fin.sum_univ_two, cexr]
  rw [← hval]
  unfold staticOpt
  apply Finset.le_max'
  apply Finset.mem_insert_of_mem
  rw [Finset.mem_image]
  refine ⟨cexSel u, ?_, rfl⟩
  rw [Finset.mem_filter]
  refine ⟨?_, hf⟩
  rw [Fintype.mem_piFinset]
  intro m
  rw [Finset.mem_range]
  have h0 : cexSel u 0 ≤ u 0 := by rw [sel0]; omega
  have h1 : cexSel u 1 ≤ u 1 := by rw [sel1]; omega
  have hs : u 0 + u 1 ≤ ∑ i, u i := by rw [Fin.sum_univ_four]; omega
  fin_cases m <;> simp <;> omega

noncomputable def ζ13 : Fin 4 → ℝ := ![0, 1, 0, -1]
noncomputable def ζ012 : Fin 4 → ℝ := ![1, 1, -1, 0]

lemma loss_lb (u : Fin 4 → ℕ) (t : ℕ) (ω : ℕ → Fin 4) (hu : u = fun i => arrivals ω t i) :
    2 * (u 0 : ℝ) + u 1 - (2 * ((cexSel u 0 : ℕ) : ℝ) + ((cexSel u 1 : ℕ) : ℝ)) ≤
      2 * max (ssum ζW t ω) 0 + max (ssum ζ13 t ω) 0 + max (ssum ζ012 t ω) 0 := by
  have hW : ssum ζW t ω = (u 0 : ℝ) - u 2 := by
    rw [ssum_eq, Fin.sum_univ_four, hu]; simp [ζW]; ring
  have h13 : ssum ζ13 t ω = (u 1 : ℝ) - u 3 := by
    rw [ssum_eq, Fin.sum_univ_four, hu]; simp [ζ13]; ring
  have h012 : ssum ζ012 t ω = (u 0 : ℝ) + u 1 - u 2 := by
    rw [ssum_eq, Fin.sum_univ_four, hu]; simp [ζ012]; ring
  rw [hW, h13, h012]
  have key : 2 * u 0 + u 1 ≤ 2 * cexSel u 0 + cexSel u 1 + 2 * (u 0 - u 2) + (u 1 - u 3) +
      (u 0 + u 1 - u 2) := by rw [sel0, sel1]; omega
  have key' : ((2 * u 0 + u 1 : ℕ) : ℝ) ≤ ((2 * cexSel u 0 + cexSel u 1 + 2 * (u 0 - u 2) +
      (u 1 - u 3) + (u 0 + u 1 - u 2) : ℕ) : ℝ) := by exact_mod_cast key
  have a := natsub_cast_le (u 0) (u 2)
  have b := natsub_cast_le (u 1) (u 3)
  have c := natsub_cast_le (u 0 + u 1) (u 2)
  push_cast at key' c
  linarith

lemma meanW : ∑ a, cexLam β a * ζW a = -((1 - 2 * β) / 5 + β) := by
  simp [Fin.sum_univ_four, cexLam, ζW] <;> ring
lemma mean13 : ∑ a, cexLam β a * ζ13 a = -β := by
  simp [Fin.sum_univ_four, cexLam, ζ13] <;> ring
lemma mean012 : ∑ a, cexLam β a * ζ012 a = -β := by
  simp [Fin.sum_univ_four, cexLam, ζ012] <;> ring

lemma EW (t : ℕ) (ht : 1 ≤ t) : expect (cexLam β) t (fun ω => max (ssum ζW t ω) 0) ≤ 3 / 4 := by
  have hα := alpha_pos β hβ hβ1
  refine (E_pos_generic _ (rates β hβ hβ1) ζW _ (by linarith) (meanW β hβ hβ1) t ht).trans ?_
  have : ∑ a, cexLam β a * (ζW a + ((1 - 2 * β) / 5 + β)) ^ 2 ≤ 3 * ((1 - 2 * β) / 5 + β) := by
    rw [sumW'2 β hβ hβ1]; nlinarith
  rw [div_le_iff₀ (by linarith)]; linarith

lemma E13 (t : ℕ) (ht : 1 ≤ t) :
    expect (cexLam β) t (fun ω => max (ssum ζ13 t ω) 0) ≤ 1 / (4 * β) := by
  refine (E_pos_generic _ (rates β hβ hβ1) ζ13 β hβ (mean13 β hβ hβ1) t ht).trans ?_
  have : ∑ a, cexLam β a * (ζ13 a + β) ^ 2 ≤ 1 := by
    simp [Fin.sum_univ_four, cexLam, ζ13]; nlinarith
  exact div_le_div_of_nonneg_right this (by positivity)

lemma E012 (t : ℕ) (ht : 1 ≤ t) :
    expect (cexLam β) t (fun ω => max (ssum ζ012 t ω) 0) ≤ 1 / (4 * β) := by
  refine (E_pos_generic _ (rates β hβ hβ1) ζ012 β hβ (mean012 β hβ hβ1) t ht).trans ?_
  have : ∑ a, cexLam β a * (ζ012 a + β) ^ 2 ≤ 1 := by
    simp [Fin.sum_univ_four, cexLam, ζ012]; nlinarith
  exact div_le_div_of_nonneg_right this (by positivity)

/-- Pathwise: hindsight minus policy value at `t = Kτ`. -/
lemma regret_path (τ K : ℕ) (hτ : 0 < τ) (ω : ℕ → Fin 4) :
    P1 β τ K ω - (2 * max (ssum ζW (K * τ) ω) 0 + max (ssum ζ13 (K * τ) ω) 0 +
        max (ssum ζ012 (K * τ) ω) 0) ≤
      staticOpt cexN cexr (arrivals ω (K * τ)) -
        ∑ m, cexr m * (resolvingPolicy cexN cexSel (Qplus (cexS β)) τ (K * τ) ω m : ℝ) := by
  have hdiv : K * τ / τ = K := Nat.mul_div_cancel K hτ
  have hD : ∀ m, resolvingPolicy cexN cexSel (Qplus (cexS β)) τ (K * τ) ω m =
      ∑ k ∈ Finset.Icc 1 K, cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) m := by
    intro m; unfold resolvingPolicy; rw [hdiv]
  have hv := val_id β hβ hβ1 τ K ω
  have hv' : ((2 * (∑ k ∈ Finset.Icc 1 K, cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) 0) +
      (∑ k ∈ Finset.Icc 1 K, cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) 1) +
      2 * postMatch cexN cexSel (Qplus (cexS β)) (epochQueue cexN cexSel (Qplus (cexS β)) τ K ω) 0 +
      postMatch cexN cexSel (Qplus (cexS β)) (epochQueue cexN cexSel (Qplus (cexS β)) τ K ω) 1 : ℕ) : ℝ)
      = ((2 * arrivals ω (K * τ) 0 + arrivals ω (K * τ) 1 : ℕ) : ℝ) := by rw [hv]
  push_cast at hv'
  have hsum : ∑ m, cexr m * (resolvingPolicy cexN cexSel (Qplus (cexS β)) τ (K * τ) ω m : ℝ) =
      2 * ((∑ k ∈ Finset.Icc 1 K, cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) 0 : ℕ) : ℝ) +
      ((∑ k ∈ Finset.Icc 1 K, cexSel (epochQueue cexN cexSel (Qplus (cexS β)) τ k ω) 1 : ℕ) : ℝ) := by
    rw [Fin.sum_univ_two, hD, hD]; simp [cexr]
  push_cast at hsum
  rw [hsum]
  have hs := staticOpt_ge β hβ hβ1 (arrivals ω (K * τ))
  have hl := loss_lb β hβ hβ1 (arrivals ω (K * τ)) (K * τ) ω rfl
  have hp0 : (0 : ℝ) ≤ (postMatch cexN cexSel (Qplus (cexS β))
      (epochQueue cexN cexSel (Qplus (cexS β)) τ K ω) 0 : ℕ) := Nat.cast_nonneg _
  unfold P1
  linarith

end main

end CexLib

open ConstRegretMatch.Upper

open CexLib in
theorem solution : ¬ (∀ {n d : ℕ} (N : MatchingNetwork n d) (r : Fin d → ℝ), IsMatchValues r →
    ∃ κ : ℝ, 0 < κ ∧ ∃ Γ : ℝ, 0 < Γ ∧
      ∀ (lam : Fin n → ℝ), IsArrivalRates lam →
      ∀ (z : Fin d → ℝ) (s : Fin n → ℝ), IsGP N r lam z s →
      ∀ sel : (Fin n → ℕ) → Fin d → ℕ, IsResolvingSelection N r (Mzero z) sel →
        IsAdmissible N (resolvingPolicy N sel (Qplus s) ⌈κ / gpGap z s⌉₊) ∧
        ∀ t : ℕ, 1 ≤ t →
          Rstar N lam r t - valueOf lam r (resolvingPolicy N sel (Qplus s) ⌈κ / gpGap z s⌉₊) t
            ≤ Γ / gpGap z s) := by
  intro h
  have hr : IsMatchValues cexr := by intro m; fin_cases m <;> simp [cexr]
  obtain ⟨κ, hκ, Γ, hΓ, hall⟩ := h cexN cexr hr
  set m : ℕ := ⌈16 * κ⌉₊ + 30 with hmdef
  have hm : 16 * κ + 30 ≤ (m : ℝ) := by
    rw [hmdef]; push_cast; linarith [Nat.le_ceil (16 * κ)]
  have hM : (0 : ℝ) < m := by linarith
  set β : ℝ := κ / (m : ℝ) ^ 2 with hβdef
  have hβ : 0 < β := by positivity
  have hβ1 : β ≤ 1 / 10 := by
    rw [hβdef, div_le_iff₀ (by positivity)]; nlinarith
  have hgap := gap_eq β hβ hβ1
  have hceil : ⌈κ / gpGap (cexZ β) (cexS β)⌉₊ = m ^ 2 := by
    rw [hgap, hβdef]
    have : κ / (κ / (m : ℝ) ^ 2) = ((m ^ 2 : ℕ) : ℝ) := by push_cast; field_simp
    rw [this, Nat.ceil_natCast]
  have hm1 : 1 ≤ m := by omega
  have hτ : 0 < m ^ 2 := by positivity
  set K : ℕ := ⌈(Γ + 1) / β⌉₊ + 2 with hK
  have ht : 1 ≤ K * m ^ 2 := by
    have : 1 ≤ K := by omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by positivity))
  have hreg := (hall (cexLam β) (rates β hβ hβ1) (cexZ β) (cexS β) (gp β hβ hβ1) cexSel
    (resolving β hβ hβ1)).2 (K * m ^ 2) ht
  rw [hceil, hgap] at hreg
  have hl := rates β hβ hβ1
  unfold Rstar valueOf at hreg
  rw [← expect_neg_part] at hreg
  have hmono := expect_mono _ hl (K * m ^ 2) _ _ (regret_path β hβ hβ1 (m ^ 2) K hτ)
  have e : (fun ω => P1 β (m ^ 2) K ω - (2 * max (ssum ζW (K * m ^ 2) ω) 0 +
      max (ssum ζ13 (K * m ^ 2) ω) 0 + max (ssum ζ012 (K * m ^ 2) ω) 0)) =
      fun ω => P1 β (m ^ 2) K ω + ((-2) * max (ssum ζW (K * m ^ 2) ω) 0 +
        ((-1) * max (ssum ζ13 (K * m ^ 2) ω) 0 + (-1) * max (ssum ζ012 (K * m ^ 2) ω) 0)) := by
    funext ω; ring
  rw [e, expect_add, expect_add, expect_add, expect_const_mul, expect_const_mul,
    expect_const_mul] at hmono
  have hW := EW β hβ hβ1 (K * m ^ 2) ht
  have h13 := E13 β hβ hβ1 (K * m ^ 2) ht
  have h012 := E012 β hβ hβ1 (K * m ^ 2) ht
  have hg := growth β hβ hβ1 (m ^ 2) K
  have hd := drift_ge_one κ hκ m hm
  have hKd : (K : ℝ) ≤ K * drift β (m ^ 2) := by
    have : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith
  have hKr : (K : ℝ) = (⌈(Γ + 1) / β⌉₊ : ℝ) + 2 := by rw [hK]; push_cast; ring
  have hc := Nat.le_ceil ((Γ + 1) / β)
  have hq : (Γ + 1) / β = Γ / β + 1 / (4 * β) + 1 / (4 * β) + 1 / (2 * β) := by
    field_simp; ring
  have hpos : 0 < 1 / (2 * β) := by positivity
  linarith
