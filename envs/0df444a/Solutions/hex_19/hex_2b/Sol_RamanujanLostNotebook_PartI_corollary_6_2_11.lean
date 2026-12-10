-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.corollary_6_2_11
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:33:03.082164+00:00
-- url     : https://prove2.me/submissions/58942f98-8dc6-49a2-adf5-7ba43ef1ef52

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_41.hex_bd.Def_RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_6_2_11`

Title: Special continued fraction 11.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Corollary 6.2.11, p. 156, eq. (6.2.43).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology

noncomputable section

private abbrev c611P (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n

private abbrev c611L (q : ℂ) (n : ℕ) : ℂ :=
  RogersFineReciprocalEndpoint.leftTerm q (-q) q 0 n

private def c611S (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), c611L q j

private lemma c611_P_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    c611P q n ≠ 0 :=
  finiteQPoch_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq n

private lemma c611_factor_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    1 + q ^ (n + 1) ≠ 0 := by
  have h : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  intro hz
  have he : q ^ (n + 1) = -1 := by linear_combination hz
  rw [he] at h
  simpa using h

private lemma c611_P_zero (q : ℂ) : c611P q 0 = 1 :=
  Upstream.finiteQPoch_zero (-q) q

private lemma c611_P_succ (q : ℂ) (n : ℕ) :
    c611P q (n + 1) = c611P q n * (1 + q ^ (n + 1)) := by
  rw [show c611P q (n + 1) = c611P q n * (1 - (-q) * q^n) from
    Upstream.finiteQPoch_succ (-q) q n, pow_succ]
  ring

private lemma c611_L_zero (q : ℂ) : c611L q 0 = 1 := by
  simp [RogersFineReciprocalEndpoint.leftTerm, Entry_1_6_1.affinePochhammer,
    Upstream.finiteQPoch_zero]

private lemma c611_L_step (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 + q ^ (n + 1)) * c611L q (n + 1) =
      -(q ^ (n + 1)) * c611L q n := by
  change (1 + q ^ (n + 1)) *
      (Entry_1_6_1.affinePochhammer 0 q q (n + 1) * (c611P q (n + 1))⁻¹) =
    -(q ^ (n + 1)) *
      (Entry_1_6_1.affinePochhammer 0 q q n * (c611P q n)⁻¹)
  rw [Entry_1_6_1.affinePochhammer_succ, c611_P_succ,
    show (0 : ℂ) - q * q^n = -(q^(n+1)) by rw [pow_succ]; ring]
  field_simp [c611_P_ne q hq n, c611_factor_ne q hq n] <;> ring

private lemma c611_S_zero (q : ℂ) : c611S q 0 = 1 := by
  simp [c611S, c611_L_zero]

private lemma c611_S_succ (q : ℂ) (n : ℕ) :
    c611S q (n + 1) = c611S q n + c611L q (n + 1) := by
  unfold c611S
  rw [Finset.sum_range_succ]

private lemma c611_S_step (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (1 + q^(n+2))*c611S q (n+2) =
      c611S q (n+1) + q^(n+2)*c611S q n := by
  have h := c611_L_step q hq (n+1)
  change (1 + q^(n+2))*c611L q (n+2) =
    -(q^(n+2))*c611L q (n+1) at h
  calc
    _ = (1 + q^(n+2))*(c611S q (n+1) + c611L q (n+2)) := by
      rw [c611_S_succ q (n+1)]
    _ = c611S q (n+1) + q^(n+2)*(c611S q (n+1)-c611L q (n+1)) := by
      linear_combination h
    _ = _ := by rw [c611_S_succ q n]; ring

private lemma c611_u_fac (q : ℂ) (n : ℕ) :
    q^(n+1) + q^(2*(n+1)-1) = q^(n+1)*(1+q^n) := by
  rw [show 2*(n+1)-1=(n+1)+n by omega, pow_add]
  ring

-- A_n = 2 P_n and B_n = P_n S_n, including both entries in the state.
private lemma c611_state (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ch6Continuants (fun k => q^k + q^(2*k-1))
      (fun k => if k=0 then 2 else 1) (n+1) =
    ((2*c611P q n, 2*c611P q (n+1)),
      (c611P q n*c611S q n, c611P q (n+1)*c611S q (n+1))) := by
  induction n with
  | zero =>
    have h := c611_L_step q hq 0
    rw [c611_L_zero] at h
    have hb : c611P q 1*c611S q 1 = 1 := by
      change c611P q (0+1)*c611S q (0+1) = 1
      rw [c611_P_succ q 0, c611_P_zero, c611_S_succ q 0, c611_S_zero]
      norm_num only [Nat.zero_add, pow_one, one_mul] at h ⊢
      linear_combination h
    have ha : c611P q 1 = 1+q := by
      simpa [c611_P_zero] using c611_P_succ q 0
    change ((2, 1*2+(q^1+q^(2*1-1))*1), (1, 1*1+(q^1+q^(2*1-1))*0)) =
      ((2*c611P q 0, 2*c611P q 1),
        (c611P q 0*c611S q 0, c611P q 1*c611S q 1))
    rw [hb, ha, c611_P_zero, c611_S_zero]
    norm_num <;> ring
  | succ n ih =>
    have ha : 2*c611P q (n+1) +
        (q^(n+2)+q^(2*(n+2)-1))*(2*c611P q n) =
        2*c611P q (n+2) := by
      rw [c611_u_fac q (n+1), c611_P_succ q (n+1), c611_P_succ q n]
      ring
    have hb : c611P q (n+1)*c611S q (n+1) +
        (q^(n+2)+q^(2*(n+2)-1))*(c611P q n*c611S q n) =
        c611P q (n+2)*c611S q (n+2) := by
      rw [c611_u_fac q (n+1)]
      calc
        _ = c611P q (n+1)*(c611S q (n+1)+q^(n+2)*c611S q n) := by
          rw [c611_P_succ q n]
          ring
        _ = c611P q (n+1)*((1+q^(n+2))*c611S q (n+2)) := by
          rw [c611_S_step q hq n]
        _ = _ := by rw [c611_P_succ q (n+1)]; ring
    change ch6Continuants (fun k => q^k+q^(2*k-1))
      (fun k => if k=0 then 2 else 1) ((n+1)+1) =
      ((2*c611P q (n+1),2*c611P q (n+2)),
        (c611P q (n+1)*c611S q (n+1),c611P q (n+2)*c611S q (n+2)))
    rw [ch6Continuants, ih]
    simp only [if_neg (by omega : (n+1)+1 ≠ 0), one_mul]
    rw [ha,hb]

private lemma c611_exact (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (ch6Continuants (fun k => q^k+q^(2*k-1))
      (fun k => if k=0 then 2 else 1) n).1.2 = 2*c611P q n ∧
    (ch6Continuants (fun k => q^k+q^(2*k-1))
      (fun k => if k=0 then 2 else 1) n).2.2 = c611P q n*c611S q n := by
  cases n with
  | zero => simp [ch6Continuants, c611_P_zero, c611_S_zero]
  | succ n => rw [c611_state q hq n]; exact ⟨rfl,rfl⟩

private lemma c611_L_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (c611L q) := by
  have hinf := qPochhammerInfinity_ne_zero_of_finiteQPoch (-q) q hq
    (c611_P_ne q hq)
  obtain ⟨C,hC⟩ := Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (-q) q hq hinf
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  apply ((summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left C).of_norm_bounded
  intro n
  change ‖Entry_1_6_1.affinePochhammer 0 q q n * (c611P q n)⁻¹‖ ≤ C * ‖q‖^n
  have h := RogersFineReciprocalEndpoint.norm_affinePochhammer_le 0 q q hq n
  simp only [norm_zero,zero_add] at h
  rw [norm_mul]
  calc
    _ ≤ ‖q‖^n * C := mul_le_mul h (hC n) (norm_nonneg _) (pow_nonneg (norm_nonneg q) _)
    _ = _ := by ring

-- Specialized Rogers--Fine endpoint: the second affine product cancels
-- the nonzero finite denominator.
private lemma c611_affine (q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (-q) (q*q) q n = (-q)^n*c611P q n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer, c611_P_zero]
  | succ n ih =>
    rw [Entry_1_6_1.affinePochhammer_succ, ih,
      c611_P_succ, pow_succ (-q)]
    rw [show -q-q*q*q^n = (-q)*(1+q^(n+1)) by rw [pow_succ]; ring]
    ring

private lemma c611_zeroPoch (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch 0 q n = 1 := by
  induction n with
  | zero => exact Upstream.finiteQPoch_zero 0 q
  | succ n ih => rw [Upstream.finiteQPoch_succ, ih]; simp

private def c611E (n : ℕ) : ℕ :=
  n + Entry_1_6_1.backwardTriangular n + n + n*(n-1)

private def c611F (n : ℕ) : ℕ :=
  c611E n + (2*n+1)

private lemma c611_back_two (n : ℕ) :
    2*Entry_1_6_1.backwardTriangular n = n*(n-1) := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := RNotesQseries.two_mul_triangular n
  have hc : n*(n+1) = n*(n-1)+2*n := by
    cases n with
    | zero => norm_num
    | succ n => simp [Nat.succ_eq_add_one] <;> ring
  omega

private lemma c611_back_succ (n : ℕ) :
    Entry_1_6_1.backwardTriangular (n+1) =
      Entry_1_6_1.backwardTriangular n+n := by
  have ha := Entry_1_6_1.backwardTriangular_add n
  have hb := Entry_1_6_1.backwardTriangular_add (n+1)
  have hc := RNotesQseries.triangular_succ n
  change RNotesQseries.triangular (n+1) =
    RNotesQseries.triangular n+(n+1) at hc
  omega

private lemma c611_F_eq (n : ℕ) :
    c611F n = (n+1)*(3*(n+1)-1)/2 := by
  have ha := c611_back_two n
  have hb : (n+1)*(3*(n+1)-1) = 3*(n*(n-1))+8*n+2 := by
    rw [show 3*(n+1)-1=3*n+2 by omega]
    cases n with
    | zero => norm_num
    | succ n => simp [Nat.succ_eq_add_one] <;> ring
  unfold c611F c611E
  omega

private lemma c611_E_shift (n : ℕ) :
    c611E (n+1) = c611F n+(n+1) := by
  have h : (n+1)*((n+1)-1) = n*(n-1)+2*n := by
    cases n with
    | zero => norm_num
    | succ n => simp [Nat.succ_eq_add_one] <;> ring
  unfold c611F c611E
  rw [c611_back_succ, h]
  omega

private lemma c611_R_term (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RogersFineReciprocalEndpoint.rightTerm q (-q) q 0 n =
      q^(c611E n) - q^(c611F n) := by
  have hneg : (-q)^n = (-1:ℂ)^n*q^n := by
    rw [← mul_pow]; congr 1; ring
  have hsign : (-1:ℂ)^n*(-1:ℂ)^n = 1 := by rw [← mul_pow]; norm_num
  unfold RogersFineReciprocalEndpoint.rightTerm
  rw [c611_affine, Entry_1_6_1.affinePochhammer_zero,
    zero_mul, c611_zeroPoch, inv_one, mul_one]
  change (-1:ℂ)^n*q^n*q^(Entry_1_6_1.backwardTriangular n) *
      ((-q)^n*c611P q n)*q^(n*(n-1))*(1-q*q^(2*n))*
      (c611P q n)⁻¹ = _
  calc
    _ = ((-1:ℂ)^n*(-1:ℂ)^n) *
        (q^n*q^(Entry_1_6_1.backwardTriangular n)*q^n*q^(n*(n-1))) *
        (1-q*q^(2*n))*(c611P q n*(c611P q n)⁻¹) := by rw [hneg]; ring
    _ = q^(c611E n)*(1-q^(2*n+1)) := by
      rw [hsign, mul_inv_cancel₀ (c611_P_ne q hq n), one_mul, mul_one]
      rw [show q*q^(2*n)=q^(2*n+1) by rw [pow_succ]; ring]
      simp only [c611E, pow_add]
    _ = _ := by rw [c611F, pow_add]; ring

private lemma c611_pow_summable (q : ℂ) (hq : ‖q‖ < 1)
    (e : ℕ → ℕ) (he : ∀ n, n ≤ e n) :
    Summable (fun n : ℕ => q^(e n)) := by
  apply (summable_geometric_of_lt_one (norm_nonneg q) hq).of_norm_bounded
  intro n
  rw [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)

private lemma c611_series (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^((n+1)*(3*(n+1)-1)/2)*(1-q^(n+1))) ∧
    (∑' n : ℕ, c611L q n) =
      1 - ∑' n : ℕ, q^((n+1)*(3*(n+1)-1)/2)*(1-q^(n+1)) := by
  let A : ℕ → ℂ := fun n => q^(c611E n)
  let B : ℕ → ℂ := fun n => q^(c611F n)
  have hA : Summable A := c611_pow_summable q hq c611E (by intro n; unfold c611E; omega)
  have hB : Summable B := c611_pow_summable q hq c611F (by intro n; unfold c611F c611E; omega)
  have hAs : Summable (fun n : ℕ => A (n+1)) := (summable_nat_add_iff 1).2 hA
  have heq : (fun n : ℕ => q^((n+1)*(3*(n+1)-1)/2)*(1-q^(n+1))) =
      (fun n : ℕ => B n - A (n+1)) := by
    funext n
    dsimp only [A,B]
    rw [← c611_F_eq n, c611_E_shift, pow_add]
    ring
  constructor
  · rw [heq]
    exact hB.sub hAs
  · rw [heq, hB.tsum_sub hAs]
    have hA0 : A 0 = 1 := by norm_num [A,c611E,Entry_1_6_1.backwardTriangular]
    have hsplit := hA.tsum_eq_zero_add
    rw [hA0] at hsplit
    have hRF : (∑' n : ℕ, c611L q n) = (∑' n : ℕ, A n) - ∑' n : ℕ, B n := by
      by_cases hz : q=0
      · subst q
        have hL0 : (∑' n : ℕ, c611L 0 n) = 1 := by
          rw [tsum_eq_single 0]
          · exact c611_L_zero 0
          · intro n hn
            change Entry_1_6_1.affinePochhammer 0 0 0 n * (c611P 0 n)⁻¹ = 0
            rw [Entry_1_6_1.affinePochhammer_zero]
            simp [zero_pow hn]
        have hA' : (∑' n : ℕ, A n) = 1 := by
          rw [tsum_eq_single 0]
          · exact hA0
          · intro n hn
            change (0:ℂ)^(c611E n)=0
            apply zero_pow
            unfold c611E
            omega
        have hB' : (∑' n : ℕ, B n) = 0 := by
          have hzero (n : ℕ) : B n=0 := by
            change (0:ℂ)^(c611F n)=0
            apply zero_pow
            unfold c611F
            omega
          simp [hzero]
        rw [hL0,hA',hB',sub_zero]
      · have h := RogersFineReciprocalEndpoint.endpointIdentity q (-q) q hq hz hq
          (c611_P_ne q hq)
        change (∑' n : ℕ, c611L q n) =
          ∑' n : ℕ, RogersFineReciprocalEndpoint.rightTerm q (-q) q 0 n at h
        calc
          _ = ∑' n : ℕ, RogersFineReciprocalEndpoint.rightTerm q (-q) q 0 n := h
          _ = ∑' n : ℕ, (A n-B n) := tsum_congr (c611_R_term q hq)
          _ = _ := hA.tsum_sub hB
    rw [hRF, hsplit]
    ring

end

end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open RNotes RNotes.PartII.Chapter01
open Filter
open scoped BigOperators Topology
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q ^ ((n + 1) * (3 * (n + 1) - 1) / 2) * (1 - q ^ (n + 1))) ∧
    ch6HasCF true 2 ((fun n => q ^ n + q ^ (2 * n - 1))) (fun n => if n = 0 then 2 else 1)
      (1 - ∑' k : ℕ, q ^ ((k + 1) * (3 * (k + 1) - 1) / 2) * (1 - q ^ (k + 1))) := by
  have hs := c611_series q hq
  refine ⟨hs.1, ?_⟩
  unfold ch6HasCF
  simp only [if_true]
  constructor
  · exact Eventually.of_forall (fun n => by
      rw [(c611_exact q hq n).1]
      exact mul_ne_zero (by norm_num) (c611_P_ne q hq n))
  · have hlim : Tendsto (c611S q) atTop (nhds (∑' n : ℕ, c611L q n)) := by
      change Tendsto (fun n : ℕ => ∑ i ∈ Finset.range (n + 1), c611L q i)
        atTop (nhds (∑' n : ℕ, c611L q n))
      simpa only [Function.comp_def] using
        ((c611_L_summable q hq).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    rw [← hs.2]
    apply hlim.congr'
    exact Eventually.of_forall fun n => by
      change c611S q n = 2 *
        ((ch6Continuants (fun k => q^k+q^(2*k-1))
          (fun k => if k=0 then 2 else 1) n).2.2 /
         (ch6Continuants (fun k => q^k+q^(2*k-1))
          (fun k => if k=0 then 2 else 1) n).1.2)
      rw [(c611_exact q hq n).1,(c611_exact q hq n).2]
      field_simp [c611_P_ne q hq n] <;> ring
