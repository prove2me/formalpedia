-- Prove2me | Definitions.hex_7b.hex_03.Def_RNotes_PartI_Chapter12_Entry_12_2_1
-- name    : RNotes_PartI_Chapter12_Entry_12_2_1
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:54:10.555114+00:00
-- url     : https://prove2.me/theorems/7b034c8e-a8b3-5cce-af2d-3d4389e14ab1
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_2_1
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_2_1` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 40 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_2_1 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.2.1 (lost notebook p. 1)

Printed page 264, one-based PDF page 267, display (12.2.6).

Verbatim: *For `c ≠ 0`,*
```text
 (q;q^2)_∞/(q^2;q^2)_∞ · ∑_{n=-∞}^{∞} q^{2n^2+n}/(1+c q^{2n})
   = ∑_{n=0}^{∞} (-1)^n (q;q^2)_n q^{n^2} / ((-c;q^2)_{n+1} (-q^2/c;q^2)_n).
```
Implicit hypotheses made explicit: `|q| < 1`, `q ≠ 0` (negative powers
`q^{2n}` on the left), and `-c` avoids the orbit `{q^{2k} : k ∈ ℤ}` so that no
denominator on either side vanishes (at such `c` both sides are undefined).

Numerical check (mpmath, 40 digits, 3 complex points `(q,c)`): residuals
`< 1e-40`.  Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_2_1

open RNotes RNotes.PartI.Chapter12.PF

/-- Domain of (12.2.6). -/
def Domain (q c : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ c ≠ 0 ∧ ∀ k : ℤ, c ≠ -(q ^ (2 * k))


open Filter Topology
open scoped BigOperators
open RNotes.Foundation.FiniteWatson
open RNotes.Foundation.BaileyUnitPair
open RNotes.Foundation.FiniteBaileyTransform
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open RNotes.PartII.Chapter01.Entry_1_4_3
open RNotes.PartII.Chapter01.Entry_1_7_3

private theorem hammer_eq (Q : ℂ) (n : ℕ) :
    Upstream.finiteQPochhammer Q n = poch Q Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change RNotesQseries.qPochhammer Q (n + 1) =
      Upstream.finiteQPoch Q Q (n + 1)
    rw [RNotesQseries.qPochhammer_succ, Upstream.finiteQPoch_succ,
      show RNotesQseries.qPochhammer Q n =
        Upstream.finiteQPoch Q Q n from ih, pow_succ']

private theorem choose_two_succ_1221 (n : ℕ) :
    Nat.choose (n + 1) 2 = Nat.choose n 2 + n := by
  rw [show 2 = Nat.succ 1 by rfl, Nat.choose_succ_succ]
  simp [Nat.choose_one_right, Nat.add_comm]

private theorem choose_add_tri (n : ℕ) :
    Nat.choose n 2 + n = RNotesQseries.triangular n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_two_succ_1221, RNotesQseries.triangular_succ]
    omega

private theorem two_tri (n : ℕ) :
    2 * (Nat.choose n 2 + n) = n ^ 2 + n := by
  rw [choose_add_tri, RNotesQseries.two_mul_triangular]
  ring

private theorem base_zpow (q : ℂ) (m : ℕ) (k : ℤ) :
    (q ^ m) ^ k = q ^ ((m : ℤ) * k) := by
  rw [zpow_mul, zpow_natCast]

private theorem inv_factor_ne (Q z : ℂ) (hz : z ≠ 0)
    (hn : ∀ n : ℕ, Q ^ n - z ≠ 0) (n : ℕ) :
    1 - z⁻¹ * Q ^ n ≠ 0 := by
  intro h
  apply hn n
  field_simp [hz] at h
  linear_combination -h

private theorem prefixes (Q z : ℂ) (hz : z ≠ 0)
    (hp : ∀ n : ℕ, 1 - z * Q ^ n ≠ 0)
    (hn : ∀ n : ℕ, Q ^ n - z ≠ 0) :
    (∀ n, poch z Q n ≠ 0) ∧ (∀ n, poch z⁻¹ Q n ≠ 0) ∧
    (∀ n, poch (Q * z⁻¹) Q n ≠ 0) ∧
    (∀ n, poch (Q * z) Q n ≠ 0) := by
  have hZ : ∀ n, poch z Q n ≠ 0 := by
    intro n
    apply finiteQPoch_ne_zero_of_factors
    intro j
    exact hp j
  have hI : ∀ n, poch z⁻¹ Q n ≠ 0 := by
    intro n
    apply finiteQPoch_ne_zero_of_factors
    intro j
    exact inv_factor_ne Q z hz hn j
  exact ⟨hZ, hI,
    fun n => by simpa only [mul_comm z⁻¹ Q] using
      finiteQPoch_shift_ne_zero z⁻¹ Q hI n,
    fun n => by simpa only [mul_comm z Q] using
      finiteQPoch_shift_ne_zero z Q hZ n⟩

/-- Continued one-step Bailey seed, not the twice-transformed Watson sum. -/
private noncomputable def seedAlpha (a Q z : ℂ) (k : ℕ) : ℂ :=
  (poch z Q k * poch z⁻¹ Q k * (a * Q) ^ k /
    (poch (a * Q * z⁻¹) Q k * poch (a * Q * z) Q k)) *
  (vwpContinuation a Q k * (-1 : ℂ) ^ k * Q ^ Nat.choose k 2 /
    poch Q Q k)

private noncomputable def seedBeta (a Q z : ℂ) (n : ℕ) : ℂ :=
  poch (a * Q) Q n /
    (poch (a * Q * z⁻¹) Q n * poch (a * Q * z) Q n * poch Q Q n)

private noncomputable def seedTerm (a Q z : ℂ) (N k : ℕ) : ℂ :=
  seedAlpha a Q z k / (poch Q Q (N - k) * poch (a * Q) Q (N + k))

private noncomputable def seedSum (a Q z : ℂ) (N : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (N + 1), seedTerm a Q z N k

private theorem seedAlpha_eq (a Q z : ℂ) (hz : z ≠ 0)
    (ha : 1 - a ≠ 0) (k : ℕ) :
    seedAlpha a Q z k = watsonSeedAlpha a Q z z⁻¹ k := by
  unfold seedAlpha watsonSeedAlpha
  change _ =
    (poch z Q k * poch z⁻¹ Q k * (a * Q / (z * z⁻¹)) ^ k /
      (poch (a * Q / z) Q k * poch (a * Q / z⁻¹) Q k)) *
    classicalUnitAlpha a Q k
  rw [vwpContinuation_eq_standard a Q ha k, classicalUnitAlpha]
  simp only [mul_inv_cancel₀ hz, div_one, div_eq_mul_inv, inv_inv, mul_inv]
  ring

private theorem seed_generic (a Q z : ℂ) (hz : z ≠ 0) (N : ℕ)
    (hu : UnitPairRegular a Q N) (ht : TransformRegular a Q z z⁻¹ N) :
    seedBeta a Q z N = seedSum a Q z N := by
  have h : watsonSeedBeta a Q z z⁻¹ N =
      Upstream.Bailey.Beta a Q (watsonSeedAlpha a Q z z⁻¹) N :=
    watsonSeedPairUpTo a Q z z⁻¹ N hu ht N le_rfl
  rw [Upstream.Bailey.beta_eq_sum] at h
  calc
    _ = watsonSeedBeta a Q z z⁻¹ N := by
      unfold seedBeta watsonSeedBeta
      rw [hammer_eq]
      simp only [mul_inv_cancel₀ hz, div_eq_mul_inv, inv_inv, inv_one, mul_one]
    _ = _ := h
    _ = _ := by
      unfold seedSum
      apply Finset.sum_congr rfl
      intro k hk
      change watsonSeedAlpha a Q z z⁻¹ k /
        (Upstream.finiteQPochhammer Q (N - k) *
          poch (a * Q) Q (N + k)) = seedTerm a Q z N k
      rw [← seedAlpha_eq a Q z hz hu.1 k, hammer_eq, seedTerm]

private theorem continuous_poch_parameter_1221 (Q : ℂ) (n : ℕ) :
    Continuous (fun x : ℂ => poch x Q n) := by
  change Continuous (fun x : ℂ => Upstream.finiteQPoch x Q n)
  exact RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter Q n

attribute [fun_prop] continuous_poch_parameter_1221

private theorem continuousAt_seedTerm_parameter_1221
    (Q z : ℂ) (N k : ℕ)
    (hA : poch (Q * z⁻¹) Q k ≠ 0)
    (hB : poch (Q * z) Q k ≠ 0)
    (hE : ∀ n : ℕ, poch Q Q n ≠ 0) :
    ContinuousAt (fun x : ℂ => seedTerm x Q z N k) 1 := by
  have hargA : Continuous (fun x : ℂ => x * Q * z⁻¹) := by fun_prop
  have hargB : Continuous (fun x : ℂ => x * Q * z) := by fun_prop
  have hargX : Continuous (fun x : ℂ => x * Q) := by fun_prop
  have hpa : Continuous (fun x : ℂ => poch (x * Q * z⁻¹) Q k) :=
    (continuous_poch_parameter_1221 Q k).comp hargA
  have hpb : Continuous (fun x : ℂ => poch (x * Q * z) Q k) :=
    (continuous_poch_parameter_1221 Q k).comp hargB
  have hpx : Continuous (fun x : ℂ => poch (x * Q) Q (N + k)) :=
    (continuous_poch_parameter_1221 Q (N + k)).comp hargX
  have hV : ContinuousAt (fun x : ℂ => vwpContinuation x Q k) 1 :=
    (continuous_vwpContinuation Q k).continuousAt
  have hnum : ContinuousAt
      (fun x : ℂ => poch z Q k * poch z⁻¹ Q k * (x * Q) ^ k) 1 := by
    fun_prop
  have hden : ContinuousAt
      (fun x : ℂ => poch (x * Q * z⁻¹) Q k *
        poch (x * Q * z) Q k) 1 :=
    hpa.continuousAt.mul hpb.continuousAt
  have hA1 : poch (1 * Q * z⁻¹) Q k ≠ 0 := by
    simpa only [one_mul] using hA
  have hB1 : poch (1 * Q * z) Q k ≠ 0 := by
    simpa only [one_mul] using hB
  have hratio : ContinuousAt
      (fun x : ℂ =>
        (poch z Q k * poch z⁻¹ Q k * (x * Q) ^ k) /
          (poch (x * Q * z⁻¹) Q k * poch (x * Q * z) Q k)) 1 :=
    hnum.div hden (mul_ne_zero hA1 hB1)
  have hsecondNum : ContinuousAt
      (fun x : ℂ =>
        vwpContinuation x Q k * (-1 : ℂ) ^ k * Q ^ Nat.choose k 2) 1 :=
    (hV.mul
      (continuousAt_const :
        ContinuousAt (fun _ : ℂ => (-1 : ℂ) ^ k) 1)).mul
      (continuousAt_const :
        ContinuousAt (fun _ : ℂ => Q ^ Nat.choose k 2) 1)
  have hsecond : ContinuousAt
      (fun x : ℂ =>
        (vwpContinuation x Q k * (-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
          poch Q Q k) 1 :=
    hsecondNum.div
      (continuousAt_const :
        ContinuousAt (fun _ : ℂ => poch Q Q k) 1) (hE k)
  have hseedAlpha : ContinuousAt (fun x : ℂ => seedAlpha x Q z k) 1 := by
    first | exact hratio.mul hsecond
          | (have hsimpa_aux := hratio.mul hsecond; simp only [seedAlpha, ContinuousAt] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hratio.mul hsecond; simp only [seedAlpha, ContinuousAt] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta seedAlpha; simpa only [seedAlpha, ContinuousAt] using hratio.mul hsecond)
          | (delta ContinuousAt; simpa only [seedAlpha, ContinuousAt] using hratio.mul hsecond)
          | simpa only [seedAlpha, ContinuousAt] using hratio.mul hsecond
  have htermDen2 : ContinuousAt
      (fun x : ℂ => poch (x * Q) Q (N + k)) 1 :=
    hpx.continuousAt
  have htermDen0 : poch Q Q (N - k) * poch (1 * Q) Q (N + k) ≠ 0 := by
    simpa only [one_mul] using mul_ne_zero (hE (N - k)) (hE (N + k))
  have hterm : ContinuousAt
      (fun x : ℂ =>
        seedAlpha x Q z k /
          (poch Q Q (N - k) * poch (x * Q) Q (N + k))) 1 :=
    hseedAlpha.div
      ((continuousAt_const :
        ContinuousAt (fun _ : ℂ => poch Q Q (N - k)) 1).mul htermDen2)
      htermDen0
  simpa only [seedTerm] using hterm

private theorem seed_endpoint (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : z ≠ 0) (hp : ∀ n : ℕ, 1 - z * Q ^ n ≠ 0)
    (hn : ∀ n : ℕ, Q ^ n - z ≠ 0) (N : ℕ) :
    seedBeta 1 Q z N = seedSum 1 Q z N := by
  obtain ⟨hZ, hI, hA, hB⟩ := prefixes Q z hz hp hn
  have hE : ∀ n, poch Q Q n ≠ 0 := finiteEulerPochhammer_ne_zero Q hQ
  have hpow (m : ℕ) (hm : m ≠ 0) : 1 - Q ^ m ≠ 0 := by
    intro he
    have hh : Q ^ m = 1 := (sub_eq_zero.mp he).symm
    have ht := pow_lt_one₀ (norm_nonneg Q) hQ hm
    have heq := congrArg norm hh
    rw [norm_pow, norm_one] at heq
    exact (ne_of_lt ht) heq
  let a : ℕ → ℂ := fun M => 1 + Q ^ (M + 1)
  have hu : Tendsto (fun M : ℕ => Q ^ (M + 1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).comp
      (tendsto_add_atTop_nat 1)
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa [a] using tendsto_const_nhds.add hu
  have haq : Tendsto (fun M => a M * Q) atTop (𝓝 Q) := by
    simpa using ha.mul_const Q
  have hat : Tendsto (fun M => a M * Q * z⁻¹) atTop (𝓝 (Q * z⁻¹)) :=
    haq.mul_const z⁻¹
  have hbt : Tendsto (fun M => a M * Q * z) atTop (𝓝 (Q * z)) :=
    haq.mul_const z
  have hevQ := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := 2 * N + 1) haq (hE (2 * N + 1))
  have hevA := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hat (hA N)
  have hevB := eventually_finiteQPoch_ne_zero_of_tendsto
    (Q := Q) (k := N) hbt (hB N)
  have hev0 := ha.eventually_ne (one_ne_zero : (1 : ℂ) ≠ 0)
  have heq : ∀ᶠ M in atTop, seedBeta (a M) Q z N = seedSum (a M) Q z N := by
    filter_upwards [hevQ, hevA, hevB, hev0] with M hQM hAM hBM ha0
    have h1a : 1 - a M ≠ 0 := by
      change 1 - (1 + Q ^ (M + 1)) ≠ 0
      rw [show 1 - (1 + Q ^ (M + 1)) = -(Q ^ (M + 1)) by ring]
      exact neg_ne_zero.mpr (pow_ne_zero _ hQ0)
    have hunit : UnitPairRegular (a M) Q N := by
      refine ⟨h1a, fun m hm _ => hpow m (by omega), ?_,
        fun m _ => hE m, ?_⟩
      · intro m hm
        cases m with
        | zero => simpa using h1a
        | succ j =>
          have hf := finiteQPoch_factor_ne_zero_of_lt (a M * Q) Q
            (M := 2 * N + 1) (j := j) (by omega) hQM
          simpa only [pow_succ', mul_assoc] using hf
      · intro m hm
        exact finiteQPoch_prefix_ne_zero_of_le _ _ (by omega) hQM
    have hbal : poch (a M * Q / (z * z⁻¹)) Q (N + 1) ≠ 0 := by
      rw [mul_inv_cancel₀ hz, div_one]
      exact finiteQPoch_prefix_ne_zero_of_le _ _ (by omega) hQM
    have htrans : TransformRegular (a M) Q z z⁻¹ N :=
      transformRegular_of_endpoints (a M) Q z z⁻¹ N ha0 hQ0 hz
        (inv_ne_zero hz) (hE N) hQM (hZ N) (hI N)
        (by simpa only [div_eq_mul_inv] using hAM)
        (by simpa only [div_eq_mul_inv, inv_inv] using hBM) hbal
    exact seed_generic (a M) Q z hz N hunit htrans
  have hleft : ContinuousAt (fun x : ℂ => seedBeta x Q z N) 1 := by
    unfold seedBeta
    have hnum : Continuous (fun x : ℂ => poch (x * Q) Q N) :=
      (continuous_poch_parameter_1221 Q N).comp
        (continuous_id.mul continuous_const)
    have hden1 : Continuous (fun x : ℂ => poch (x * Q * z⁻¹) Q N) :=
      (continuous_poch_parameter_1221 Q N).comp
        ((continuous_id.mul continuous_const).mul continuous_const)
    have hden2 : Continuous (fun x : ℂ => poch (x * Q * z) Q N) :=
      (continuous_poch_parameter_1221 Q N).comp
        ((continuous_id.mul continuous_const).mul continuous_const)
    have hden0 :
        poch (1 * Q * z⁻¹) Q N * poch (1 * Q * z) Q N *
          poch Q Q N ≠ 0 := by
      simpa only [one_mul] using
        mul_ne_zero (mul_ne_zero (hA N) (hB N)) (hE N)
    exact hnum.continuousAt.div
      ((hden1.continuousAt.mul hden2.continuousAt).mul
        (continuousAt_const : ContinuousAt (fun _ : ℂ => poch Q Q N) 1))
      hden0
  have hright : ContinuousAt (fun x : ℂ => seedSum x Q z N) 1 := by
    unfold seedSum
    apply RNotes.PartII.Chapter03.Entry_3_4_2.continuousAt_finset_sum
    intro k hk
    exact continuousAt_seedTerm_parameter_1221 Q z N k (hA k) (hB k) hE
  exact tendsto_nhds_unique (hleft.tendsto.comp ha)
    ((hright.tendsto.comp ha).congr' (heq.mono fun _ h => h.symm))

private noncomputable def bracket (Q z : ℂ) (m : ℕ) : ℂ :=
  (1 - z * Q ^ m)⁻¹ + if m = 0 then 0 else (Q ^ m - z)⁻¹

private noncomputable def alpha (Q z : ℂ) (m : ℕ) : ℂ :=
  (-1 : ℂ) ^ m * Q ^ (Nat.choose m 2 + m) * bracket Q z m

private theorem shifted_ratio (x Q : ℂ) (m : ℕ)
    (h1 : 1 - x * Q ^ m ≠ 0) (h2 : poch (Q * x) Q m ≠ 0) :
    poch x Q m / poch (Q * x) Q m =
      (1 - x) / (1 - x * Q ^ m) := by
  apply (div_eq_div_iff h2 h1).2
  rw [mul_comm (poch x Q m), mul_comm Q x]
  exact (finiteQPoch_parameter_shift x Q m).symm

private theorem seedAlpha_one (Q z : ℂ) (hQ : ‖Q‖ < 1)
    (hz : z ≠ 0) (hp : ∀ n : ℕ, 1 - z * Q ^ n ≠ 0)
    (hn : ∀ n : ℕ, Q ^ n - z ≠ 0) (m : ℕ) :
    seedAlpha 1 Q z m = (1 - z) * alpha Q z m := by
  obtain ⟨hZ, hI, hA, hB⟩ := prefixes Q z hz hp hn
  have hz1 : 1 - z ≠ 0 := by simpa using hp 0
  have hE : ∀ n, poch Q Q n ≠ 0 := finiteEulerPochhammer_ne_zero Q hQ
  cases m with
  | zero =>
    simp [seedAlpha, alpha, bracket, vwpContinuation, hz1,
      Upstream.finiteQPoch_zero, poch]
  | succ k =>
    let m := k + 1
    change seedAlpha 1 Q z m = (1 - z) * alpha Q z m
    have hm : m ≠ 0 := by dsimp [m]; omega
    have hIne := inv_factor_ne Q z hz hn m
    have hRz := shifted_ratio z Q m (hp m) (hB m)
    have hRi := shifted_ratio z⁻¹ Q m hIne (hA m)
    have hv : vwpContinuation 1 Q m / poch Q Q m = 1 + Q ^ m := by
      apply (div_eq_iff (hE m)).2
      dsimp [m]
      have hpow : Q ^ (2 * (k + 1)) = (Q ^ (k + 1)) ^ 2 := by
        calc
          Q ^ (2 * (k + 1)) = Q ^ ((k + 1) * 2) := by
            rw [Nat.mul_comm 2 (k + 1)]
          _ = (Q ^ (k + 1)) ^ 2 := pow_mul Q (k + 1) 2
      simp only [vwpContinuation, one_mul]
      change (1 - Q ^ (2 * (k + 1))) *
          RNotesQseries.qPoch Q Q k =
        (1 + Q ^ (k + 1)) *
          (RNotesQseries.qPoch Q Q k * (1 - Q * Q ^ k))
      rw [hpow, show Q * Q ^ k = Q ^ (k + 1) by rw [pow_succ']]
      ring
    have hfactor : seedAlpha 1 Q z m =
        (poch z Q m / poch (Q * z) Q m) *
        (poch z⁻¹ Q m / poch (Q * z⁻¹) Q m) *
        (vwpContinuation 1 Q m / poch Q Q m) *
        ((-1 : ℂ) ^ m * Q ^ (Nat.choose m 2 + m)) := by
      unfold seedAlpha
      rw [pow_add Q (Nat.choose m 2) m]
      simp only [one_mul, div_eq_mul_inv, mul_inv]
      ring
    have hzm : z - Q ^ m ≠ 0 := by
      intro he
      apply hn m
      linear_combination -he
    have hri : (1 - z⁻¹) / (1 - z⁻¹ * Q ^ m) =
        (1 - z) / (Q ^ m - z) := by
      field_simp [hz, hIne, hn m, hzm] <;> ring_nf
    have hsmall :
        (1 - z) / (1 - z * Q ^ m) *
        ((1 - z) / (Q ^ m - z)) * (1 + Q ^ m) =
        (1 - z) * bracket Q z m := by
      simp only [bracket, if_neg hm]
      field_simp [hp m, hn m, hzm] <;> ring_nf
    rw [hfactor, hRz, hRi, hv, hri, hsmall, alpha]
    ring_nf

/-- The finite partial-fraction formula obtained from the continued seed. -/
private theorem finite_pf (Q z : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hz : z ≠ 0) (hp : ∀ n : ℕ, 1 - z * Q ^ n ≠ 0)
    (hn : ∀ n : ℕ, Q ^ n - z ≠ 0) (N : ℕ) :
    1 / (poch z Q (N + 1) * poch (Q * z⁻¹) Q N) =
      ∑ m ∈ Finset.range (N + 1),
        alpha Q z m / (poch Q Q (N - m) * poch Q Q (N + m)) := by
  obtain ⟨hZ, hI, hA, hB⟩ := prefixes Q z hz hp hn
  have hz1 : 1 - z ≠ 0 := by simpa using hp 0
  have hE := finiteEulerPochhammer_ne_zero Q hQ N
  have hhead : poch z Q (N + 1) = (1 - z) * poch (Q * z) Q N := by
    calc
      _ = (1 - z) * poch (z * Q) Q N := by
        simpa only [poch] using (finiteQPoch_succ_head z Q N)
      _ = _ := by rw [mul_comm z Q]
  have hbeta : seedBeta 1 Q z N =
      1 / (poch (Q * z⁻¹) Q N * poch (Q * z) Q N) := by
    unfold seedBeta
    simp only [one_mul]
    field_simp [hE, hA N, hB N] <;> ring
  apply mul_left_cancel₀ hz1
  calc
    _ = seedBeta 1 Q z N := by
      rw [hbeta, hhead]
      field_simp [hz1, hA N, hB N] <;> ring
    _ = seedSum 1 Q z N := seed_endpoint Q z hQ hQ0 hz hp hn N
    _ = _ := by
      rw [seedSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      rw [seedTerm, seedAlpha_one Q z hQ hz hp hn m, one_mul]
      ring

private theorem inverse_bound {f : ℕ → ℂ} {x : ℂ}
    (hf : Tendsto f atTop (𝓝 x)) (hx : x ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖(f n)⁻¹‖ ≤ C := by
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ (hf.inv₀ hx)).exists_norm_le
  exact ⟨C, (norm_nonneg ((f 0)⁻¹)).trans (hC _ ⟨0, rfl⟩),
    fun n => hC _ ⟨n, rfl⟩⟩

private theorem denominator_bounds (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    ∃ C D : ℝ, 0 ≤ C ∧ 0 ≤ D ∧
      (∀ m : ℕ, ‖(1 - z * Q ^ m)⁻¹‖ ≤ C) ∧
      (∀ m : ℕ, ‖(Q ^ m - z)⁻¹‖ ≤ D) := by
  have ht : Tendsto (fun m : ℕ => Q ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have h1 : Tendsto (fun m : ℕ => 1 - z * Q ^ m) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul ht))
  have h2 : Tendsto (fun m : ℕ => Q ^ m - z) atTop (𝓝 (-z)) := by
    simpa using ht.sub_const z
  obtain ⟨C, hC0, hC⟩ := inverse_bound h1 (one_ne_zero : (1 : ℂ) ≠ 0)
  obtain ⟨D, hD0, hD⟩ := inverse_bound h2 (neg_ne_zero.mpr hz)
  exact ⟨C, D, hC0, hD0, hC, hD⟩

private theorem alpha_bound (Q z : ℂ) (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ‖alpha Q z m‖ ≤ C := by
  obtain ⟨C, D, hC0, hD0, hC, hD⟩ := denominator_bounds Q z hQ hz
  have hb (m : ℕ) : ‖bracket Q z m‖ ≤ C + D := by
    unfold bracket
    refine (norm_add_le _ _).trans (add_le_add (hC m) ?_)
    split
    · simpa using hD0
    · exact hD m
  refine ⟨C + D, add_nonneg hC0 hD0, fun m => ?_⟩
  rw [alpha]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  calc
    _ ≤ 1 * (C + D) :=
      mul_le_mul (pow_le_one₀ (norm_nonneg Q) hQ.le) (hb m)
        (norm_nonneg _) (by norm_num)
    _ = _ := one_mul _

private noncomputable def weight (q Q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * poch q Q n * q ^ (n ^ 2)

private noncomputable def kernel (q Q z : ℂ) (m s : ℕ) : ℂ :=
  alpha Q z m * weight q Q (m + s) /
    (poch Q Q s * poch Q Q (2 * m + s))

private theorem kernel_summable (q Q z : ℂ) (hq : ‖q‖ < 1)
    (hQ : ‖Q‖ < 1) (hz : z ≠ 0) :
    Summable (fun p : ℕ × ℕ => kernel q Q z p.1 p.2) := by
  obtain ⟨A, hA0, hA⟩ := alpha_bound Q z hQ hz
  obtain ⟨C, hC⟩ := exists_finiteQPoch_norm_bound q Q hQ
  obtain ⟨D, hD⟩ := exists_finiteQPoch_inv_norm_bound Q Q hQ
    (eulerPochhammerInfinity_ne_zero Q hQ)
  have hC0 : 0 ≤ C := (norm_nonneg (poch q Q 0)).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg ((poch Q Q 0)⁻¹)).trans (hD 0)
  have hD' (r : ℕ) : ‖(poch Q Q r)⁻¹‖ ≤ D := hD r
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (A * C * D * D) * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)) :=
    (hg.mul_of_nonneg hg (fun _ => by positivity)
      (fun _ => by positivity)).mul_left _
  apply hmajor.of_norm_bounded
  rintro ⟨m, s⟩
  have hpow : ‖q‖ ^ ((m + s) ^ 2) ≤ ‖q‖ ^ m * ‖q‖ ^ s := by
    rw [← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    have hh := Nat.le_mul_self (m + s)
    simpa [pow_two] using hh
  rw [kernel, weight, div_eq_mul_inv, mul_inv]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have hAC : ‖alpha Q z m‖ * ‖poch q Q (m + s)‖ ≤ A * C :=
    mul_le_mul (hA m) (hC (m + s)) (norm_nonneg _) hA0
  have hACpow :
      (‖alpha Q z m‖ * ‖poch q Q (m + s)‖) *
          ‖q‖ ^ ((m + s) ^ 2) ≤
        (A * C) * (‖q‖ ^ m * ‖q‖ ^ s) :=
    mul_le_mul hAC hpow
      (pow_nonneg (norm_nonneg q) ((m + s) ^ 2))
      (mul_nonneg hA0 hC0)
  have hDpair :
      ‖(poch Q Q s)⁻¹‖ * ‖(poch Q Q (2 * m + s))⁻¹‖ ≤ D * D :=
    mul_le_mul (hD' s) (hD' (2 * m + s)) (norm_nonneg _) hD0
  calc
    _ = (‖alpha Q z m‖ * ‖poch q Q (m + s)‖ *
          ‖q‖ ^ ((m + s) ^ 2)) *
        (‖(poch Q Q s)⁻¹‖ * ‖(poch Q Q (2 * m + s))⁻¹‖) := by ring
    _ ≤ ((A * C) * (‖q‖ ^ m * ‖q‖ ^ s)) * (D * D) :=
      mul_le_mul hACpow hDpair
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (mul_nonneg (mul_nonneg hA0 hC0)
          (mul_nonneg (pow_nonneg (norm_nonneg q) m)
            (pow_nonneg (norm_nonneg q) s)))
    _ = _ := by ring_nf

private noncomputable def rowPref (q Q z : ℂ) (m : ℕ) : ℂ :=
  alpha Q z m * weight q Q m / poch Q Q (2 * m)

private noncomputable def paired (q z : ℂ) (m : ℕ) : ℂ :=
  q ^ (2 * m ^ 2 + m) * bracket (q ^ 2) z m

private theorem alpha_weight (q z : ℂ) (m : ℕ) :
    alpha (q ^ 2) z m * ((-1 : ℂ) ^ m * q ^ (m ^ 2)) = paired q z m := by
  have he : (q ^ 2) ^ (Nat.choose m 2 + m) = q ^ (m ^ 2 + m) := by
    rw [← pow_mul, two_tri]
  have hs : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  unfold alpha paired
  rw [he, show 2 * m ^ 2 + m = (m ^ 2 + m) + m ^ 2 by ring, pow_add]
  calc
    _ = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) *
        (q ^ (m ^ 2 + m) * q ^ (m ^ 2) * bracket (q ^ 2) z m) := by ring
    _ = _ := by rw [hs, one_mul]; ring

private theorem row_closed (q z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (m : ℕ) :
    (∑' s : ℕ, kernel q (q ^ 2) z m s) =
      (pinf q (q ^ 2) / pinf (q ^ 2) (q ^ 2)) * paired q z m := by
  let Q : ℂ := q ^ 2
  let a : ℂ := -(Q ^ m / q)
  let b : ℂ := Q ^ (2 * m)
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]; rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have ha0 : a ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero m hQ0) hq0)
  have hba : -b / a = q * Q ^ m := by
    have hb : b = (Q ^ m) ^ 2 := by
      calc
        Q ^ (2 * m) = Q ^ (m * 2) := by rw [Nat.mul_comm 2 m]
        _ = (Q ^ m) ^ 2 := pow_mul Q m 2
    rw [hb]
    dsimp only [a]
    field_simp [hq0, pow_ne_zero m hQ0] <;> ring
  have haQ : -a * Q = q * Q ^ m := by
    dsimp [a, Q]
    field_simp [hq0] <;> ring
  have hbQ : b * Q = Q ^ (2 * m + 1) := by
    dsimp [b]
    rw [pow_succ]
  have hQsplit : Q * Q ^ (2 * m) = Q ^ (2 * m + 1) := by rw [pow_succ']
  have hp (s : ℕ) :
      a ^ s * Q ^ RNotesQseries.triangular s =
        (-1 : ℂ) ^ s * q ^ (s ^ 2 + 2 * m * s) := by
    have haS : a ^ s = (-1 : ℂ) ^ s * q ^ (2 * m * s) / q ^ s := by
      dsimp [a, Q]
      rw [show -( (q ^ 2) ^ m / q) =
          (-1 : ℂ) * ((q ^ 2) ^ m / q) by ring, mul_pow, div_pow,
        ← pow_mul, ← pow_mul]
      ring
    have htri : Q ^ RNotesQseries.triangular s = q ^ (s ^ 2 + s) := by
      dsimp [Q]
      rw [← pow_mul, RNotesQseries.two_mul_triangular]
      congr 1 <;> ring
    rw [haS, htri, div_mul_eq_mul_div]
    apply (div_eq_iff (pow_ne_zero s hq0)).2
    rw [mul_assoc, ← pow_add,
      show 2 * m * s + (s ^ 2 + s) = (s ^ 2 + 2 * m * s) + s by ring,
      pow_add]
    ring
  have hterm (s : ℕ) : kernel q Q z m s =
      rowPref q Q z m * RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm a b Q s := by
    unfold kernel rowPref weight RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm poch
    rw [finiteQPoch_add q Q m s, finiteQPoch_add Q Q (2 * m) s, hQsplit,
      hba, hbQ, show (m + s) ^ 2 = m ^ 2 + (s ^ 2 + 2 * m * s) by ring,
      pow_add q (m ^ 2) (s ^ 2 + 2 * m * s), pow_add (-1 : ℂ) m s]
    rw [show poch (q * Q ^ m) Q s * a ^ s * Q ^ RNotesQseries.triangular s =
        poch (q * Q ^ m) Q s * (a ^ s * Q ^ RNotesQseries.triangular s) by ring,
      hp s]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hsum : (∑' s : ℕ, kernel q Q z m s) =
      rowPref q Q z m * RNotes.PartII.Chapter01.Entry_1_3_2.series a b Q := by
    calc
      _ = ∑' s : ℕ, rowPref q Q z m *
          RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm a b Q s := tsum_congr hterm
      _ = _ := by
        rw [tsum_mul_left, RNotes.PartII.Chapter01.Entry_1_3_2.tsum_literalTerm_eq_series
          a b Q ha0]
  have hbreg : RNotes.PartII.Chapter01.Entry_1_3_2.DenominatorAdmissible b Q := by
    intro s
    rw [hbQ]
    apply finiteQPoch_ne_zero_of_norm_lt_one _ _ _ hQ s
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have hcross := RNotes.PartII.Chapter01.Entry_1_3_2.crossMultiplied a b Q hQ ha0 hbreg
  unfold RNotes.PartII.Chapter01.Entry_1_3_2.crossMultipliedStatement at hcross
  rw [haQ, hbQ] at hcross
  have hPsplit := qPochhammerInfinity_eq_finite_mul_shift Q Q hQ (2 * m)
  rw [hQsplit] at hPsplit
  have hqsplit := qPochhammerInfinity_eq_finite_mul_shift q Q hQ m
  have hE2 : poch Q Q (2 * m) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ (2 * m)
  have hratio : poch q Q m / poch Q Q (2 * m) *
      RNotes.PartII.Chapter01.Entry_1_3_2.series a b Q = pinf q Q / pinf Q Q := by
    apply (eq_div_iff (eulerPochhammerInfinity_ne_zero Q hQ)).2
    calc
      _ = poch q Q m * (pinf (Q ^ (2 * m + 1)) Q *
          RNotes.PartII.Chapter01.Entry_1_3_2.series a b Q) := by
        rw [hPsplit]
        field_simp [hE2] <;> ring_nf
      _ = _ := by rw [← hcross, ← hqsplit]
  change (∑' s : ℕ, kernel q Q z m s) = (pinf q Q / pinf Q Q) * paired q z m
  rw [hsum, ← hratio, ← alpha_weight q z m]
  unfold rowPref weight
  simp only [div_eq_mul_inv]
  ring

private theorem double_identity (q z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hz : z ≠ 0) (hp : ∀ n : ℕ, 1 - z * (q ^ 2) ^ n ≠ 0)
    (hn : ∀ n : ℕ, (q ^ 2) ^ n - z ≠ 0) :
    (∑' n : ℕ, weight q (q ^ 2) n /
        (poch z (q ^ 2) (n + 1) * poch (q ^ 2 * z⁻¹) (q ^ 2) n)) =
      (pinf q (q ^ 2) / pinf (q ^ 2) (q ^ 2)) * ∑' m : ℕ, paired q z m := by
  let Q : ℂ := q ^ 2
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]; rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hK := kernel_summable q Q z hq hQ hz
  change (∑' n : ℕ, weight q Q n / (poch z Q (n + 1) * poch (Q * z⁻¹) Q n)) =
    (pinf q Q / pinf Q Q) * ∑' m : ℕ, paired q z m
  calc
    _ = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, kernel q Q z p.1 p.2 := by
      apply tsum_congr
      intro n
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      rw [show weight q Q n / (poch z Q (n + 1) * poch (Q * z⁻¹) Q n) =
          weight q Q n * (1 / (poch z Q (n + 1) * poch (Q * z⁻¹) Q n)) by ring,
        finite_pf Q z hQ (pow_ne_zero 2 hq0) hz hp hn n, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      have hmn : m ≤ n := by simpa using hm
      unfold kernel
      rw [show m + (n - m) = n by omega, show 2 * m + (n - m) = n + m by omega]
      ring
    _ = ∑' p : ℕ × ℕ, kernel q Q z p.1 p.2 :=
      (tsum_prod_eq_tsum_antidiagonal _ hK).symm
    _ = ∑' m : ℕ, ∑' s : ℕ, kernel q Q z m s := hK.tsum_prod
    _ = ∑' m : ℕ, (pinf q Q / pinf Q Q) * paired q z m :=
      tsum_congr (row_closed q z hq hq0)
    _ = _ := tsum_mul_left

private noncomputable def positive (q z : ℂ) (m : ℕ) : ℂ :=
  q ^ (2 * m ^ 2 + m) / (1 - z * (q ^ 2) ^ m)

private noncomputable def reflected (q z : ℂ) (m : ℕ) : ℂ :=
  q ^ (2 * m ^ 2 + m) / ((q ^ 2) ^ m - z)

private noncomputable def bilateral (q z : ℂ) (n : ℤ) : ℂ :=
  q ^ (2 * n ^ 2 + n) / (1 - z * q ^ (2 * n))

private theorem bilateral_pos (q z : ℂ) (m : ℕ) :
    bilateral q z (m : ℤ) = positive q z m := by
  unfold bilateral positive
  have hnum : 2 * (m : ℤ) ^ 2 + (m : ℤ) =
      ((2 * m ^ 2 + m : ℕ) : ℤ) := by norm_num
  have hden : 2 * (m : ℤ) = ((2 * m : ℕ) : ℤ) := by norm_num
  rw [hnum, hden, zpow_natCast, zpow_natCast]
  congr 3
  rw [← pow_mul]

private theorem bilateral_neg (q z : ℂ) (hq0 : q ≠ 0) (m : ℕ) :
    bilateral q z (-(m : ℤ)) = reflected q z m := by
  unfold bilateral reflected
  rw [show (q ^ 2) ^ m = q ^ (2 * m) by rw [← pow_mul]]
  rw [show 2 * (-(m : ℤ)) ^ 2 + (-(m : ℤ)) =
      2 * (m : ℤ) ^ 2 - m by ring,
    show 2 * (-(m : ℤ)) = -(2 * (m : ℤ)) by ring,
    ← zpow_natCast q (2 * m ^ 2 + m),
    ← zpow_natCast q (2 * m), zpow_neg]
  have hcast : ((2 * m : ℕ) : ℤ) = 2 * (m : ℤ) := by norm_num
  rw [hcast]
  have hx : q ^ (2 * (m : ℤ)) ≠ 0 := zpow_ne_zero _ hq0
  rw [show 1 - z * (q ^ (2 * (m : ℤ)))⁻¹ =
      (q ^ (2 * (m : ℤ)) - z) / q ^ (2 * (m : ℤ)) by
        field_simp [hx]]
  rw [div_div_eq_mul_div, ← zpow_add₀ hq0]
  congr 1
  norm_num
  ring_nf

private theorem paired_eq_bilateral (q z : ℂ) (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0) (hz : z ≠ 0) :
    (∑' m : ℕ, paired q z m) = ∑' n : ℤ, bilateral q z n := by
  have hQ : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  obtain ⟨C, D, hC0, hD0, hC, hD⟩ := denominator_bounds (q ^ 2) z hQ hz
  have hg := summable_geometric_of_lt_one (norm_nonneg q) hq
  have hpos : Summable (positive q z) := by
    apply (hg.mul_left C).of_norm_bounded
    intro m
    rw [positive, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ m * C := mul_le_mul
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)) (hC m)
        (norm_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  have hneg : Summable (reflected q z) := by
    apply (hg.mul_left D).of_norm_bounded
    intro m
    rw [reflected, div_eq_mul_inv, norm_mul, norm_pow]
    calc
      _ ≤ ‖q‖ ^ m * D := mul_le_mul
        (pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)) (hD m)
        (norm_nonneg _) (by positivity)
      _ = _ := mul_comm _ _
  have hpTail : Summable (fun m : ℕ => positive q z (m + 1)) :=
    (summable_nat_add_iff 1).2 hpos
  have hnTail : Summable (fun m : ℕ => reflected q z (m + 1)) :=
    (summable_nat_add_iff 1).2 hneg
  have hpair (m : ℕ) : paired q z (m + 1) =
      positive q z (m + 1) + reflected q z (m + 1) := by
    simp [paired, bracket, positive, reflected, div_eq_mul_inv, mul_add]
  have hp0 : paired q z 0 = positive q z 0 := by
    simp [paired, bracket, positive, div_eq_mul_inv]
  have hps : Summable (paired q z) :=
    (summable_nat_add_iff 1).1 ((hpTail.add hnTail).congr fun m => (hpair m).symm)
  have hrec : bilateral q z = Int.rec (motive := fun _ => ℂ)
      (positive q z) (fun m => reflected q z (m + 1)) := by
    funext n
    cases n with
    | ofNat m => exact bilateral_pos q z m
    | negSucc m =>
      first | exact bilateral_neg q z hq0 (m + 1) | (have hsimpa_aux := bilateral_neg q z hq0 (m + 1); simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := bilateral_neg q z hq0 (m + 1); simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using bilateral_neg q z hq0 (m + 1)) | simpa only [Int.negSucc_eq] using bilateral_neg q z hq0 (m + 1)
  rw [hrec, tsum_int_rec hpos hnTail, hps.tsum_eq_zero_add, hp0,
    hpos.tsum_eq_zero_add, add_assoc]
  congr 1
  calc
    _ = ∑' m : ℕ, (positive q z (m + 1) + reflected q z (m + 1)) :=
      tsum_congr hpair
    _ = _ := hpTail.tsum_add hnTail


/-- Entry 12.2.1, (12.2.6). -/
theorem entry_12_2_1 (q c : ℂ) (h : Domain q c) :
    pinf q (q ^ 2) / pinf (q ^ 2) (q ^ 2) *
        (∑' n : ℤ, q ^ (2 * n ^ 2 + n) / (1 + c * q ^ (2 * n))) =
      ∑' n : ℕ, (-1 : ℂ) ^ n * poch q (q ^ 2) n * q ^ (n ^ 2) /
        (poch (-c) (q ^ 2) (n + 1) * poch (-(q ^ 2 / c)) (q ^ 2) n) := by
  rcases h with ⟨hq, hq0, hc0, horb⟩
  let z : ℂ := -c
  let Q : ℂ := q ^ 2
  have hz : z ≠ 0 := neg_ne_zero.mpr hc0
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hzo (k : ℤ) : z ≠ Q ^ k := by
    intro he
    apply horb k
    have hpow : Q ^ k = q ^ (2 * k) := by
      simpa only [Nat.cast_ofNat] using base_zpow q 2 k
    rw [hpow] at he
    change -c = q ^ (2 * k) at he
    linear_combination -he
  have hp (n : ℕ) : 1 - z * Q ^ n ≠ 0 := by
    intro he
    apply hzo (-(n : ℤ))
    rw [zpow_neg, zpow_natCast]
    have hh : z * Q ^ n = 1 := (sub_eq_zero.mp he).symm
    field_simp [pow_ne_zero n hQ0] <;> simpa [mul_comm] using hh
  have hn (n : ℕ) : Q ^ n - z ≠ 0 := by
    intro he
    apply hzo (n : ℤ)
    rw [zpow_natCast]
    exact (sub_eq_zero.mp he).symm
  have H := double_identity q z hq hq0 hz hp hn
  rw [paired_eq_bilateral q z hq hq0 hz] at H
  unfold weight bilateral at H
  simpa only [z, neg_mul, sub_neg_eq_add, div_eq_mul_inv, inv_neg, mul_neg] using H.symm
end RNotes.PartI.Chapter12.Entry_12_2_1


