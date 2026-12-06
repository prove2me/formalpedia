-- Prove2me | Definitions.hex_85.hex_50.Def_RNotes_PartI_Chapter12_Entry_12_3_4
-- name    : RNotes_PartI_Chapter12_Entry_12_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:54:10.103223+00:00
-- url     : https://prove2.me/theorems/8550c48e-2bf4-55c2-bc0c-cc97bd621a58
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_4
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 72 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_4 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_f8.hex_76.Def_RNotes_PartI_Chapter12_Entry_12_3_2
import Definitions.hex_e4.hex_62.Def_RNotes_PartII_Chapter03_Entry_3_6_6_Watson
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.4 (lost notebook p. 4; Second Version)

Printed page 267, one-based PDF page 270, display (12.3.7).

Verbatim:
     ∑_{n=0}^{∞} (-1)^n (q;q^2)_n q^{n^2} / ((-aq^2;q^2)_n (-q^2/a;q^2)_n)
       = (q;q^2)_∞ / (2 (q^2;q^2)_∞) · ∑_{n=-∞}^{∞} (1+1/a)(1+a) q^{n(n+1)/2} / ((1+aq^n)(1+q^n/a))
         + (q;q^2)_∞ φ(-q) / (2 (-aq;q)_∞ (-q/a;q)_∞).
Implicit hypotheses made explicit: `|q| < 1`, `q ≠ 0`, `a ≠ 0`,
`-a ∉ {q^k : k ∈ ℤ}` (no denominator vanishes).  The exponent `n(n+1)/2` is an
exact integer division (`n(n+1)` is even) used as a `zpow` exponent.

Numerical check (mpmath, 40 digits, 3 complex points): residuals `< 6e-41`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_4

open RNotes RNotes.PartI.Chapter12.PF

/-- Domain of (12.3.7). -/
def Domain (q a : ℂ) : Prop :=
  ‖q‖ < 1 ∧ q ≠ 0 ∧ a ≠ 0 ∧ ∀ k : ℤ, a ≠ -(q ^ k)

open Filter Topology
open scoped BigOperators
open RNotes.Foundation.BaileyUnitPair
open RNotes.Foundation.FiniteBaileyTransform
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson

private theorem diskpow (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) (hn : n ≠ 0) :
    ‖q ^ n‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hn

private theorem one_sub_ne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  have he : x = 1 := (sub_eq_zero.mp h).symm
  rw [he, norm_one] at hx
  exact (lt_irrefl 1) hx

private theorem mul_disk (x Q : ℂ) (hx : ‖x‖ < 1) (hQ : ‖Q‖ < 1) (n : ℕ) :
    ‖x * Q ^ n‖ < 1 := by
  rw [norm_mul, norm_pow]
  exact (mul_le_of_le_one_right (norm_nonneg x)
    (pow_le_one₀ (norm_nonneg Q) hQ.le)).trans_lt hx

private theorem plusA (q a : ℂ) (h : Domain q a) (j : ℤ) :
    1 + a * q ^ j ≠ 0 := by
  intro hz
  apply h.2.2.2 (-j)
  have hm : a * q ^ j = -1 := by linear_combination hz
  rw [zpow_neg]
  apply mul_right_cancel₀ (zpow_ne_zero j h.2.1)
  rw [hm, neg_mul, inv_mul_cancel₀ (zpow_ne_zero j h.2.1)]

private theorem plusB (q a : ℂ) (h : Domain q a) (j : ℤ) :
    1 + q ^ j / a ≠ 0 := by
  intro hz
  apply h.2.2.2 j
  have hm : q ^ j / a = -1 := by linear_combination hz
  have hm' := (div_eq_iff h.2.2.1).mp hm
  linear_combination hm'

private theorem regA (q a : ℂ) (h : Domain q a) (i n : ℕ) :
    poch (-(a*q^i)) (q^2) n ≠ 0 := by
  apply poch_ne_zero_of
  intro k
  have hn := plusA q a h ((i+2*k : ℕ) : ℤ)
  rw [zpow_natCast, pow_add, pow_mul] at hn
  simpa only [mul_assoc] using hn

private theorem regB (q a : ℂ) (h : Domain q a) (i n : ℕ) :
    poch (-(q^i/a)) (q^2) n ≠ 0 := by
  apply poch_ne_zero_of
  intro k
  have hn := plusB q a h ((i+2*k : ℕ) : ℤ)
  rw [zpow_natCast, pow_add, pow_mul] at hn
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hn

private theorem regInfA (q a : ℂ) (h : Domain q a) :
    pinf (-(a*q)) q ≠ 0 := by
  apply pinf_ne_zero_of _ _ h.1
  intro n
  have hn := plusA q a h ((n+1 : ℕ) : ℤ)
  rw [zpow_natCast, pow_succ'] at hn
  simpa only [mul_assoc] using hn

private theorem regInfB (q a : ℂ) (h : Domain q a) :
    pinf (-(q/a)) q ≠ 0 := by
  apply pinf_ne_zero_of _ _ h.1
  intro n
  have hn := plusB q a h ((n+1 : ℕ) : ℤ)
  rw [zpow_natCast, pow_succ'] at hn
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hn

private theorem shiftRatio (b Q : ℂ) (k : ℕ)
    (h1 : 1-b*Q^k ≠ 0) (h2 : poch (b*Q) Q k ≠ 0) :
    poch b Q k / poch (b*Q) Q k = (1-b)/(1-b*Q^k) := by
  apply (div_eq_div_iff h2 h1).2
  simpa only [mul_comm] using (finiteQPoch_parameter_shift b Q k).symm

private noncomputable def unitExt (A Q : ℂ) (k : ℕ) : ℂ :=
  vwpContinuation A Q k * (-1 : ℂ)^k * Q^Nat.choose k 2 / poch Q Q k

private theorem unitExt_eq (A Q : ℂ) (hA : 1-A ≠ 0) (k : ℕ) :
    unitExt A Q k = classicalUnitAlpha A Q k := by
  unfold unitExt classicalUnitAlpha
  rw [vwpContinuation_eq_standard A Q hA]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem beta_expansion (A Q : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    Upstream.Bailey.Beta A Q f n =
      ∑ k ∈ Finset.range (n+1), f k / (poch Q Q (n-k)*poch (A*Q) Q (n+k)) := by
  rw [Upstream.Bailey.beta_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  unfold Upstream.Bailey.Term RNotesQseries.PartII.Ch09.BaileyTerm
  have hQk : RNotesQseries.qPochhammer Q (n-k) = poch Q Q (n-k) :=
    (RNotesQseries.qPoch_q_eq_qPochhammer Q (n-k)).symm
  rw [hQk]

private theorem extPair_regular (A Q : ℂ) (N : ℕ) (hr : UnitPairRegular A Q N) :
    Upstream.Bailey.IsPairUpTo A Q (unitExt A Q) classicalUnitBeta N := by
  have he : unitExt A Q = classicalUnitAlpha A Q := funext (unitExt_eq A Q hr.1)
  rw [he]
  exact classicalUnitPair_upTo A Q N hr

private theorem extPair_disk (A Q : ℂ) (hA : ‖A‖ < 1) (hQ : ‖Q‖ < 1)
    (N : ℕ) : Upstream.Bailey.IsPairUpTo A Q (unitExt A Q) classicalUnitBeta N := by
  apply extPair_regular
  refine ⟨one_sub_ne A hA, ?_, ?_, ?_, ?_⟩
  · intro m hm _
    exact one_sub_ne _ (diskpow Q hQ m (by omega))
  · intro m _
    exact one_sub_ne _ (mul_disk A Q hA hQ m)
  · intro m _
    exact finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ m
  · intro m _
    have hh : ‖A*Q‖ < 1 := by simpa only [pow_one] using mul_disk A Q hA hQ 1
    exact finiteQPoch_ne_zero_of_norm_lt_one _ Q hh hQ m

-- Removable unit-pair endpoint; only a finite sum is passed to the limit.
private theorem extPair_one (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (N : ℕ) :
    Upstream.Bailey.IsPairUpTo 1 Q (unitExt 1 Q) classicalUnitBeta N := by
  let u : ℕ → ℂ := fun m => 1 + Q^(m+1)
  have hp : Tendsto (fun m : ℕ => Q^(m+1)) atTop (𝓝 0) := by
    simpa only [pow_succ, zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ).mul_const Q
  have hu : Tendsto u atTop (𝓝 1) := by
    simpa only [u, add_zero] using tendsto_const_nhds.add hp
  have huQ : Tendsto (fun m => u m * Q) atTop (𝓝 Q) := by
    simpa only [one_mul] using hu.mul_const Q
  have hF : ∀ᶠ m in atTop, poch (u m*Q) Q (2*N+1) ≠ 0 :=
    eventually_finiteQPoch_ne_zero_of_tendsto huQ
      (finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ (2*N+1))
  have hr : ∀ᶠ m in atTop, UnitPairRegular (u m) Q N := by
    filter_upwards [hF] with m hm
    have hnot : 1-u m ≠ 0 := by
      simpa [u] using neg_ne_zero.mpr (pow_ne_zero (m+1) hQ0)
    refine ⟨hnot, ?_, ?_, ?_, ?_⟩
    · intro j hj _
      exact one_sub_ne _ (diskpow Q hQ j (by omega))
    · intro j hj
      cases j with
      | zero => simpa using hnot
      | succ j =>
        have hh := finiteQPoch_factor_ne_zero_of_lt (u m*Q) Q
          (j := j) (M := 2*N+1) (by omega) hm
        simpa only [pow_succ', mul_assoc] using hh
    · intro j _
      exact finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ j
    · intro j hj
      exact finiteQPoch_prefix_ne_zero_of_le _ _ (by omega) hm
  intro n hn
  let S : ℂ → ℂ := fun A => ∑ k ∈ Finset.range (n+1),
    unitExt A Q k / (poch Q Q (n-k)*poch (A*Q) Q (n+k))
  have hc : ContinuousAt S 1 := by
    unfold S
    apply tendsto_finset_sum
    intro k hk
    have hv := (continuous_vwpContinuation Q k).continuousAt (x := (1 : ℂ))
    have hnum : ContinuousAt (fun A => unitExt A Q k) 1 := by
      unfold unitExt
      exact ((hv.mul continuousAt_const).mul continuousAt_const).div_const _
    have hd : ContinuousAt
        (fun A : ℂ => Upstream.finiteQPoch (A*Q) Q (n+k)) (1 : ℂ) := by
      exact ((RNotes.PartII.Chapter03.Entry_3_4_2.continuous_finiteQPoch_parameter
        Q (n+k)).comp
        (continuous_id.mul continuous_const : Continuous (fun A : ℂ => A*Q))).continuousAt
    exact hnum.div (continuousAt_const.mul hd) (by
      simpa only [one_mul] using mul_ne_zero
        (finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ (n-k))
        (finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ (n+k)))
  have hl : Tendsto (fun m => S (u m)) atTop (𝓝 (S 1)) := hc.tendsto.comp hu
  have he : ∀ᶠ m in atTop, S (u m) = classicalUnitBeta n := by
    filter_upwards [hr] with m hm
    have hh := extPair_regular (u m) Q N hm n hn
    change classicalUnitBeta n = Upstream.Bailey.Beta (u m) Q (unitExt (u m) Q) n at hh
    rw [beta_expansion] at hh
    exact hh.symm
  have hlim := tendsto_nhds_unique (hl.congr' he) tendsto_const_nhds
  -- The preceding limit has the same value as the delta sequence.
  change classicalUnitBeta n = Upstream.Bailey.Beta 1 Q (unitExt 1 Q) n
  rw [beta_expansion]
  exact hlim.symm

private theorem extPair_pow (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (i N : ℕ) : Upstream.Bailey.IsPairUpTo (Q^i) Q
      (unitExt (Q^i) Q) classicalUnitBeta N := by
  by_cases hi : i = 0
  · subst i
    simpa only [pow_zero] using extPair_one Q hQ hQ0 N
  · exact extPair_disk _ _ (diskpow Q hQ i hi) hQ N

private noncomputable def ratio (b c Q : ℂ) (k : ℕ) : ℂ :=
  (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))

private noncomputable def alpha (A b c Q : ℂ) (k : ℕ) : ℂ :=
  ratio b c Q k * Q^k * unitExt A Q k

private theorem seedPair (A b c Q : ℂ)
    (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) (hA0 : A ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (hbc : b*c=A)
    (hAQ : ‖A*Q‖ < 1)
    (hbF : ∀ n, poch b Q n ≠ 0) (hcF : ∀ n, poch c Q n ≠ 0)
    (hbQ : ∀ n, poch (b*Q) Q n ≠ 0) (hcQ : ∀ n, poch (c*Q) Q n ≠ 0)
    (n : ℕ) (hu : Upstream.Bailey.IsPairUpTo A Q (unitExt A Q) classicalUnitBeta n) :
    (∑ k ∈ Finset.range (n+1),
      alpha A b c Q k / (poch Q Q (n-k)*poch (A*Q) Q (n+k))) =
      1/(poch (b*Q) Q n*poch (c*Q) Q n) := by
  have hbal : A*Q/(b*c)=Q := by rw [hbc]; field_simp
  have hbpar : A*Q/b=c*Q := by rw [← hbc]; field_simp
  have hcpar : A*Q/c=b*Q := by rw [← hbc]; field_simp
  have hE := fun m => finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ m
  have hr := transformRegular_of_endpoints A Q b c n hA0 hQ0 hb hc (hE n)
    (finiteQPoch_ne_zero_of_norm_lt_one _ Q hAQ hQ (2*n+1))
    (hbF n) (hcF n) (by rw [hbpar]; exact hcQ n)
    (by rw [hcpar]; exact hbQ n) (by rw [hbal]; exact hE (n+1))
  have hpair := transformPairUpTo A Q b c (unitExt A Q) classicalUnitBeta n hu hr n le_rfl
  change Upstream.Bailey.TransformBeta A Q b c classicalUnitBeta n =
    Upstream.Bailey.Beta A Q (Upstream.Bailey.TransformAlpha A Q b c (unitExt A Q)) n at hpair
  rw [transformBeta_unit_eq_watsonSeedBeta, beta_expansion] at hpair
  have hAlpha (k : ℕ) :
      Upstream.Bailey.TransformAlpha A Q b c (unitExt A Q) k = alpha A b c Q k := by
    have hbn := finiteQPoch_factor_ne_zero_of_lt b Q (j := k) (M := k+1)
      (by omega) (hbF (k+1))
    have hcn := finiteQPoch_factor_ne_zero_of_lt c Q (j := k) (M := k+1)
      (by omega) (hcF (k+1))
    unfold Upstream.Bailey.TransformAlpha RNotesQseries.PartII.Ch09.BaileyTransformAlpha
    rw [hbal, hbpar, hcpar]
    unfold alpha ratio
    change poch b Q k * poch c Q k * Q^k /
      (poch (c*Q) Q k * poch (b*Q) Q k) * unitExt A Q k = _
    have h1 := shiftRatio b Q k hbn (hbQ k)
    have h2 := shiftRatio c Q k hcn (hcQ k)
    calc
      _ = (poch b Q k / poch (b*Q) Q k) *
          (poch c Q k / poch (c*Q) Q k) * Q^k * unitExt A Q k := by
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
      _ = _ := by
        rw [h1,h2]
        simp only [div_eq_mul_inv, mul_inv_rev]
        ring
  simp_rw [hAlpha] at hpair
  rw [← hpair, watsonSeedBeta, hbal, hbpar, hcpar]
  have hQn : Upstream.finiteQPochhammer Q n = poch Q Q n :=
    (RNotesQseries.qPoch_q_eq_qPochhammer Q n).symm
  rw [hQn]
  change poch Q Q n / (poch (c*Q) Q n*poch (b*Q) Q n*poch Q Q n) = _
  have hU : poch Q Q n ≠ 0 := hE n
  have hV := hbQ n
  have hW := hcQ n
  generalize poch Q Q n = U at hU ⊢
  generalize poch (b*Q) Q n = V at hV ⊢
  generalize poch (c*Q) Q n = W at hW ⊢
  field_simp [hU,hV,hW] <;> ring

private theorem ratioLimit (b c Q : ℂ) (hQ : ‖Q‖ < 1) :
    Tendsto (ratio b c Q) atTop (𝓝 ((1-b)*(1-c))) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hQ
  have hb : Tendsto (fun k : ℕ => 1-b*Q^k) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (ht.const_mul b)
  have hc : Tendsto (fun k : ℕ => 1-c*Q^k) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (ht.const_mul c)
  first | exact (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1))))
        | (have hsimpa_aux := (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))); simp only [ratio, mul_one, div_one] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))); simp only [ratio, mul_one, div_one] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta ratio; simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))))
        | (delta mul_one; simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))))
        | (delta div_one; simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1)))))
        | simpa only [ratio, mul_one, div_one] using (tendsto_const_nhds.div (hb.mul hc) (by norm_num : (1:ℂ)*1 ≠ 0) : Tendsto (fun k => (1-b)*(1-c)/((1-b*Q^k)*(1-c*Q^k))) atTop (𝓝 (((1-b)*(1-c))/((1:ℂ)*1))))

private theorem unitBound (A Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖unitExt A Q k‖ ≤ C := by
  obtain ⟨D,hD⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (A*Q) Q hQ
  obtain ⟨E,hE⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound Q Q hQ
    (qPochhammerInfinity_ne_zero_of_norm_lt_one Q Q hQ hQ)
  have hD0 := (norm_nonneg _).trans (hD 0)
  have hE0 := (norm_nonneg _).trans (hE 0)
  refine ⟨max 1 ((1+‖A‖)*D*E), by positivity, ?_⟩
  intro k
  cases k with
  | zero => simp [unitExt, vwpContinuation]
  | succ k =>
    have hf : ‖1-A*Q^(2*(k+1))‖ ≤ 1+‖A‖ := by
      calc
        ‖1-A*Q^(2*(k+1))‖ ≤ ‖(1:ℂ)‖+‖A*Q^(2*(k+1))‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_one,norm_mul,norm_pow]
          have hpow : ‖Q‖ ^ (2 * (k+1)) ≤ 1 :=
            pow_le_one₀ (norm_nonneg Q) hQ.le
          have hmul : ‖A‖ * ‖Q‖ ^ (2 * (k+1)) ≤ ‖A‖ :=
            mul_le_of_le_one_right (norm_nonneg A) hpow
          linarith
    have hp : ‖Q‖^Nat.choose (k+1) 2 ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
    apply le_trans _ (le_max_right _ _)
    simp only [unitExt,vwpContinuation,div_eq_mul_inv,norm_mul,norm_pow,norm_neg,norm_one,one_pow,mul_one]
    calc
      _ ≤ (1+‖A‖)*D*1*E := by gcongr <;> first | exact hf | exact hD k | exact hp | exact hE (k+1)
      _ = _ := by ring

private theorem alphaBound (A b c Q : ℂ) (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ‖alpha A b c Q k‖ ≤ C := by
  obtain ⟨D,hD⟩ := (Metric.isBounded_range_of_tendsto _ (ratioLimit b c Q hQ)).exists_norm_le
  obtain ⟨E,hE0,hE⟩ := unitBound A Q hQ
  have hD' (k : ℕ) : ‖ratio b c Q k‖ ≤ D := hD _ ⟨k,rfl⟩
  have hD0 := (norm_nonneg _).trans (hD' 0)
  refine ⟨D*E, mul_nonneg hD0 hE0, ?_⟩
  intro k
  rw [alpha,norm_mul,norm_mul,norm_pow]
  have hp : ‖Q‖^k ≤ 1 := pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    _ ≤ D*1*E := by gcongr <;> first | exact hD' k | exact hp | exact hE k
    _ = _ := by ring

private theorem sq_ge (n : ℕ) : n ≤ n^2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := Nat.mul_le_mul_left (n+1) (show 1 ≤ n+1 by omega)
    simpa [pow_two] using h

private noncomputable def weight (q : ℂ) (i n : ℕ) : ℂ :=
  (-1:ℂ)^n * q^((n+i)^2)

private noncomputable def kernel (q A b c : ℂ) (i k s : ℕ) : ℂ :=
  alpha A b c (q^2) k * poch q (q^2) (k+s) * weight q i (k+s) /
    (poch (q^2) (q^2) s * poch (A*q^2) (q^2) (2*k+s))

private theorem kernelSummable (q A b c : ℂ) (i : ℕ)
    (hq : ‖q‖ < 1) (hAQ : ‖A*q^2‖ < 1) :
    Summable (fun p : ℕ × ℕ => kernel q A b c i p.1 p.2) := by
  have hQ := diskpow q hq 2 (by decide)
  obtain ⟨C,hC0,hC⟩ := alphaBound A b c (q^2) hQ
  obtain ⟨D,hD⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q^2) hQ
  obtain ⟨E,hE⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (q^2) (q^2) hQ
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hQ hQ)
  obtain ⟨F,hF⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound (A*q^2) (q^2) hQ
    (qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hAQ hQ)
  have hD0 := (norm_nonneg _).trans (hD 0)
  have hE0 := (norm_nonneg _).trans (hE 0)
  have hF0 := (norm_nonneg _).trans (hF 0)
  have hs : Summable (fun p : ℕ × ℕ => ‖q‖^p.1 * ‖q‖^p.2) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (fun _ => by positivity) (fun _ => by positivity)
  apply (hs.mul_left (C*D*E*F)).of_norm_bounded
  rintro ⟨k,s⟩
  have hp : ‖q‖^((k+s+i)^2) ≤ ‖q‖^k*‖q‖^s := by
    rw [← pow_add]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le
      ((Nat.le_add_right (k+s) i).trans (sq_ge (k+s+i)))
  simp only [kernel,weight,div_eq_mul_inv,mul_inv_rev,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  calc
    _ ≤ C*D*(‖q‖^k*‖q‖^s)*(F*E) := by
      gcongr <;> first | exact hC k | exact hD (k+s) | exact hp | exact hF (2*k+s) | exact hE s
    _ = _ := by ring

private theorem antidiagonalEq (q A b c : ℂ) (i n : ℕ)
    (hp : (∑ k ∈ Finset.range (n+1), alpha A b c (q^2) k /
      (poch (q^2) (q^2) (n-k)*poch (A*q^2) (q^2) (n+k))) =
      1/(poch (b*q^2) (q^2) n*poch (c*q^2) (q^2) n)) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, kernel q A b c i p.1 p.2) =
      poch q (q^2) n * weight q i n /
        (poch (b*q^2) (q^2) n*poch (c*q^2) (q^2) n) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    _ = (poch q (q^2) n * weight q i n) *
      (∑ k ∈ Finset.range (n+1), alpha A b c (q^2) k /
        (poch (q^2) (q^2) (n-k)*poch (A*q^2) (q^2) (n+k))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [kernel]
      rw [show k+(n-k)=n by omega, show 2*k+(n-k)=n+k by omega]
      ring
    _ = _ := by rw [hp]; ring

private noncomputable def gaA (q : ℂ) (i k : ℕ) : ℂ := (-1/q)*(q^2)^(k+i)
private noncomputable def gaB (q : ℂ) (i k : ℕ) : ℂ := (q^2)^(2*k+i)

private theorem gaA0 (q : ℂ) (hq0 : q ≠ 0) (i k : ℕ) : gaA q i k ≠ 0 := by
  unfold gaA
  exact mul_ne_zero (div_ne_zero (by norm_num) hq0) (pow_ne_zero _ (pow_ne_zero 2 hq0))

private theorem ga_num (q : ℂ) (hq0 : q ≠ 0) (i k : ℕ) :
    -gaB q i k / gaA q i k = q*(q^2)^k := by
  unfold gaA gaB
  rw [show 2*k+i=k+(k+i) by omega, pow_add]
  field_simp [hq0,pow_ne_zero (k+i) (pow_ne_zero 2 hq0)] <;> ring

private theorem ga_lower (q : ℂ) (i k : ℕ) :
    gaB q i k*q^2 = ((q^2)^i*q^2)*(q^2)^(2*k) := by
  unfold gaB
  rw [← pow_succ, ← pow_succ, ← pow_add]
  congr 1 <;> omega

private theorem ga_prod (q : ℂ) (hq0 : q ≠ 0) (i k : ℕ) :
    -gaA q i k*q^2 = (q*(q^2)^i)*(q^2)^k := by
  unfold gaA
  rw [pow_add]
  field_simp [hq0] <;> ring

private theorem rowPower (q : ℂ) (hq0 : q ≠ 0) (i k s : ℕ) :
    weight q i (k+s) = weight q i k * gaA q i k^s *
      (q^2)^RNotesQseries.triangular s := by
  have hp : q^((k+s+i)^2)*q^s =
      q^((k+i)^2)*((q^2)^(k+i))^s*(q^2)^RNotesQseries.triangular s := by
    rw [← pow_add, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    have ht := RNotesQseries.two_mul_triangular s
    nlinarith
  have hh := (eq_div_iff (pow_ne_zero s hq0)).2 hp
  unfold weight gaA
  rw [pow_add (-1 : ℂ) k s, mul_pow, div_pow, hh]
  ring

private noncomputable def rowWeight (q A b c : ℂ) (i k : ℕ) : ℂ :=
  alpha A b c (q^2) k * weight q i k *
    (poch q (q^2) k / poch (q*(q^2)^i) (q^2) k)

private noncomputable def pref (q : ℂ) (i : ℕ) : ℂ :=
  pinf (q*(q^2)^i) (q^2) / pinf ((q^2)^i*q^2) (q^2)

private theorem rowClosed (q b c : ℂ) (i k : ℕ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' s : ℕ, kernel q ((q^2)^i) b c i k s) =
      pref q i * rowWeight q ((q^2)^i) b c i k := by
  let Q := q^2
  let A := Q^i
  let x := q*Q^i
  let P := alpha A b c Q k * poch q Q k * weight q i k / poch (A*Q) Q (2*k)
  have hQ : ‖Q‖ < 1 := diskpow q hq 2 (by decide)
  have hx : ‖x‖ < 1 := mul_disk q Q hq hQ i
  have hAQ : ‖A*Q‖ < 1 := by
    change ‖Q^i*Q‖ < 1
    rw [← pow_succ]
    exact diskpow Q hQ (i+1) (by omega)
  have ht : ‖(A*Q)*Q^(2*k)‖ < 1 := mul_disk _ Q hAQ hQ _
  have hg := (RNotes.PartII.Chapter01.Entry_1_3_2.regularLocus
    (gaA q i k) (gaB q i k) Q
    ⟨hQ,gaA0 q hq0 i k,fun n => by
      change poch (gaB q i k*q^2) Q n ≠ 0
      rw [ga_lower]
      exact finiteQPoch_ne_zero_of_norm_lt_one _ Q ht hQ n⟩).2
  change (∑' s : ℕ, RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm
      (gaA q i k) (gaB q i k) Q s) =
      pinf (-gaA q i k*Q) Q/pinf (gaB q i k*Q) Q at hg
  have hrow (s : ℕ) :
      kernel q A b c i k s =
        P * RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm
          (gaA q i k) (gaB q i k) Q s := by
    change _ = P * _
    unfold kernel RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm
    simp only [poch]
    dsimp only [Q]
    rw [finiteQPoch_add q (q^2) k s, finiteQPoch_add (A*q^2) (q^2) (2*k) s,
      rowPower q hq0 i k s, ga_num q hq0, ga_lower]
    dsimp only [P,Q,A]
    simp only [poch,div_eq_mul_inv,mul_inv_rev]
    ring
  change (∑' s : ℕ, kernel q A b c i k s) = _
  calc
    _ = ∑' s : ℕ, P * RNotes.PartII.Chapter01.Entry_1_3_2.literalTerm
          (gaA q i k) (gaB q i k) Q s := tsum_congr hrow
    _ = P * (pinf (-gaA q i k*Q) Q/pinf (gaB q i k*Q) Q) := by rw [tsum_mul_left,hg]
    _ = _ := by
      have hxF := finiteQPoch_ne_zero_of_norm_lt_one x Q hx hQ k
      have hDF := finiteQPoch_ne_zero_of_norm_lt_one (A*Q) Q hAQ hQ (2*k)
      have htP := qPochhammerInfinity_ne_zero_of_norm_lt_one _ Q ht hQ
      have hN := qPochhammerInfinity_eq_finite_mul_shift x Q hQ k
      have hD := qPochhammerInfinity_eq_finite_mul_shift (A*Q) Q hQ (2*k)
      change P*(pinf (-gaA q i k*q^2) Q/pinf (gaB q i k*q^2) Q) =
        (pinf x Q/pinf (A*Q) Q) *
          (alpha A b c Q k*weight q i k*(poch q Q k/poch x Q k))
      rw [ga_prod q hq0, ga_lower]
      change P*(pinf (x*Q^k) Q/pinf ((A*Q)*Q^(2*k)) Q) = _
      simp only [pinf,poch]
      rw [hN,hD]
      dsimp only [P]
      simp only [poch]
      generalize Upstream.finiteQPoch x Q k = U at hxF ⊢
      generalize Upstream.finiteQPoch (A*Q) Q (2*k) = V at hDF ⊢
      generalize qPochhammerInfinity ((A*Q)*Q^(2*k)) Q = W at htP ⊢
      field_simp [hxF,hDF,htP] <;> ring

private theorem rawLimit (q a : ℂ) (h : Domain q a) (i : ℕ) :
    (∑' n : ℕ, poch q (q^2) n * weight q i n /
       (poch (-(a*q^i)*q^2) (q^2) n * poch (-(q^i/a)*q^2) (q^2) n)) =
      pref q i * (∑' k : ℕ, rowWeight q ((q^2)^i) (-(a*q^i)) (-(q^i/a)) i k) := by
  let Q := q^2
  let A := Q^i
  let b := -(a*q^i)
  let c := -(q^i/a)
  have hQ : ‖Q‖ < 1 := diskpow q h.1 2 (by decide)
  have hQ0 : Q ≠ 0 := pow_ne_zero _ h.2.1
  have hA0 : A ≠ 0 := pow_ne_zero _ hQ0
  have hb : b ≠ 0 := neg_ne_zero.mpr (mul_ne_zero h.2.2.1 (pow_ne_zero _ h.2.1))
  have hc : c ≠ 0 := neg_ne_zero.mpr (div_ne_zero (pow_ne_zero _ h.2.1) h.2.2.1)
  have hbc : b*c=A := by
    dsimp only [b,c,A,Q]
    rw [show (q^2)^i=(q^i)^2 by rw [← pow_mul,← pow_mul]; congr 1 <;> omega]
    field_simp [h.2.2.1] <;> ring
  have hAQ : ‖A*Q‖ < 1 := by
    change ‖Q^i*Q‖ < 1
    rw [← pow_succ]
    exact diskpow Q hQ (i+1) (by omega)
  have hbF (n : ℕ) : poch b Q n ≠ 0 := regA q a h i n
  have hcF (n : ℕ) : poch c Q n ≠ 0 := regB q a h i n
  have hbQ (n : ℕ) : poch (b*Q) Q n ≠ 0 := by
    have hh := regA q a h (i+2) n
    rw [pow_add] at hh
    simpa only [b,Q,neg_mul,mul_assoc] using hh
  have hcQ (n : ℕ) : poch (c*Q) Q n ≠ 0 := by
    have hh := regB q a h (i+2) n
    rw [pow_add] at hh
    simpa only [c,Q,div_eq_mul_inv,neg_mul,mul_assoc,mul_left_comm,mul_comm] using hh
  have hs := kernelSummable q A b c i h.1 hAQ
  change (∑' n : ℕ, poch q Q n*weight q i n/(poch (b*Q) Q n*poch (c*Q) Q n)) =
    pref q i * (∑' k : ℕ, rowWeight q A b c i k)
  calc
    _ = ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, kernel q A b c i p.1 p.2 := by
      apply tsum_congr
      intro n
      exact (antidiagonalEq q A b c i n
        (seedPair A b c Q hQ hQ0 hA0 hb hc hbc hAQ hbF hcF hbQ hcQ n
          (extPair_pow Q hQ hQ0 i n))).symm
    _ = ∑' p : ℕ × ℕ, kernel q A b c i p.1 p.2 :=
      (RNotes.PartII.Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hs).symm
    _ = ∑' k : ℕ, ∑' s : ℕ, kernel q A b c i k s := hs.tsum_prod
    _ = ∑' k : ℕ, pref q i * rowWeight q A b c i k := by
      apply tsum_congr
      intro k
      exact rowClosed q b c i k h.1 h.2.1
    _ = _ := tsum_mul_left

private noncomputable def H (a : ℂ) : ℂ := (1+1/a)*(1+a)
private noncomputable def R (a x : ℂ) : ℂ := H a/((1+a*x)*(1+x/a))
private noncomputable def pos (q a : ℂ) (n : ℕ) : ℂ :=
  q^RNotesQseries.triangular n * R a (q^n)
private noncomputable def paired (q a : ℂ) (n : ℕ) : ℂ := (1+q^n)*pos q a n
private noncomputable def bilat (q a : ℂ) (n : ℤ) : ℂ :=
  H a*q^(n*(n+1)/2)/((1+a*q^n)*(1+q^n/a))
private noncomputable def C (q : ℂ) : ℂ := pinf q (q^2)/pinf (q^2) (q^2)
private noncomputable def E (q a : ℂ) : ℂ :=
  ∑' n : ℕ, (-1:ℂ)^n*poch q (q^2) n*q^(n^2)/
    (poch (-(a*q^2)) (q^2) n*poch (-(q^2/a)) (q^2) n)
private noncomputable def O (q a : ℂ) : ℂ :=
  ∑' n : ℕ, (-1:ℂ)^n*poch q (q^2) n*q^((n+1)^2)/
    (poch (-(a*q)) (q^2) (n+1)*poch (-(q/a)) (q^2) (n+1))
private noncomputable def X (q a : ℂ) : ℂ :=
  pinf q (q^2)*ramPhi (-q)/(pinf (-(a*q)) q*pinf (-(q/a)) q)

private theorem combinedPower (q : ℂ) (i k : ℕ) :
    (q^2)^k*((-1:ℂ)^k*(q^2)^Nat.choose k 2)*weight q i k =
      q^(k^2+k+(k+i)^2) := by
  have ht := RNotesQseries.two_mul_triangular k
  change 2*(k*(k+1)/2)=k*(k+1) at ht
  rw [RNotes.forward_triangular_eq_choose_add] at ht
  have hex : 2*(k+Nat.choose k 2)=k^2+k := by nlinarith
  have hpow : (q^2)^k*(q^2)^Nat.choose k 2=q^(k^2+k) := by
    rw [← pow_add,← pow_mul,hex]
  have hsign : (-1:ℂ)^k*(-1:ℂ)^k=1 := by rw [← mul_pow]; norm_num
  unfold weight
  calc
    _ = ((-1:ℂ)^k*(-1:ℂ)^k)*((q^2)^k*(q^2)^Nat.choose k 2)*q^((k+i)^2) := by ring
    _ = _ := by rw [hsign,one_mul,hpow,← pow_add]

private theorem triEven (k : ℕ) :
    RNotesQseries.triangular (2*k)=k^2+k+k^2 := by
  have h := RNotesQseries.two_mul_triangular (2*k)
  nlinarith
private theorem triOdd (k : ℕ) :
    RNotesQseries.triangular (2*k+1)=k^2+k+(k+1)^2 := by
  have h := RNotesQseries.two_mul_triangular (2*k+1)
  nlinarith

private theorem extEven (Q : ℂ) (hQ : ‖Q‖ < 1) (k : ℕ) :
    unitExt 1 Q (k+1) = (1+Q^(k+1))*((-1:ℂ)^(k+1)*Q^Nat.choose (k+1) 2) := by
  have hp := finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ k
  have hf := one_sub_ne _ (diskpow Q hQ (k+1) (by omega))
  unfold unitExt
  simp only [vwpContinuation,one_mul,poch]
  rw [Upstream.finiteQPoch_succ Q Q k, ← pow_succ' Q k]
  have he : Q^(2*(k+1))=(Q^(k+1))^2 := by rw [← pow_mul]; congr 1 <;> omega
  rw [he]
  generalize Upstream.finiteQPoch Q Q k = P at hp ⊢
  generalize Q^(k+1) = Z at hf ⊢
  field_simp [hp,hf] <;> ring

private theorem extOdd (Q : ℂ) (hQ : ‖Q‖ < 1) (k : ℕ) :
    unitExt Q Q k = ((1-Q*Q^(2*k))/(1-Q))*((-1:ℂ)^k*Q^Nat.choose k 2) := by
  rw [unitExt_eq Q Q (one_sub_ne Q hQ)]
  unfold classicalUnitAlpha
  have hp := finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ k
  have hf := one_sub_ne Q hQ
  generalize Upstream.finiteQPoch Q Q k = P at hp ⊢
  field_simp [hf,hp] <;> ring

private theorem rowEven_zero (q a : ℂ) (h : Domain q a) :
    rowWeight q 1 (-a) (-(1/a)) 0 0=1 := by
  have h1 := plusA q a h 0
  have h2 := plusB q a h 0
  simp only [zpow_zero,mul_one] at h1 h2
  have h2' : 1+a⁻¹ ≠ 0 := by simpa only [one_div] using h2
  norm_num [rowWeight,alpha,ratio,unitExt,vwpContinuation,weight,poch,
    Upstream.finiteQPoch_zero,h1,h2,h2',one_div] <;>
    simp [h1,h2,h2']

private theorem rowEven_succ (q a : ℂ) (h : Domain q a) (k : ℕ) :
    rowWeight q 1 (-a) (-(1/a)) 0 (k+1)=paired q a (2*(k+1)) := by
  have hQ := diskpow q h.1 2 (by decide)
  let j := k+1
  have hp := finiteQPoch_ne_zero_of_norm_lt_one q (q^2) h.1 hQ j
  have hratio : ratio (-a) (-(1/a)) (q^2) j=R a (q^(2*j)) := by
    unfold ratio R H
    rw [pow_mul]
    simp only [sub_neg_eq_add,neg_mul]
    ring
  change rowWeight q 1 (-a) (-(1/a)) 0 j = paired q a (2*j)
  unfold rowWeight alpha
  rw [hratio, show unitExt 1 (q^2) j =
    (1+(q^2)^j)*((-1:ℂ)^j*(q^2)^Nat.choose j 2) from extEven _ hQ k]
  simp only [pow_zero,mul_one,div_self hp]
  calc
    _ = (1+(q^2)^j)*R a (q^(2*j))*
      ((q^2)^j*((-1:ℂ)^j*(q^2)^Nat.choose j 2)*weight q 0 j) := by ring
    _ = _ := by
      rw [combinedPower,Nat.add_zero,← triEven]
      unfold paired pos
      rw [pow_mul q 2 j]
      ring

private theorem prefZero (q : ℂ) : pref q 0 = C q := by simp [pref,C]

private theorem prefOne (q : ℂ) (hq : ‖q‖ < 1) :
    pref q 1 = C q*(1-q^2)/(1-q) := by
  have hQ := diskpow q hq 2 (by decide)
  have hq4 : ‖q^2*q^2‖ < 1 := by simpa only [pow_two] using diskpow (q^2) hQ 2 (by decide)
  unfold pref C
  simp only [pow_one,pinf]
  rw [qPochhammerInfinity_one_step q (q^2) hQ,
      qPochhammerInfinity_one_step (q^2) (q^2) hQ]
  field_simp [one_sub_ne q hq,one_sub_ne (q^2) hQ,
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hq4 hQ] <;> ring

private theorem rowOdd (q a : ℂ) (h : Domain q a) (k : ℕ) :
    (H a/((1+a*q)*(1+q/a))) * pref q 1 *
      rowWeight q (q^2) (-(a*q)) (-(q/a)) 1 k =
      C q * paired q a (2*k+1) := by
  have hQ := diskpow q h.1 2 (by decide)
  let x := q*(q^2)^k
  have hx : ‖x‖ < 1 := mul_disk q (q^2) h.1 hQ k
  have hxpow : q^(2*k+1)=x := by rw [pow_succ',pow_mul]
  have hqQ : ‖q*q^2‖ < 1 := by simpa only [pow_one] using mul_disk q (q^2) h.1 hQ 1
  have hs := shiftRatio q (q^2) k (one_sub_ne x hx)
    (finiteQPoch_ne_zero_of_norm_lt_one _ _ hqQ hQ k)
  change poch q (q^2) k / poch (q*q^2) (q^2) k = (1-q)/(1-x) at hs
  have hratio : ratio (-(a*q)) (-(q/a)) (q^2) k =
      (1+a*q)*(1+q/a)/((1+a*x)*(1+x/a)) := by
    unfold ratio
    simp only [sub_neg_eq_add,neg_mul]
    dsimp only [x]
    ring
  have hfac : 1-q^2*(q^2)^(2*k)=(1-x)*(1+x) := by
    dsimp only [x]
    rw [show (q^2)^(2*k)=((q^2)^k)^2 by
      rw [show 2*k=k*2 by omega, pow_mul]]
    ring
  have ha1 := plusA q a h 1
  have hb1 := plusB q a h 1
  simp only [zpow_one] at ha1 hb1
  have ha2 : 1+a*x ≠ 0 := by
    rw [← hxpow]
    simpa only [zpow_natCast] using plusA q a h ((2*k+1:ℕ):ℤ)
  have hb2 : 1+x/a ≠ 0 := by
    rw [← hxpow]
    simpa only [zpow_natCast] using plusB q a h ((2*k+1:ℕ):ℤ)
  rw [prefOne q h.1,rowWeight,alpha,hratio,extOdd (q^2) hQ]
  simp only [pow_one]
  rw [hs,hfac]
  calc
    _ = C q*(1+x)*R a x*
        ((q^2)^k*((-1:ℂ)^k*(q^2)^Nat.choose k 2)*weight q 1 k) := by
      unfold R
      have hxn := one_sub_ne x hx
      generalize x = y at ha2 hb2 hxn ⊢
      field_simp [ha1,hb1,ha2,hb2,one_sub_ne q h.1,one_sub_ne (q^2) hQ,hxn] <;> ring
    _ = _ := by
      rw [combinedPower,← triOdd]
      unfold paired pos
      rw [hxpow]
      ring

private theorem posLimit (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun n : ℕ => R a (q^n)) atTop (𝓝 (H a)) := by
  have h := ratioLimit (-a) (-(1/a)) q hq
  have he (n : ℕ) : ratio (-a) (-(1/a)) q n=R a (q^n) := by
    unfold ratio R H
    simp only [sub_neg_eq_add,neg_mul]
    ring
  have he' : ratio (-a) (-(1/a)) q = (fun n : ℕ => R a (q^n)) := funext he
  rw [he'] at h
  simpa only [H, sub_neg_eq_add,mul_comm] using h

private theorem posSummable (q a : ℂ) (hq : ‖q‖ < 1) : Summable (pos q a) :=
  summable_pow_mul_of_tendsto hq (fun n => by
    change n ≤ n*(n+1)/2
    rw [RNotes.forward_triangular_eq_choose_add]
    omega) (posLimit q a hq)

private theorem negSummable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => q^n*pos q a n) := by
  apply (posSummable q a hq).norm.of_norm_bounded
  intro n
  rw [norm_mul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg q) hq.le)

private theorem pairedSummable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (paired q a) := by
  apply ((posSummable q a hq).add (negSummable q a hq)).congr
  intro n
  unfold paired
  ring

private theorem posZero (q a : ℂ) (h : Domain q a) : pos q a 0=1 := by
  have ha := plusA q a h 0
  have hb := plusB q a h 0
  simp only [zpow_zero,mul_one] at ha hb
  unfold pos R H
  norm_num [RNotesQseries.triangular] <;> field_simp [ha,hb] <;> ring

private theorem bilat_pos (q a : ℂ) (n : ℕ) : bilat q a (n:ℤ)=pos q a n := by
  unfold bilat pos R
  change H a*q^thetaForwardInteger (n:ℤ)/((1+a*q^(n:ℤ))*(1+q^(n:ℤ)/a)) = _
  rw [← thetaForwardExponent_cast,zpow_natCast,thetaForwardExponent_natCast,zpow_natCast]
  change _ = q^(n*(n+1)/2)*(H a/((1+a*q^n)*(1+q^n/a)))
  ring

private theorem bilat_neg (q a : ℂ) (h : Domain q a) (n : ℕ) :
    bilat q a (-(n:ℤ))=q^n*pos q a n := by
  have hx : q^n ≠ 0 := pow_ne_zero _ h.2.1
  have ha := h.2.2.1
  have hd : (1+a*(q^n)⁻¹)*(1+(q^n)⁻¹/a) =
    ((1+a*q^n)*(1+q^n/a))/(q^n)^2 := by field_simp [hx,ha] <;> ring
  have hp : q^(n*(n-1)/2)*(q^n)^2=q^n*q^RNotesQseries.triangular n := by
    rw [← pow_mul,← pow_add,← pow_add]
    congr 1
    change n*(n-1)/2+n*2=n+n*(n+1)/2
    rw [RNotes.forward_triangular_eq_choose_add, Nat.choose_two_right]
    omega
  unfold bilat pos R
  change H a*q^thetaForwardInteger (-(n:ℤ))/((1+a*q^(-(n:ℤ)))*(1+q^(-(n:ℤ))/a)) = _
  rw [← thetaForwardExponent_cast,zpow_natCast,thetaForwardExponent_neg_natCast,
    zpow_neg,zpow_natCast,hd,div_div_eq_mul_div]
  calc
    _ = H a*(q^(n*(n-1)/2)*(q^n)^2)/((1+a*q^n)*(1+q^n/a)) := by ring
    _ = _ := by rw [hp]; ring

private theorem bilatSplit (q a : ℂ) (h : Domain q a) :
    (∑' n : ℤ, bilat q a n) =
      (1+∑' k : ℕ, paired q a (2*(k+1))) + (∑' k : ℕ, paired q a (2*k+1)) := by
  have hp := posSummable q a h.1
  have hn : Summable (fun n : ℕ => q^(n+1)*pos q a (n+1)) :=
    (summable_nat_add_iff 1).2 (negSummable q a h.1)
  have heq : bilat q a = Int.rec (motive := fun _ => ℂ) (pos q a)
      (fun n => q^(n+1)*pos q a (n+1)) := by
    funext n
    cases n with
    | ofNat n => exact bilat_pos q a n
    | negSucc n => first | exact bilat_neg q a h (n+1) | (have hsimpa_aux := bilat_neg q a h (n+1); simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := bilat_neg q a h (n+1); simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using bilat_neg q a h (n+1)) | simpa only [Int.negSucc_eq] using bilat_neg q a h (n+1)
  have ht : Summable (fun n : ℕ => pos q a (n+1)) := (summable_nat_add_iff 1).2 hp
  let g : ℕ → ℂ := fun n => paired q a (n+1)
  have hg : Summable g := (summable_nat_add_iff 1).2 (pairedSummable q a h.1)
  have hge : Summable (fun k : ℕ => g (2*k)) := hg.comp_injective (fun _ _ he => by omega)
  have hgo : Summable (fun k : ℕ => g (2*k+1)) := hg.comp_injective (fun _ _ he => by omega)
  have hsplit := tsum_even_add_odd (f := g) hge hgo
  have hcomb : (∑' n : ℕ, (pos q a (n+1)+q^(n+1)*pos q a (n+1))) =
      ∑' n : ℕ, g n := by
    apply tsum_congr
    intro n
    unfold g paired
    ring
  have hgo' : (∑' k : ℕ, g (2*k+1))=∑' k : ℕ, paired q a (2*(k+1)) := by
    apply tsum_congr
    intro k
    unfold g
    rw [show 2*k+1+1=2*(k+1) by omega]
  rw [heq,tsum_int_rec hp hn,hp.tsum_eq_zero_add,posZero q a h,add_assoc,← ht.tsum_add hn,hcomb,
    ← hsplit,hgo']
  unfold g
  ring

private theorem evenValue (q a : ℂ) (h : Domain q a) :
    E q a=C q*(1+∑' k : ℕ, paired q a (2*(k+1))) := by
  have hr := rawLimit q a h 0
  have hl : (∑' n : ℕ, poch q (q^2) n*weight q 0 n/
      (poch (-(a*q^0)*q^2) (q^2) n*poch (-(q^0/a)*q^2) (q^2) n)) = E q a := by
    unfold E
    apply tsum_congr
    intro n
    simp only [weight,pow_zero,mul_one,Nat.add_zero,neg_mul]
    rw [show (1/a)*q^2=q^2/a by ring]
    ring
  rw [hl,prefZero] at hr
  simp only [pow_zero,mul_one] at hr
  have htail : Summable (fun k : ℕ => rowWeight q 1 (-a) (-(1/a)) 0 (k+1)) := by
    have hinj : Function.Injective (fun k : ℕ => 2*(k+1)) := by
      intro u v huv
      change 2*(u+1)=2*(v+1) at huv
      omega
    have hs' : Summable (fun k : ℕ => paired q a (2*(k+1))) :=
      (pairedSummable q a h.1).comp_injective hinj
    apply hs'.congr
    intro k
    exact (rowEven_succ q a h k).symm
  have hs : Summable (rowWeight q 1 (-a) (-(1/a)) 0) := (summable_nat_add_iff 1).1 htail
  rw [hr,hs.tsum_eq_zero_add,rowEven_zero q a h]
  congr 2
  exact tsum_congr (rowEven_succ q a h)

private theorem oddValue (q a : ℂ) (h : Domain q a) :
    H a*O q a=C q*(∑' k : ℕ, paired q a (2*k+1)) := by
  have ha1 := plusA q a h 1
  have hb1 := plusB q a h 1
  simp only [zpow_one] at ha1 hb1
  have hr := rawLimit q a h 1
  simp only [pow_one] at hr
  have hl : (∑' n : ℕ, poch q (q^2) n*weight q 1 n/
      (poch (-(a*q)*q^2) (q^2) n*poch (-(q/a)*q^2) (q^2) n)) =
      ((1+a*q)*(1+q/a))*O q a := by
    unfold O
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have haHead : poch (-(a*q)) (q^2) (n+1) =
        (1- -(a*q))*poch (-(a*q)*q^2) (q^2) n :=
      finiteQPoch_succ_head (-(a*q)) (q^2) n
    have hbHead : poch (-(q/a)) (q^2) (n+1) =
        (1- -(q/a))*poch (-(q/a)*q^2) (q^2) n :=
      finiteQPoch_succ_head (-(q/a)) (q^2) n
    rw [haHead,hbHead]
    have hA : poch (-(a*q)*q^2) (q^2) n ≠ 0 := by
      simpa only [show (3:ℕ)=1+2 by decide,pow_add,pow_one,neg_mul,mul_assoc] using regA q a h 3 n
    have hB : poch (-(q/a)*q^2) (q^2) n ≠ 0 := by
      simpa only [show (3:ℕ)=1+2 by decide,pow_add,pow_one,div_eq_mul_inv,neg_mul,mul_assoc,mul_left_comm,mul_comm] using regB q a h 3 n
    simp only [weight,sub_neg_eq_add]
    have hcoeff : (1+a*q)*(1+q/a) ≠ 0 := mul_ne_zero ha1 hb1
    have hbase :
        poch (-(a*q)*q^2) (q^2) n *
          poch (-(q/a)*q^2) (q^2) n ≠ 0 := mul_ne_zero hA hB
    have htotal :
        ((1+a*q)*(1+q/a)) *
          (poch (-(a*q)*q^2) (q^2) n *
            poch (-(q/a)*q^2) (q^2) n) ≠ 0 :=
      mul_ne_zero hcoeff hbase
    have hdenom :
        ((1+a*q)*poch (-(a*q)*q^2) (q^2) n) *
            ((1+q/a)*poch (-(q/a)*q^2) (q^2) n) =
          ((1+a*q)*(1+q/a)) *
            (poch (-(a*q)*q^2) (q^2) n *
              poch (-(q/a)*q^2) (q^2) n) := by ring
    rw [hdenom]
    have hmuldiv :
        ((1+a*q)*(1+q/a)) *
            (((-1:ℂ)^n * poch q (q^2) n * q^((n+1)^2)) /
              (((1+a*q)*(1+q/a)) *
                (poch (-(a*q)*q^2) (q^2) n *
                  poch (-(q/a)*q^2) (q^2) n))) =
          (((1+a*q)*(1+q/a)) *
            ((-1:ℂ)^n * poch q (q^2) n * q^((n+1)^2))) /
              (((1+a*q)*(1+q/a)) *
                (poch (-(a*q)*q^2) (q^2) n *
                  poch (-(q/a)*q^2) (q^2) n)) := by
      simp only [div_eq_mul_inv]
      ring
    rw [hmuldiv]
    apply (div_eq_div_iff hbase htotal).2
    ring
  rw [hl] at hr
  have hh := congrArg (fun z : ℂ => (H a/((1+a*q)*(1+q/a)))*z) hr
  have hh' : H a*O q a =
      (H a/((1+a*q)*(1+q/a)))*pref q 1*
        (∑' k : ℕ, rowWeight q (q^2) (-(a*q)) (-(q/a)) 1 k) := by
    calc
      _ = (H a/((1+a*q)*(1+q/a)))*(((1+a*q)*(1+q/a))*O q a) := by
        field_simp [ha1,hb1] <;> ring
      _ = _ := by rw [hr]; ring
  calc
    _ = _ := hh'
    _ = ∑' k : ℕ, (H a/((1+a*q)*(1+q/a)))*pref q 1*
        rowWeight q (q^2) (-(a*q)) (-(q/a)) 1 k := by rw [tsum_mul_left]
    _ = ∑' k : ℕ, C q*paired q a (2*k+1) := tsum_congr (rowOdd q a h)
    _ = _ := tsum_mul_left

private theorem differenceValue (q a : ℂ) (h : Domain q a) :
    E q a-H a*O q a=X q a := by
  have hhead := plusA q a h 0
  simp only [zpow_zero,mul_one] at hhead
  have hp := RNotes.PartI.Chapter12.Entry_12_3_2.entry_12_3_2 q a h
  have he : E q a=(1+a)*(∑' n : ℕ, (-1:ℂ)^n*poch q (q^2) n*q^(n^2)/
      (poch (-a) (q^2) (n+1)*poch (-(q^2/a)) (q^2) n)) := by
    unfold E
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    have haHead : poch (-a) (q^2) (n+1) =
        (1- -a)*poch ((-a)*q^2) (q^2) n := finiteQPoch_succ_head (-a) (q^2) n
    rw [haHead]
    simp only [neg_mul,sub_neg_eq_add]
    field_simp [hhead,regA q a h 2 n,regB q a h 2 n] <;> ring
  have hpHead : pinf (-a) q = (1- -a)*pinf ((-a)*q) q :=
    qPochhammerInfinity_one_step (-a) q h.1
  rw [hpHead,neg_mul,sub_neg_eq_add] at hp
  change _ - (1+1/a)*O q a =
    pinf q (q^2)*ramPhi (-q)/((1+a)*pinf (-(a*q)) q*pinf (-(q/a)) q) at hp
  have hh := congrArg (fun z : ℂ => (1+a)*z) hp
  try dsimp only at hh
  rw [mul_sub, ← he] at hh
  unfold H X
  calc
    _ = (1+a)*(pinf q (q^2)*ramPhi (-q)/
      ((1+a)*pinf (-(a*q)) q*pinf (-(q/a)) q)) := by
      convert hh using 1 <;> (try rfl) <;> ring
    _ = _ := by field_simp [hhead,regInfA q a h,regInfB q a h] <;> ring

private theorem scalarFinish (e o c b0 b1 x : ℂ)
    (he : e=c*b0) (ho : o=c*b1) (hd : e-o=x) : e=c/2*(b0+b1)+x/2 := by
  linear_combination (he+ho+hd)/2

/-- Entry 12.3.4, (12.3.7). -/
theorem entry_12_3_4 (q a : ℂ) (h : Domain q a) :
    (∑' n : ℕ, (-1 : ℂ) ^ n * poch q (q ^ 2) n * q ^ (n ^ 2) /
        (poch (-(a * q ^ 2)) (q ^ 2) n * poch (-(q ^ 2 / a)) (q ^ 2) n)) =
      pinf q (q ^ 2) / (2 * pinf (q ^ 2) (q ^ 2)) *
          (∑' n : ℤ, (1 + 1 / a) * (1 + a) * q ^ (n * (n + 1) / 2) /
            ((1 + a * q ^ n) * (1 + q ^ n / a))) +
        pinf q (q ^ 2) * ramPhi (-q) / (2 * pinf (-(a * q)) q * pinf (-(q / a)) q) := by
  have he := evenValue q a h
  have ho := oddValue q a h
  have hd := differenceValue q a h
  have hf := scalarFinish (E q a) (H a*O q a) (C q) _ _ (X q a) he ho hd
  rw [← bilatSplit q a h] at hf
  change E q a = pinf q (q^2)/(2*pinf (q^2) (q^2))*(∑' n : ℤ, bilat q a n) +
    pinf q (q^2)*ramPhi (-q)/(2*pinf (-(a*q)) q*pinf (-(q/a)) q)
  unfold C X at hf
  convert hf using 1 <;> (try rfl) <;> ring

end RNotes.PartI.Chapter12.Entry_12_3_4


