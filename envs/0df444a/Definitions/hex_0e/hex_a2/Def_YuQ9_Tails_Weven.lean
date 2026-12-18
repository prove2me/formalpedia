-- Prove2me | Definitions.hex_0e.hex_a2.Def_YuQ9_Tails_Weven
-- name    : YuQ9_Tails_Weven
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:29:35.539463+00:00
-- url     : https://prove2.me/theorems/0ea2c174-8c7a-52b2-93af-a26ffcc810bf
-- title:
--   YuQ9.Tails.Weven: verbatim lift of upstream YuQ9/Tails/Weven.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Tails/Weven.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 20 public constants, 3 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 563-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_1f.hex_13.Def_YuQ9_Tails_Gaussian
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Tails.Weven`: The 4-Line Exact Even-Degree Spectral Cap `W_even(c)` (Section 5.5)

Formalizes Theorem 5.5 (`thm:weven`) and all three degree-2 spectral rows of Section 5.5 of
`refs/yu_q9_end_to_end_proof.tex` (matching `weven_rhs_arb` in `exact_q9.py`):

1. Even-degree spectral weight `W_even c := ∑_{|S| ≥ 2 even} ĉ(S)²` and even/odd decomposition
   `c = cEven c + cOdd c` with `E[(cEven c)²] = W_even c` (when `E[c] = 0`) and Parseval cap
   `W_even c ≤ 1 - β - v`.
2. **Step 1 (Pointwise budget):** For `c ∈ {-1, 0, +1}`, `I := (cEven c)²` satisfies
   `0 ≤ I ≤ 1` and `I + |cOdd c| ≤ 1`, giving `E[I |Y|] ≤ E[|Y|] - v`.
3. **Step 2 (Elementary exponential bound):** For all `u ≥ 0`, `1 - exp(-u²/2) ≤ u / 2`, giving
   `W_even c ≤ (E[|Y|] - v) / (2 σ) + E[exp(-Y² / (2 σ²))]`.
4. **Step 3 (Cosine domination & Hubbard–Stratonovich):** `cos x ≤ exp(-x²/2)` on `[-π/2, π/2]`,
   giving `E[exp(-Y² / (2 σ²))] ≤ σ / √(σ² + v) + 2 Φ(-π σ / (2 B))`.
5. **Theorem 5.5 (`weven_cap`)**, box-uniform maximizer of `α_max √v - v` on `[V_lo, V_hi]`, and
   all three pure degree-2 spectral rows (`weven_spectral_row1`, `weven_spectral_row2`,
   `weven_spectral_row3`) valid for all `r ∈ [0, r₀]`.
-/

namespace YuQ9.Tails

open MeasureTheory Set Filter Finset QStab QStab.HC
open scoped Topology

/-! ## 1. Even-Degree Fourier Weight and Even/Odd Decomposition -/

section EvenOdd

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Even-degree Fourier weight `W_even(c) = ∑_{|S| ≥ 2 even} ĉ(S)²`. -/
noncomputable def W_even (c : (ι → Bool) → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card ∧ Even S.card), fc c S ^ 2

/-- Even part `c^even(z) = (c(z) + c(-z)) / 2`. -/
noncomputable def cEven (c : (ι → Bool) → ℝ) (z : ι → Bool) : ℝ :=
  (c z + c (fun i => !z i)) / 2

/-- Odd part `c^odd(z) = (c(z) - c(-z)) / 2`. -/
noncomputable def cOdd (c : (ι → Bool) → ℝ) (z : ι → Bool) : ℝ :=
  (c z - c (fun i => !z i)) / 2

omit [Fintype ι] [DecidableEq ι] in
lemma chi_neg (S : Finset ι) (z : ι → Bool) :
    chi S (fun i => !z i) = (-1 : ℝ) ^ S.card * chi S z := by
  unfold chi
  have hsgn : ∀ b : Bool, sgn (!b) = (-1 : ℝ) * sgn b := fun b => by cases b <;> simp [sgn]
  simp_rw [hsgn, Finset.prod_mul_distrib, Finset.prod_const]

lemma fc_comp_not (c : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (fun z => c (fun i => !z i)) S = (-1 : ℝ) ^ S.card * fc c S := by
  unfold fc
  have h1 := E_comp_not (fun z : ι → Bool => c (fun i => !z i) * chi S z)
  rw [← h1]
  have hrew : (fun z : ι → Bool => c (fun i => !(!z i)) * chi S (fun i => !z i)) =
      fun z => (-1 : ℝ) ^ S.card * (c z * chi S z) := by
    funext z
    simp only [Bool.not_not, chi_neg]
    ring
  rw [hrew, E_smul]

lemma fc_cEven (c : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (cEven c) S = if Even S.card then fc c S else 0 := by
  change E (fun z => (c z + c (fun i => !z i)) / 2 * chi S z) = _
  have hrew : (fun z : ι → Bool => (c z + c (fun i => !z i)) / 2 * chi S z) =
      fun z => (1 / 2 : ℝ) * (c z * chi S z + c (fun i => !z i) * chi S z) :=
    funext fun z => by ring
  rw [hrew, E_smul, E_add]
  change (1 / 2 : ℝ) * (fc c S + fc (fun z => c (fun i => !z i)) S) = _
  rw [fc_comp_not]
  by_cases he : Even S.card
  · rw [if_pos he, he.neg_one_pow]; ring
  · rw [if_neg he, (Nat.not_even_iff_odd.mp he).neg_one_pow]; ring

lemma fc_cOdd (c : (ι → Bool) → ℝ) (S : Finset ι) :
    fc (cOdd c) S = if Odd S.card then fc c S else 0 := by
  change E (fun z => (c z - c (fun i => !z i)) / 2 * chi S z) = _
  have hrew : (fun z : ι → Bool => (c z - c (fun i => !z i)) / 2 * chi S z) =
      fun z => (1 / 2 : ℝ) * (c z * chi S z + (-1 : ℝ) * (c (fun i => !z i) * chi S z)) :=
    funext fun z => by ring
  rw [hrew, E_smul, E_add, E_smul]
  change (1 / 2 : ℝ) * (fc c S + (-1 : ℝ) * fc (fun z => c (fun i => !z i)) S) = _
  rw [fc_comp_not]
  by_cases ho : Odd S.card
  · rw [if_pos ho, ho.neg_one_pow]; ring
  · have he : Even S.card := Nat.not_odd_iff_even.mp ho
    rw [if_neg ho, he.neg_one_pow]; ring

/-- When `E[c] = 0`, `E[(c^even)²] = W_even(c)`. -/
theorem E_cEven_sq_eq_W_even {c : (ι → Bool) → ℝ} (hbal : E c = 0) :
    E (fun z => cEven c z ^ 2) = W_even c := by
  have hsq : (fun z => cEven c z ^ 2) = fun z => cEven c z * cEven c z := funext fun z => sq _
  rw [hsq, plancherel]
  unfold W_even
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_cEven]
  by_cases he : Even S.card
  · rw [if_pos he]
    by_cases h2 : 2 ≤ S.card
    · rw [if_pos ⟨h2, he⟩]; ring
    · rw [if_neg (fun h => h2 h.1)]
      have hc0 : S.card = 0 := by
        obtain ⟨k, hk⟩ := he; omega
      rw [Finset.card_eq_zero.mp hc0, hfc0]; ring
  · rw [if_neg he, if_neg (fun h => he h.2)]; ring

/-- Trivial Parseval cap: `W_even(c) ≤ 1 - β - v` whenever `E[c] = 0`, `E[c²] = 1 - β`,
and `v = ∑ ĉ({i})²`. -/
theorem W_even_le_parseval {c : (ι → Bool) → ℝ} {β : ℝ}
    (_hbal : E c = 0) (hc2 : E (fun z => c z ^ 2) = 1 - β) :
    W_even c ≤ 1 - β - pow_sum (fun i => fc c {i}) 2 := by
  have hpars : ∑ S : Finset ι, fc c S ^ 2 = 1 - β := by
    have h := plancherel c c
    have hsq : (fun z => c z * c z) = fun z => c z ^ 2 := funext fun z => (sq _).symm
    rw [hsq, hc2] at h
    have hsum : ∑ S : Finset ι, fc c S * fc c S = ∑ S : Finset ι, fc c S ^ 2 :=
      Finset.sum_congr rfl fun S _ => (sq _).symm
    linarith
  set Ev : Finset (Finset ι) := (Finset.univ : Finset (Finset ι)).filter (fun S => 2 ≤ S.card ∧ Even S.card)
  set One : Finset (Finset ι) := (Finset.univ : Finset ι).powersetCard 1
  have hdisj : Disjoint Ev One := by
    rw [Finset.disjoint_left]
    intro S hS1 hS2
    simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hS1
    simp only [One, Finset.mem_powersetCard] at hS2
    omega
  have hW1 : pow_sum (fun i => fc c {i}) 2 = ∑ S ∈ One, fc c S ^ 2 := by
    unfold pow_sum; simp [One, Finset.powersetCard_one]
  have hle : ∑ S ∈ Ev ∪ One, fc c S ^ 2 ≤ ∑ S : Finset ι, fc c S ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  rw [Finset.sum_union hdisj, ← hW1, hpars] at hle
  unfold W_even
  linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Step 1 of Theorem 5.5: pointwise budget `I + |c^odd| ≤ 1` for `c ∈ {-1, 0, +1}`. -/
lemma cEven_sq_add_abs_cOdd_le_one {c : (ι → Bool) → ℝ}
    (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) (z : ι → Bool) :
    cEven c z ^ 2 + |cOdd c z| ≤ 1 ∧ 0 ≤ cEven c z ^ 2 ∧ cEven c z ^ 2 ≤ 1 := by
  unfold cEven cOdd
  rcases hc z with h1 | h1 | h1 <;> rcases hc (fun i => !z i) with h2 | h2 | h2 <;>
    rw [h1, h2] <;> norm_num

/-- `E[c^odd · Y] = v = ∑ ĉ({i})²` for `Y = radSum (fun i => fc c {i})`. -/
lemma E_cOdd_mul_Y (c : (ι → Bool) → ℝ) :
    E (fun z => cOdd c z * radSum (fun i => fc c {i}) z) = pow_sum (fun i => fc c {i}) 2 := by
  unfold radSum pow_sum
  have hrew : (fun z : ι → Bool => cOdd c z * ∑ i, fc c {i} * sgn (z i)) =
      fun z => ∑ i : ι, fc c {i} * (cOdd c z * chi {i} z) := by
    funext z; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [chi_singleton]; ring
  rw [hrew, E_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [E_smul]
  change fc c {i} * fc (cOdd c) {i} = fc c {i} ^ 2
  rw [fc_cOdd, Finset.card_singleton, if_pos odd_one]; ring

/-- Step 1 expectation consequence: `E[(c^even)² |Y|] ≤ E[|Y|] - v`. -/
theorem E_cEven_sq_mul_abs_Y_le {c : (ι → Bool) → ℝ}
    (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) :
    let Y := radSum (fun i => fc c {i})
    let v := pow_sum (fun i => fc c {i}) 2
    E (fun z => cEven c z ^ 2 * |Y z|) ≤ E (fun z => |Y z|) - v := by
  intro Y v
  have hv : v = E (fun z => cOdd c z * Y z) := (E_cOdd_mul_Y c).symm
  have h1 : E (fun z => cOdd c z * Y z) ≤ E (fun z => |cOdd c z| * |Y z|) :=
    E_mono fun z => by rw [← abs_mul]; exact le_abs_self _
  have h2 : E (fun z => |cOdd c z| * |Y z|) ≤ E (fun z => (1 - cEven c z ^ 2) * |Y z|) :=
    E_mono fun z => mul_le_mul_of_nonneg_right (by linarith [(cEven_sq_add_abs_cOdd_le_one hc z).1])
      (abs_nonneg _)
  have h3 : E (fun z => (1 - cEven c z ^ 2) * |Y z|) =
      E (fun z => |Y z|) - E (fun z => cEven c z ^ 2 * |Y z|) := by
    have hrew : (fun z => (1 - cEven c z ^ 2) * |Y z|) =
        fun z => |Y z| + (-1 : ℝ) * (cEven c z ^ 2 * |Y z|) := funext fun z => by ring
    rw [hrew, E_add, E_smul]; ring
  linarith

end EvenOdd

/-! ## 2. Elementary Inequalities: `1 - e^{-u²/2} ≤ u/2` and `cos x ≤ e^{-x²/2}` -/

/-- Step 2 elementary inequality: for every `u ≥ 0`, `1 - exp(-u²/2) ≤ u / 2`. -/
theorem one_sub_exp_neg_half_sq_le {u : ℝ} (hu : 0 ≤ u) :
    1 - Real.exp (-(u ^ 2) / 2) ≤ u / 2 := by
  -- Case 1: `u ≥ 2`.
  rcases le_or_gt 2 u with hu2 | hu2
  · have : 0 < Real.exp (-(u ^ 2) / 2) := Real.exp_pos _
    linarith
  -- Case 2: `0 ≤ u ≤ 1`.
  rcases le_or_gt u 1 with hu1 | hu1
  · have hexp := Real.add_one_le_exp (-(u ^ 2) / 2)
    nlinarith
  -- Case 3: `1 < u < 2`: analyze `h(t) = t / 2 - 1 + exp(-t²/2)` via monotonicity of `h'`.
  let h : ℝ → ℝ := fun t => t / 2 - 1 + Real.exp (-(t ^ 2) / 2)
  let h' : ℝ → ℝ := fun t => 1 / 2 - t * Real.exp (-(t ^ 2) / 2)
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (h' t) t := fun t => by
    dsimp [h, h']
    have hlin : HasDerivAt (fun x : ℝ => x / 2 - 1) (1 / 2) t :=
      (((hasDerivAt_id t).div_const 2).sub (hasDerivAt_const t 1)).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have hexp := (Real.hasDerivAt_exp (-(t ^ 2) / 2)).comp t hsq
    exact (hlin.add hexp).congr_deriv (by ring)
  have hh'_deriv : ∀ t : ℝ, HasDerivAt h' ((t ^ 2 - 1) * Real.exp (-(t ^ 2) / 2)) t := fun t => by
    dsimp [h']
    have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2) / 2) (-t) t := by
      have := ((hasDerivAt_pow 2 t).neg).div_const 2
      exact this.congr_deriv (by simp; ring)
    have hexp := (Real.hasDerivAt_exp (-(t ^ 2) / 2)).comp t hsq
    have hprod := (hasDerivAt_id t).mul hexp
    exact ((hasDerivAt_const t (1 / 2 : ℝ)).sub hprod).congr_deriv (by
      dsimp only [Function.comp_apply, id_eq]; ring)
  have hh'_mono : MonotoneOn h' (Icc (1 : ℝ) 2) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
      (continuous_iff_continuousAt.mpr fun t => (hh'_deriv t).continuousAt).continuousOn
      (fun t _ => (hh'_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        rw [(hh'_deriv t).deriv]
        exact mul_nonneg (by nlinarith [ht.1]) (Real.exp_pos _).le)
  have hh1 : 0 ≤ h 1 := by
    dsimp [h]; have := Real.add_one_le_exp (-(1 : ℝ) ^ 2 / 2); norm_num at this ⊢; linarith
  have hh2 : 0 ≤ h 2 := by
    dsimp [h]; have := Real.exp_pos (-(2 : ℝ) ^ 2 / 2); linarith
  suffices 0 ≤ h u by dsimp [h] at this; linarith
  by_cases hsign1 : 0 ≤ h' 1
  · have hmono : MonotoneOn h (Icc (1 : ℝ) 2) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
        (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
        (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hh_deriv t).deriv]
          exact hsign1.trans (hh'_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le))
    exact hh1.trans (hmono ⟨le_rfl, by norm_num⟩ ⟨hu1.le, hu2.le⟩ hu1.le)
  · by_cases hsign2 : h' 2 ≤ 0
    · have hanti : AntitoneOn h (Icc (1 : ℝ) 2) :=
        antitoneOn_of_deriv_nonpos (convex_Icc 1 2)
          (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
          (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hh_deriv t).deriv]
            exact (hh'_mono ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2.le).trans hsign2)
      exact hh2.trans (hanti ⟨hu1.le, hu2.le⟩ ⟨by norm_num, le_rfl⟩ hu2.le)
    · -- `h'(1) < 0 < h'(2)`: IVT yields `u_* ∈ [1, 2]` with `h'(u_*) = 0`, minimizing `h` on `[1, 2]`.
      have hlt1 : h' 1 < 0 := lt_of_not_ge hsign1
      have hgt2 : 0 < h' 2 := lt_of_not_ge hsign2
      have hcont' : ContinuousOn h' (Icc (1 : ℝ) 2) :=
        (continuous_iff_continuousAt.mpr fun t => (hh'_deriv t).continuousAt).continuousOn
      obtain ⟨us, hus_mem, hus_zero⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont'
        ⟨hlt1.le, hgt2.le⟩
      have hus_pos : 0 < us := by linarith [hus_mem.1]
      have hhus_nn : 0 ≤ h us := by
        have hexp_eq : Real.exp (-(us ^ 2) / 2) = 1 / (2 * us) := by
          dsimp [h'] at hus_zero
          have hmul : us * Real.exp (-(us ^ 2) / 2) = 1 / 2 := by linarith
          calc Real.exp (-(us ^ 2) / 2) = (us * Real.exp (-(us ^ 2) / 2)) / us := by
                field_simp [hus_pos.ne']
            _ = (1 / 2) / us := by rw [hmul]
            _ = 1 / (2 * us) := by ring
        have hval : h us = (us - 1) ^ 2 / (2 * us) := by
          dsimp [h]; rw [hexp_eq]; field_simp [hus_pos.ne']; ring
        rw [hval]; positivity
      rcases le_total u us with hle | hge
      · have hanti : AntitoneOn h (Icc (1 : ℝ) us) :=
          antitoneOn_of_deriv_nonpos (convex_Icc 1 us)
            (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
            (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              rw [(hh_deriv t).deriv, ← hus_zero]
              exact hh'_mono ⟨ht.1.le, ht.2.le.trans hus_mem.2⟩ hus_mem ht.2.le)
        exact hhus_nn.trans (hanti ⟨hu1.le, hle⟩ ⟨hus_mem.1, le_rfl⟩ hle)
      · have hmono : MonotoneOn h (Icc us (2 : ℝ)) :=
          monotoneOn_of_deriv_nonneg (convex_Icc us 2)
            (continuous_iff_continuousAt.mpr fun t => (hh_deriv t).continuousAt).continuousOn
            (fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt)
            (fun t ht => by
              rw [interior_Icc] at ht
              rw [(hh_deriv t).deriv, ← hus_zero]
              exact hh'_mono hus_mem ⟨hus_mem.1.trans ht.1.le, ht.2.le⟩ ht.1.le)
        exact hhus_nn.trans (hmono ⟨le_rfl, hus_mem.2⟩ ⟨hge, hu2.le⟩ hge)

/-- Step 3 elementary inequality: `cos x ≤ exp(-x²/2)` for all `x ∈ [-π/2, π/2]`. -/
theorem cos_le_exp_neg_half_sq {x : ℝ} (hx : |x| ≤ Real.pi / 2) :
    Real.cos x ≤ Real.exp (-(x ^ 2) / 2) := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → t ≤ Real.pi / 2 → Real.cos t ≤ Real.exp (-(t ^ 2) / 2) by
    rcases le_total 0 x with h | h
    · exact hnn x h (by rwa [abs_of_nonneg h] at hx)
    · rw [← Real.cos_neg, ← neg_sq x]
      exact hnn (-x) (by linarith) (by rwa [abs_of_nonpos h] at hx)
  intro t ht0 htpi
  -- First show `q(s) = sin s - s * cos s ≥ 0` on `[0, π/2]`.
  let q : ℝ → ℝ := fun s => Real.sin s - s * Real.cos s
  have hq_deriv : ∀ s : ℝ, HasDerivAt q (s * Real.sin s) s := fun s => by
    dsimp [q]
    have h1 := Real.hasDerivAt_sin s
    have h2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
    exact (h1.sub h2).congr_deriv (by dsimp only [id_eq]; ring)
  have hq_mono : MonotoneOn q (Icc (0 : ℝ) (Real.pi / 2)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun s => (hq_deriv s).continuousAt).continuousOn
      (fun s _ => (hq_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hq_deriv s).deriv]
        exact mul_nonneg hs.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hs.1.le (by linarith [hs.2, Real.pi_pos])))
  -- Hence `f(s) = cos s * exp(s²/2)` is antitone on `[0, π/2]` with `f(0) = 1`.
  let f : ℝ → ℝ := fun s => Real.cos s * Real.exp (s ^ 2 / 2)
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (-q s * Real.exp (s ^ 2 / 2)) s := fun s => by
    dsimp [f, q]
    have hsq : HasDerivAt (fun z : ℝ => z ^ 2 / 2) s s := by
      exact ((hasDerivAt_pow 2 s).div_const 2).congr_deriv (by simp)
    have hexp := (Real.hasDerivAt_exp (s ^ 2 / 2)).comp s hsq
    exact ((Real.hasDerivAt_cos s).mul hexp).congr_deriv (by
      dsimp only [Function.comp_apply]; ring)
  have hf_anti : AntitoneOn f (Icc (0 : ℝ) (Real.pi / 2)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 (Real.pi / 2))
      (continuous_iff_continuousAt.mpr fun s => (hf_deriv s).continuousAt).continuousOn
      (fun s _ => (hf_deriv s).differentiableAt.differentiableWithinAt)
      (fun s hs => by
        rw [interior_Icc] at hs
        rw [(hf_deriv s).deriv]
        have hqs : 0 ≤ q s := by
          have h0 : q 0 = 0 := by simp [q]
          rw [← h0]; exact hq_mono ⟨le_rfl, by positivity⟩ ⟨hs.1.le, hs.2.le⟩ hs.1.le
        have hexp := (Real.exp_pos (s ^ 2 / 2)).le
        nlinarith)
  have hft : f t ≤ f 0 := hf_anti ⟨le_rfl, by positivity⟩ ⟨ht0, htpi⟩ ht0
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0] at hft
  dsimp [f] at hft
  have hpos := Real.exp_pos (-(t ^ 2) / 2)
  have hmul := mul_le_mul_of_nonneg_right hft hpos.le
  rw [mul_assoc, ← Real.exp_add, show t ^ 2 / 2 + -(t ^ 2) / 2 = 0 by ring, Real.exp_zero,
    mul_one, one_mul] at hmul
  exact hmul

/-- **Hubbard–Stratonovich Gaussian Upper Bound (reused in `Weven` and `LowBeta`):**
For any `a : ι → ℝ` with `v = pow_sum a 2`, `∀ i, |a i| ≤ B`, `B > 0`, and `σ > 0`:
`E[exp(-Y² / (2 σ²))] ≤ σ / √(σ² + v) + 2 Φ(-π σ / (2 B))`. -/
theorem E_exp_neg_div_two_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) {B σ : ℝ} (hB : 0 < B) (hσ : 0 < σ) (ha_le : ∀ i, |a i| ≤ B) :
    E (fun z => Real.exp (-(radSum a z ^ 2) / (2 * σ ^ 2))) ≤
      σ / Real.sqrt (σ ^ 2 + pow_sum a 2) + 2 * stdNormalTail (Real.pi * σ / (2 * B)) := by
  have hg : 0 ≤ 1 / (2 * σ ^ 2) := by positivity
  have hrew : (fun z : ι → Bool => Real.exp (-(radSum a z ^ 2) / (2 * σ ^ 2))) =
      fun z => Real.exp (-((1 / (2 * σ ^ 2)) * radSum a z ^ 2)) :=
    funext fun z => by congr 1; ring
  rw [hrew, hubbard_stratonovich_radSum a hg]
  have hsqrt_g : Real.sqrt (2 * (1 / (2 * σ ^ 2))) = 1 / σ := by
    have : 2 * (1 / (2 * σ ^ 2)) = (1 / σ) ^ 2 := by field_simp [hσ.ne']
    rw [this, Real.sqrt_sq (by positivity)]
  simp_rw [hsqrt_g]
  set M : ℝ := Real.pi * σ / (2 * B)
  have hM : 0 ≤ M := by positivity
  -- Pointwise bound in `z`: `∏ cos(a_i z / σ) ≤ exp(-v z² / (2 σ²)) + 1_{|z| > M}`.
  have hpt : ∀ z : ℝ,
      (∏ i : ι, Real.cos (1 / σ * a i * z)) * stdNormalPdf z ≤
        (Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) +
         Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z := by
    intro z
    apply mul_le_mul_of_nonneg_right _ (stdNormalPdf_nonneg z)
    by_cases hz : M < |z|
    · have hind : Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z = 1 :=
        Set.indicator_of_mem (show z ∈ {z : ℝ | M < |z|} from hz) _
      rw [hind]
      have hprod_le1 : ∏ i : ι, Real.cos (1 / σ * a i * z) ≤ 1 := by
        calc ∏ i : ι, Real.cos (1 / σ * a i * z)
            ≤ |∏ i : ι, Real.cos (1 / σ * a i * z)| := le_abs_self _
          _ = ∏ i : ι, |Real.cos (1 / σ * a i * z)| := Finset.abs_prod _ _
          _ ≤ ∏ _i : ι, (1 : ℝ) := Finset.prod_le_prod (fun i _ => abs_nonneg _)
                (fun i _ => Real.abs_cos_le_one _)
          _ = 1 := Finset.prod_const_one
      linarith [Real.exp_pos (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2))]
    · push Not at hz
      have hind : Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z = 0 :=
        Set.indicator_of_notMem (show z ∉ {z : ℝ | M < |z|} from not_lt.mpr hz) _
      rw [hind, add_zero]
      have harg : ∀ i : ι, |1 / σ * a i * z| ≤ Real.pi / 2 := by
        intro i
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / σ)]
        calc 1 / σ * |a i| * |z| ≤ 1 / σ * B * M := by
              have h1 : 1 / σ * |a i| ≤ 1 / σ * B := mul_le_mul_of_nonneg_left (ha_le i) (by positivity)
              exact mul_le_mul h1 hz (abs_nonneg z) (by positivity)
          _ = Real.pi / 2 := by dsimp [M]; field_simp [hσ.ne', hB.ne']
      have hcos_nn : ∀ i : ι, 0 ≤ Real.cos (1 / σ * a i * z) := fun i =>
        Real.cos_nonneg_of_mem_Icc (abs_le.mp (harg i))
      have hprod : ∏ i : ι, Real.cos (1 / σ * a i * z) ≤
          ∏ i : ι, Real.exp (-((1 / σ * a i * z) ^ 2) / 2) :=
        Finset.prod_le_prod (fun i _ => hcos_nn i) (fun i _ => cos_le_exp_neg_half_sq (harg i))
      refine hprod.trans (le_of_eq ?_)
      rw [← Real.exp_sum]
      congr 1
      unfold pow_sum
      rw [Finset.sum_div, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by field_simp [hσ.ne']
  have hint_lhs : Integrable (fun z : ℝ => (∏ i : ι, Real.cos (1 / σ * a i * z)) * stdNormalPdf z) := by
    refine integrable_stdNormalPdf.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (stdNormalPdf_pos z)]
    apply mul_le_of_le_one_left (stdNormalPdf_nonneg z)
    rw [Finset.abs_prod]
    calc ∏ i : ι, |Real.cos (1 / σ * a i * z)| ≤ ∏ _i : ι, (1 : ℝ) :=
          Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => Real.abs_cos_le_one _)
      _ = 1 := Finset.prod_const_one
  have hint_exp : Integrable (fun z : ℝ =>
      Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) * stdNormalPdf z) := by
    refine integrable_stdNormalPdf.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (stdNormalPdf_pos z)]
    have hnn : 0 ≤ (pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2 :=
      mul_nonneg (div_nonneg (pow_sum_two_nonneg a) (by positivity)) (sq_nonneg z)
    exact mul_le_of_le_one_left (stdNormalPdf_nonneg z) (Real.exp_le_one_iff.mpr (by linarith))
  have hint_ind : Integrable (fun z : ℝ =>
      Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) := by
    have hset : {z : ℝ | M < |z|} = Iio (-M) ∪ Ioi M := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
      constructor
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl (by linarith)
      · rintro (h | h)
        · exact Or.inr (by linarith)
        · exact Or.inl h
    have hmeas : MeasurableSet {z : ℝ | M < |z|} := by
      rw [hset]; exact measurableSet_Iio.union measurableSet_Ioi
    have hrew_ind : (fun z : ℝ => Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) =
        Set.indicator {z : ℝ | M < |z|} stdNormalPdf := by
      funext z; by_cases hz : z ∈ {z : ℝ | M < |z|} <;> simp [hz]
    rw [hrew_ind]
    exact integrable_stdNormalPdf.indicator hmeas
  have hint_rhs : Integrable (fun z : ℝ =>
      (Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) +
       Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z) :=
    (hint_exp.add hint_ind).congr (Eventually.of_forall fun z => by dsimp only [Pi.add_apply]; ring)
  calc ∫ z : ℝ, (∏ i : ι, Real.cos (1 / σ * a i * z)) * stdNormalPdf z
      ≤ ∫ z : ℝ, (Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) +
          Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z) * stdNormalPdf z :=
        integral_mono hint_lhs hint_rhs hpt
    _ = (∫ z : ℝ, Real.exp (-((pow_sum a 2 / (2 * σ ^ 2)) * z ^ 2)) * stdNormalPdf z) +
        (∫ z : ℝ, Set.indicator {z : ℝ | M < |z|} (fun _ => (1 : ℝ)) z * stdNormalPdf z) := by
        rw [← integral_add hint_exp hint_ind]; congr 1; funext z; ring
    _ = 1 / Real.sqrt (1 + 2 * (pow_sum a 2 / (2 * σ ^ 2))) + 2 * stdNormalTail M := by
        rw [integral_exp_neg_mul_sq_mul_stdNormalPdf (div_nonneg (pow_sum_two_nonneg a) (by positivity)),
          integral_indicator_abs_gt_stdNormalPdf hM]
    _ = σ / Real.sqrt (σ ^ 2 + pow_sum a 2) + 2 * stdNormalTail M := by
        congr 1
        have hv_nn : 0 ≤ pow_sum a 2 := pow_sum_two_nonneg a
        have harg : 1 + 2 * (pow_sum a 2 / (2 * σ ^ 2)) = (σ ^ 2 + pow_sum a 2) / σ ^ 2 := by
          field_simp [hσ.ne']
        rw [harg, Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
        have hs : Real.sqrt (σ ^ 2 + pow_sum a 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hσ.ne', hs]

/-! ## 3. Theorem 5.5 (`weven_cap`) and Box-Uniform Maximizer -/

/-- **Theorem 5.5 (Even-Degree Spectral Cap, Section 5.5):**
For `c : (ι → Bool) → ℝ` taking values in `{-1, 0, +1}` with `E[c] = 0`, linear part
`Y = ∑ ĉ({i}) z_i`, `v = ∑ ĉ({i})²`, `∀ i, |ĉ({i})| ≤ B` (`B > 0`), and any `σ > 0`:
`W_even(c) ≤ (E[|Y|] - v) / (2 σ) + σ / √(σ² + v) + 2 Φ(-π σ / (2 B))`. -/
theorem weven_cap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : (ι → Bool) → ℝ} (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) (hbal : E c = 0)
    {B σ : ℝ} (hB : 0 < B) (hσ : 0 < σ) (hfc_le : ∀ i, |fc c {i}| ≤ B) :
    let Y := radSum (fun i => fc c {i})
    let v := pow_sum (fun i => fc c {i}) 2
    W_even c ≤ (E (fun z => |Y z|) - v) / (2 * σ) +
      σ / Real.sqrt (σ ^ 2 + v) + 2 * stdNormalTail (Real.pi * σ / (2 * B)) := by
  intro Y v
  rw [← E_cEven_sq_eq_W_even hbal]
  -- Pointwise: `I ≤ I * |Y| / (2 σ) + exp(-Y² / (2 σ²))`.
  have hpt : ∀ z : ι → Bool,
      cEven c z ^ 2 ≤ cEven c z ^ 2 * |Y z| / (2 * σ) + Real.exp (-(Y z ^ 2) / (2 * σ ^ 2)) := by
    intro z
    have hI := cEven_sq_add_abs_cOdd_le_one hc z
    have hexp := one_sub_exp_neg_half_sq_le (u := |Y z| / σ) (div_nonneg (abs_nonneg _) hσ.le)
    have harg : -((|Y z| / σ) ^ 2) / 2 = -(Y z ^ 2) / (2 * σ ^ 2) := by
      rw [div_pow, sq_abs]; field_simp [hσ.ne']
    rw [harg] at hexp
    have hmul : cEven c z ^ 2 * (1 - Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) ≤
        cEven c z ^ 2 * (|Y z| / σ / 2) :=
      mul_le_mul_of_nonneg_left hexp hI.2.1
    have h2 : cEven c z ^ 2 * Real.exp (-(Y z ^ 2) / (2 * σ ^ 2)) ≤
        1 * Real.exp (-(Y z ^ 2) / (2 * σ ^ 2)) :=
      mul_le_mul_of_nonneg_right hI.2.2 (Real.exp_pos _).le
    have hlin : cEven c z ^ 2 * (|Y z| / σ / 2) = cEven c z ^ 2 * |Y z| / (2 * σ) := by ring
    linarith
  have hE1 : E (fun z => cEven c z ^ 2) ≤
      E (fun z => cEven c z ^ 2 * |Y z|) / (2 * σ) +
      E (fun z => Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) := by
    calc E (fun z => cEven c z ^ 2)
        ≤ E (fun z => cEven c z ^ 2 * |Y z| / (2 * σ) + Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) :=
          E_mono hpt
      _ = E (fun z => (1 / (2 * σ)) * (cEven c z ^ 2 * |Y z|)) +
          E (fun z => Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) := by
          rw [E_add]; congr 2; funext z; ring
      _ = E (fun z => cEven c z ^ 2 * |Y z|) / (2 * σ) +
          E (fun z => Real.exp (-(Y z ^ 2) / (2 * σ ^ 2))) := by
          rw [E_smul]; ring
  have hstep1 := div_le_div_of_nonneg_right (E_cEven_sq_mul_abs_Y_le hc) (by positivity : 0 ≤ 2 * σ)
  have hstep3 := E_exp_neg_div_two_sq_le (fun i => fc c {i}) hB hσ hfc_le
  linarith

/-- Box-uniform maximizer of `α √v - v` on `v ∈ [V_lo, V_hi]` (matching `weven_rhs_arb` in `exact_q9.py`). -/
theorem alpha_sqrt_sub_self_le {α V_lo V_hi v : ℝ}
    (hα : 0 ≤ α) (hVlo : 0 ≤ V_lo) (hvlo : V_lo ≤ v) (hvhi : v ≤ V_hi) :
    α * Real.sqrt v - v ≤
      if α ^ 2 / 4 ≤ V_lo then α * Real.sqrt V_lo - V_lo
      else if V_hi ≤ α ^ 2 / 4 then α * Real.sqrt V_hi - V_hi
      else α ^ 2 / 4 := by
  have hv0 : 0 ≤ v := hVlo.trans hvlo
  have hsq_v : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
  have hsq_lo : Real.sqrt V_lo ^ 2 = V_lo := Real.sq_sqrt hVlo
  have hsq_hi : Real.sqrt V_hi ^ 2 = V_hi := Real.sq_sqrt (hv0.trans hvhi)
  split_ifs with h1 h2
  · have hsv : α / 2 ≤ Real.sqrt V_lo := by
      have h := Real.sqrt_le_sqrt h1
      rwa [show α ^ 2 / 4 = (α / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)] at h
    have hle : Real.sqrt V_lo ≤ Real.sqrt v := Real.sqrt_le_sqrt hvlo
    nlinarith [Real.sqrt_nonneg V_lo, Real.sqrt_nonneg v]
  · have hsv : Real.sqrt V_hi ≤ α / 2 := by
      have h := Real.sqrt_le_sqrt h2
      rwa [show α ^ 2 / 4 = (α / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)] at h
    have hle : Real.sqrt v ≤ Real.sqrt V_hi := Real.sqrt_le_sqrt hvhi
    nlinarith [Real.sqrt_nonneg V_hi, Real.sqrt_nonneg v]
  · nlinarith [sq_nonneg (Real.sqrt v - α / 2)]

/-! ## 4. Three Pure Degree-2 Spectral Rows (Section 5.5, Lines 2378–2391) -/

section SpectralRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma E_a_sq_fourier (r : ℝ) (c : (ι → Bool) → ℝ) :
    E (fun z => T r c z ^ 2) = ∑ S : Finset ι, r ^ (2 * S.card) * fc c S ^ 2 := by
  have hsq : (fun z => T r c z ^ 2) = fun z => T r c z * T r c z := funext fun z => sq _
  rw [hsq, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, show 2 * S.card = S.card + S.card by omega, pow_add]; ring

private lemma E_c_mul_a_fourier (r : ℝ) (c : (ι → Bool) → ℝ) :
    E (fun z => c z * T r c z) = ∑ S : Finset ι, r ^ S.card * fc c S ^ 2 := by
  rw [plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T]; ring

private lemma E_Y_sq_eq_sum_card1 (c : (ι → Bool) → ℝ) :
    E (fun z => radSum (fun i => fc c {i}) z ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
  rw [E_radSum_pow_two]
  unfold pow_sum
  have hfilt : (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1) =
      (Finset.univ : Finset ι).image (fun i => ({i} : Finset ι)) := by
    ext S; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.card_eq_one]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨i, rfl⟩
  rw [hfilt, Finset.sum_image (fun i _ j _ hij => Finset.singleton_injective hij)]

/-- **Weven Spectral Row 1 (Section 5.5):**
For `0 ≤ r ≤ r₀ ≤ 1`, `c² + d = 1`, `E[c] = 0`, `a = T_r c`, `Y = radSum (ĉ({·}))`,
and `W_even c ≤ W_ev`:
`E[a² + r₀⁶ d - (r₀² - r₀⁶) Y²] ≤ r₀⁶ + (r₀⁴ - r₀⁶) W_ev`. -/
theorem weven_spectral_row1 {r r₀ W_ev : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c d : (ι → Bool) → ℝ} (hcd : ∀ z, c z ^ 2 + d z = 1) (hbal : E c = 0)
    (hWev : W_even c ≤ W_ev) :
    let a := T r c
    let Y := radSum (fun i => fc c {i})
    E (fun z => a z ^ 2 + r₀ ^ 6 * d z - (r₀ ^ 2 - r₀ ^ 6) * Y z ^ 2) ≤
      r₀ ^ 6 + (r₀ ^ 4 - r₀ ^ 6) * W_ev := by
  intro a Y
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  have hr₀0 : 0 ≤ r₀ := hr0.trans hrr₀
  have hEd : E d = 1 - ∑ S : Finset ι, fc c S ^ 2 := by
    have h1 : d = fun z => 1 + (-1 : ℝ) * (c z * c z) := funext fun z => by
      have := hcd z; rw [sq] at this; linarith
    rw [h1, E_add, E_smul, E_const, plancherel]
    have hsq : ∑ S : Finset ι, fc c S * fc c S = ∑ S : Finset ι, fc c S ^ 2 :=
      Finset.sum_congr rfl fun S _ => (sq _).symm
    linarith
  have hlhs : E (fun z => a z ^ 2 + r₀ ^ 6 * d z - (r₀ ^ 2 - r₀ ^ 6) * Y z ^ 2) =
      r₀ ^ 6 + (∑ S : Finset ι, (r ^ (2 * S.card) - r₀ ^ 6) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 6) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
    have hrew : (fun z => a z ^ 2 + r₀ ^ 6 * d z - (r₀ ^ 2 - r₀ ^ 6) * Y z ^ 2) =
        fun z => (a z ^ 2 + r₀ ^ 6 * d z) + (-(r₀ ^ 2 - r₀ ^ 6)) * Y z ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, E_a_sq_fourier, hEd, E_Y_sq_eq_sum_card1]
    have hsum : ∑ S : Finset ι, (r ^ (2 * S.card) - r₀ ^ 6) * fc c S ^ 2 =
        (∑ S : Finset ι, r ^ (2 * S.card) * fc c S ^ 2) - r₀ ^ 6 * ∑ S : Finset ι, fc c S ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    linarith
  rw [hlhs]
  have hdiff : (∑ S : Finset ι, (r ^ (2 * S.card) - r₀ ^ 6) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 6) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 ≤
      (r₀ ^ 4 - r₀ ^ 6) * W_even c := by
    unfold W_even
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
    · rw [Finset.card_eq_zero.mp hc0, hfc0]; simp
    · by_cases hc1 : S.card = 1
      · rw [if_pos hc1, if_neg (fun h => by omega)]
        have hle : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr0 hrr₀ 2
        rw [hc1, mul_one]; nlinarith [sq_nonneg (fc c S)]
      · rw [if_neg hc1]
        have hc2 : 2 ≤ S.card := by omega
        by_cases he : Even S.card
        · rw [if_pos ⟨hc2, he⟩]
          have hpow : r ^ (2 * S.card) ≤ r₀ ^ 4 := by
            calc r ^ (2 * S.card) ≤ r₀ ^ (2 * S.card) := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 4 := pow_le_pow_of_le_one hr₀0 hr₀1 (by omega)
          nlinarith [sq_nonneg (fc c S)]
        · rw [if_neg (fun h => he h.2)]
          have hc3 : 3 ≤ S.card := by
            have ho := Nat.not_even_iff_odd.mp he; obtain ⟨k, hk⟩ := ho; omega
          have hpow : r ^ (2 * S.card) ≤ r₀ ^ 6 := by
            calc r ^ (2 * S.card) ≤ r₀ ^ (2 * S.card) := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 6 := pow_le_pow_of_le_one hr₀0 hr₀1 (by omega)
          nlinarith [sq_nonneg (fc c S)]
  have hcoef : 0 ≤ r₀ ^ 4 - r₀ ^ 6 := by
    have : r₀ ^ 6 ≤ r₀ ^ 4 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
    linarith
  nlinarith

/-- **Weven Spectral Row 2 (Section 5.5):**
`E[c a + r₀³ d - (r₀ - r₀³) Y²] ≤ r₀³ + (r₀² - r₀³) W_ev`. -/
theorem weven_spectral_row2 {r r₀ W_ev : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c d : (ι → Bool) → ℝ} (hcd : ∀ z, c z ^ 2 + d z = 1) (hbal : E c = 0)
    (hWev : W_even c ≤ W_ev) :
    let a := T r c
    let Y := radSum (fun i => fc c {i})
    E (fun z => c z * a z + r₀ ^ 3 * d z - (r₀ - r₀ ^ 3) * Y z ^ 2) ≤
      r₀ ^ 3 + (r₀ ^ 2 - r₀ ^ 3) * W_ev := by
  intro a Y
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  have hr₀0 : 0 ≤ r₀ := hr0.trans hrr₀
  have hEd : E d = 1 - ∑ S : Finset ι, fc c S ^ 2 := by
    have h1 : d = fun z => 1 + (-1 : ℝ) * (c z * c z) := funext fun z => by
      have := hcd z; rw [sq] at this; linarith
    rw [h1, E_add, E_smul, E_const, plancherel]
    have hsq : ∑ S : Finset ι, fc c S * fc c S = ∑ S : Finset ι, fc c S ^ 2 :=
      Finset.sum_congr rfl fun S _ => (sq _).symm
    linarith
  have hlhs : E (fun z => c z * a z + r₀ ^ 3 * d z - (r₀ - r₀ ^ 3) * Y z ^ 2) =
      r₀ ^ 3 + (∑ S : Finset ι, (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ - r₀ ^ 3) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
    have hrew : (fun z => c z * a z + r₀ ^ 3 * d z - (r₀ - r₀ ^ 3) * Y z ^ 2) =
        fun z => (c z * a z + r₀ ^ 3 * d z) + (-(r₀ - r₀ ^ 3)) * Y z ^ 2 := funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, E_c_mul_a_fourier, hEd, E_Y_sq_eq_sum_card1]
    have hsum : ∑ S : Finset ι, (r ^ S.card - r₀ ^ 3) * fc c S ^ 2 =
        (∑ S : Finset ι, r ^ S.card * fc c S ^ 2) - r₀ ^ 3 * ∑ S : Finset ι, fc c S ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun S _ => by ring
    linarith
  rw [hlhs]
  have hdiff : (∑ S : Finset ι, (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ - r₀ ^ 3) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 ≤
      (r₀ ^ 2 - r₀ ^ 3) * W_even c := by
    unfold W_even
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
    · rw [Finset.card_eq_zero.mp hc0, hfc0]; simp
    · by_cases hc1 : S.card = 1
      · rw [if_pos hc1, if_neg (fun h => by omega), hc1, pow_one]
        nlinarith [sq_nonneg (fc c S)]
      · rw [if_neg hc1]
        have hc2 : 2 ≤ S.card := by omega
        by_cases he : Even S.card
        · rw [if_pos ⟨hc2, he⟩]
          have hpow : r ^ S.card ≤ r₀ ^ 2 := by
            calc r ^ S.card ≤ r₀ ^ S.card := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 2 := pow_le_pow_of_le_one hr₀0 hr₀1 hc2
          nlinarith [sq_nonneg (fc c S)]
        · rw [if_neg (fun h => he h.2)]
          have hc3 : 3 ≤ S.card := by
            have ho := Nat.not_even_iff_odd.mp he; obtain ⟨k, hk⟩ := ho; omega
          have hpow : r ^ S.card ≤ r₀ ^ 3 := by
            calc r ^ S.card ≤ r₀ ^ S.card := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 3 := pow_le_pow_of_le_one hr₀0 hr₀1 hc3
          nlinarith [sq_nonneg (fc c S)]
  have hcoef : 0 ≤ r₀ ^ 2 - r₀ ^ 3 := by
    have : r₀ ^ 3 ≤ r₀ ^ 2 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
    linarith
  nlinarith

/-- **Weven Spectral Row 3 (Section 5.5):**
`E[a² - r₀³ c a - (r₀² - r₀⁴) Y²] ≤ (r₀⁴ - r₀⁵) W_ev`. -/
theorem weven_spectral_row3 {r r₀ W_ev : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c : (ι → Bool) → ℝ} (hbal : E c = 0) (hWev : W_even c ≤ W_ev) :
    let a := T r c
    let Y := radSum (fun i => fc c {i})
    E (fun z => a z ^ 2 - r₀ ^ 3 * (c z * a z) - (r₀ ^ 2 - r₀ ^ 4) * Y z ^ 2) ≤
      (r₀ ^ 4 - r₀ ^ 5) * W_ev := by
  intro a Y
  have hfc0 : fc c ∅ = 0 := by rw [fc_empty]; exact hbal
  have hr₀0 : 0 ≤ r₀ := hr0.trans hrr₀
  have hlhs : E (fun z => a z ^ 2 - r₀ ^ 3 * (c z * a z) - (r₀ ^ 2 - r₀ ^ 4) * Y z ^ 2) =
      (∑ S : Finset ι, r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 4) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 := by
    have hrew : (fun z => a z ^ 2 - r₀ ^ 3 * (c z * a z) - (r₀ ^ 2 - r₀ ^ 4) * Y z ^ 2) =
        fun z => (a z ^ 2 + (-(r₀ ^ 3)) * (c z * a z)) + (-(r₀ ^ 2 - r₀ ^ 4)) * Y z ^ 2 :=
      funext fun z => by ring
    rw [hrew, E_add, E_add, E_smul, E_smul, E_a_sq_fourier, E_c_mul_a_fourier, E_Y_sq_eq_sum_card1]
    have hsum : ∑ S : Finset ι, r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2 =
        (∑ S : Finset ι, r ^ (2 * S.card) * fc c S ^ 2) -
        r₀ ^ 3 * ∑ S : Finset ι, r ^ S.card * fc c S ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [show 2 * S.card = S.card + S.card by omega, pow_add]; ring
    linarith
  rw [hlhs]
  have hcoef : 0 ≤ r₀ ^ 4 - r₀ ^ 5 := by
    have : r₀ ^ 5 ≤ r₀ ^ 4 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
    linarith
  have hdiff : (∑ S : Finset ι, r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2) -
      (r₀ ^ 2 - r₀ ^ 4) * ∑ S ∈ (Finset.univ : Finset (Finset ι)).filter (fun S => S.card = 1), fc c S ^ 2 ≤
      (r₀ ^ 4 - r₀ ^ 5) * W_even c := by
    unfold W_even
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun S _ => ?_
    rcases Nat.eq_zero_or_pos S.card with hc0 | hcpos
    · rw [Finset.card_eq_zero.mp hc0, hfc0]; simp
    · by_cases hc1 : S.card = 1
      · rw [if_pos hc1, if_neg (fun h => by omega), hc1, pow_one]
        -- `r (r - r₀³) ≤ r₀² - r₀⁴` since `(r₀ - r)(r₀ + r - r₀³) ≥ 0`.
        have h1 : r * (r - r₀ ^ 3) ≤ r₀ ^ 2 - r₀ ^ 4 := by
          have hr3 : r₀ ^ 3 ≤ r₀ := by
            calc r₀ ^ 3 ≤ r₀ ^ 1 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
              _ = r₀ := pow_one r₀
          nlinarith
        nlinarith [sq_nonneg (fc c S)]
      · rw [if_neg hc1]
        by_cases hc2 : S.card = 2
        · have he2 : Even S.card := by rw [hc2]; exact even_two
          rw [if_pos ⟨by omega, he2⟩, hc2]
          -- `r² (r² - r₀³) ≤ r₀⁴ - r₀⁵` since `(r₀² - r²)(r₀² + r² - r₀³) ≥ 0`.
          have h2 : r ^ 2 * (r ^ 2 - r₀ ^ 3) ≤ r₀ ^ 4 - r₀ ^ 5 := by
            have hr3 : r₀ ^ 3 ≤ r₀ ^ 2 := pow_le_pow_of_le_one hr₀0 hr₀1 (by norm_num)
            have hr2 : r ^ 2 ≤ r₀ ^ 2 := pow_le_pow_left₀ hr0 hrr₀ 2
            nlinarith [sq_nonneg r, sq_nonneg r₀]
          nlinarith [sq_nonneg (fc c S)]
        · have hc3 : 3 ≤ S.card := by omega
          have hpow : r ^ S.card ≤ r₀ ^ 3 := by
            calc r ^ S.card ≤ r₀ ^ S.card := pow_le_pow_left₀ hr0 hrr₀ _
              _ ≤ r₀ ^ 3 := pow_le_pow_of_le_one hr₀0 hr₀1 hc3
          have hterm_np : r ^ S.card * (r ^ S.card - r₀ ^ 3) * fc c S ^ 2 ≤ 0 := by
            have h1 : r ^ S.card * (r ^ S.card - r₀ ^ 3) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr0 _) (by linarith)
            exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
          split_ifs
          · have h2 : 0 ≤ (r₀ ^ 4 - r₀ ^ 5) * fc c S ^ 2 := mul_nonneg hcoef (sq_nonneg _)
            linarith
          · linarith
  nlinarith

end SpectralRows

end YuQ9.Tails


