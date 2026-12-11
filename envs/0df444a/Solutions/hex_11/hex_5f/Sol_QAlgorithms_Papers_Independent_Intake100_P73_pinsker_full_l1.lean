-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P73.pinsker_full_l1
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T21:55:14.604419+00:00
-- url     : https://prove2.me/submissions/87f5a942-27dd-4475-8e6f-234c524f3f2d

import Mathlib
import Definitions.hex_38.hex_db.Def_QAlgorithms_Papers_Independent_Intake100_P73

set_option autoImplicit false

open scoped BigOperators ENNReal Topology
open Finset

namespace PinskerBridge3783

open QAlgorithms.Papers.Independent.Intake100.P73

/-! ## Step 1: binary Pinsker (atlas calculus proof, adapted; no Fintype/logsum needed) -/

private lemma hasDerivAt_H (x : ℝ) (hx0 : x ≠ 0) (hx1 : (1 : ℝ) - x ≠ 0) :
    HasDerivAt (fun t => t * Real.log t + (1 - t) * Real.log (1 - t) - 2 * t^2)
      (Real.log x - Real.log (1 - x) - 4 * x) x := by
  have hu : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
    have hval0 : (0:ℝ) - 1 = -1 := by ring
    rw [hval0] at h
    exact h
  have h1 : HasDerivAt (fun t => t * Real.log t) (Real.log x + 1) x :=
    Real.hasDerivAt_mul_log hx0
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      ((Real.log (1 - x) + 1) * -1) x :=
    (Real.hasDerivAt_mul_log hx1).comp x hu
  have h3 : HasDerivAt (fun t : ℝ => 2 * t^2) (2 * (↑2 * x^(2-1))) x :=
    (hasDerivAt_pow 2 x).const_mul 2
  have hfull := (h1.add h2).sub h3
  have hval : ((Real.log x + 1) + ((Real.log (1 - x) + 1) * -1))
      - 2 * (↑2 * x^(2-1))
      = Real.log x - Real.log (1 - x) - 4 * x := by
    rw [show (2:ℕ) - 1 = 1 from rfl, pow_one]
    ring
  rw [hval] at hfull
  exact hfull

private lemma hasDerivAt_H' (x : ℝ) (hx0 : x ≠ 0) (hx1 : (1 : ℝ) - x ≠ 0) :
    HasDerivAt (fun t => Real.log t - Real.log (1 - t) - 4 * t)
      (x⁻¹ + (1 - x)⁻¹ - 4) x := by
  have hu : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    have h := (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)
    have hval0 : (0:ℝ) - 1 = -1 := by ring
    rw [hval0] at h
    exact h
  have k1 : HasDerivAt (fun t => Real.log t) (x⁻¹) x := Real.hasDerivAt_log hx0
  have k2 : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - x)) x :=
    hu.log hx1
  have k3 : HasDerivAt (fun t : ℝ => 4 * t) (4 * 1) x :=
    (hasDerivAt_id x).const_mul 4
  have hfull := (k1.sub k2).sub k3
  have e : (-1:ℝ) / (1 - x) = -((1 - x)⁻¹) := by
    rw [div_eq_mul_inv]
    ring
  have hval : (x⁻¹ - -1 / (1 - x)) - 4 * 1 = x⁻¹ + (1 - x)⁻¹ - 4 := by
    rw [e]
    ring
  rw [hval] at hfull
  exact hfull

private lemma convexOn_H :
    ConvexOn ℝ (Set.Icc 0 1)
      (fun t => t * Real.log t + (1 - t) * Real.log (1 - t) - 2 * t^2) := by
  apply convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
  · have h1 : ContinuousOn (fun t => t * Real.log t) (Set.Icc 0 1)
        := Real.continuous_mul_log.continuousOn
    have h2 : ContinuousOn (fun t => (1 - t) * Real.log (1 - t)) (Set.Icc 0 1)
        := (Real.continuous_mul_log.comp
          (continuous_const.sub continuous_id)).continuousOn
    have h3 : Continuous (fun t : ℝ => 2 * t^2) := by continuity
    exact (h1.add h2).sub h3.continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
    exact (hasDerivAt_H x (ne_of_gt hx0) (ne_of_gt (sub_pos.mpr hx1))).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
    exact (hasDerivAt_H' x (ne_of_gt hx0) (ne_of_gt (sub_pos.mpr hx1))).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨hx0, hx1⟩ := Set.mem_Ioo.mp hx
    have hpos : (0:ℝ) < x * (1 - x) := mul_pos hx0 (sub_pos.mpr hx1)
    have heq : x⁻¹ + (1 - x)⁻¹ - 4 = (1 - 2 * x)^2 / (x * (1 - x)) := by
      field_simp
      ring
    rw [heq]
    exact div_nonneg (sq_nonneg _) hpos.le

/-- Binary Pinsker: `2(X-Y)^2 ≤ X log(X/Y) + (1-X) log((1-X)/(1-Y))`. -/
theorem binary_pinsker (X Y : ℝ) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hac0 : Y = 0 → X = 0) (hac1 : Y = 1 → X = 1) :
    2 * (X - Y)^2
      ≤ X * Real.log (X / Y) + (1 - X) * Real.log ((1 - X) / (1 - Y)) := by
  by_cases hY0' : Y = 0
  · rw [hY0', hac0 hY0']
    simp
  · by_cases hY1' : Y = 1
    · rw [hY1', hac1 hY1']
      simp
    · have hYne1 : (1:ℝ) - Y ≠ 0 := sub_ne_zero.mpr (Ne.symm hY1')
      have hXmem : X ∈ Set.Icc 0 1 := ⟨hX0, hX1⟩
      have hYmem : Y ∈ Set.Icc 0 1 := ⟨hY0, hY1⟩
      have hYd := hasDerivAt_H Y hY0' hYne1
      have hfo : (Y * Real.log Y + (1 - Y) * Real.log (1 - Y) - 2 * Y^2)
          + (Real.log Y - Real.log (1 - Y) - 4 * Y) * (X - Y)
          ≤ X * Real.log X + (1 - X) * Real.log (1 - X) - 2 * X^2 := by
        rcases lt_trichotomy X Y with hlt | heq | hgt
        · have h := convexOn_H.slope_le_of_hasDerivAt hXmem hYmem hlt hYd
          rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at h
          have h' : (Y * Real.log Y + (1 - Y) * Real.log (1 - Y) - 2 * Y^2)
              - (X * Real.log X + (1 - X) * Real.log (1 - X) - 2 * X^2)
              ≤ (Real.log Y - Real.log (1 - Y) - 4 * Y) * (Y - X) := h
          linarith
        · subst heq
          simp
        · have h := convexOn_H.le_slope_of_hasDerivAt hYmem hXmem hgt hYd
          rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hgt)] at h
          have h' : (Real.log Y - Real.log (1 - Y) - 4 * Y) * (X - Y)
              ≤ (X * Real.log X + (1 - X) * Real.log (1 - X) - 2 * X^2)
              - (Y * Real.log Y + (1 - Y) * Real.log (1 - Y) - 2 * Y^2) := h
          linarith
      have e1 : X * Real.log (X / Y) = X * Real.log X - X * Real.log Y := by
        by_cases hx0 : X = 0
        · rw [hx0]; simp
        · rw [Real.log_div hx0 hY0', mul_sub]
      have e2 : (1 - X) * Real.log ((1 - X) / (1 - Y))
          = (1 - X) * Real.log (1 - X) - (1 - X) * Real.log (1 - Y) := by
        by_cases hx1 : (1:ℝ) - X = 0
        · rw [hx1]; simp
        · rw [Real.log_div hx1 hYne1, mul_sub]
      rw [e1, e2]
      linear_combination hfo

/-! ## Step 2: tsum log-sum (DPI for the partition {p ≥ q}) via klFun Jensen over sub-tsums.

For a set `S` and summable nonnegative weights, grouping by `S` and `Sᶜ`:
`(∑' in S, p) * log ((∑' in S, p)/(∑' in S, q)) ≤ ∑' in S, p log(p/q)` whenever
the grouped `q`-mass is positive.  Proof via `map_tsum_le` for `klFun`-convexity:
Jensen with weights `q a / Q` at points `p a / q a` gives
`klFun (P/Q) ≤ (∑' (q a / Q) • klFun (p a / q a))`, and
`(q/Q) • klFun (p/q) = (1/Q) * (p log(p/q) - p + q)` termwise.
Summability: from `Summable (q/Q • klFun (p/q))` — the terms are `≥ 0` and
pair with `∑' p a log(p a/q a)` only after cancellation...  We instead use
Jensen for `x ↦ x log x` (`Real.convexOn_mul_log`) which has the same
summability issue.  Concretely we prove the needed instance directly:

`t = fun a => (q a / Q) * klFun (p a / q a)` is nonnegative, its tsum is
`∑' a, (q a / Q) * klFun (p a / q a)`, and `map_tsum_le` needs `Summable t`.
From `∑' q a = Q` finite and pointwise `klFun r ≥ 0`, summability is NOT
automatic.  Instead: use the ENNReal tsum!  The klAtom tsum is always defined;
its term (as a real, when finite) equals `q a * klFun (p a / q a)` for `q a > 0`
and `p a = 0 ⇒ q a` etc.  The inequality we actually need at the end is in
ℝ≥0∞: `ENNReal.ofReal (binary KL) ≤ discreteKLDivergence p q`.
We obtain it by:
  binary KL (real) ≤ ∑' (real klAtom-term)   [via klFun Jensen on the real tsum,
    provided the real klAtom terms are summable — they are iff the ENNReal tsum < ∞,
    via `ENNReal.summable_toReal`]
and `ENNReal.ofReal (∑' realterm) = ∑' ENNReal.ofReal (realterm) = ∑' klAtom`
(via `ENNReal.ofReal_tsum_of_nonneg`, and termwise identification).
If the ENNReal tsum is `∞`, the goal is trivial.

Jensen needs `Summable (fun a => w a • klFun (p a / q a))`.  With `w a = q a / Q`:
`w a • klFun (p a / q a) = (1/Q) * (q a * klFun (p a / q a))` and
`∑' klAtom = ∑' q a * klFun(...)` (in ℝ≥0∞) `≠ ∞` by case assumption, so the
real terms are summable by `ENNReal.summable_toReal` after identifying
`(q a * klFun (p a / q a) : ℝ≥0∞).toReal = q a.toReal * klFun (p a.toReal / q a.toReal)`
(for `q a ≠ 0`; `q a = 0` contributes weights `0` and is dropped from sub-tsum).

Implementation: work on the subtype `{a // a ∈ S}` to turn sub-tsums into tsums.
-/

/-! ### Tsum Jensen for `klFun` via renormalized finite Jensen + HasSum limits. -/

open Topology Filter in
private lemma tsum_jensen_klFun {ι : Type*} {w r : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑' i, w i = 1) (hr : ∀ i, 0 ≤ r i)
    (hw' : Summable w) (hwr : Summable fun i => w i * r i)
    (hkl : Summable fun i => w i * InformationTheory.klFun (r i)) :
    InformationTheory.klFun (∑' i, w i * r i) ≤ ∑' i, w i * InformationTheory.klFun (r i) := by
  classical
  have hW : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, w i) Filter.atTop (nhds 1) := by
    have h := hw'.hasSum
    rwa [hwsum] at h
  have hWR : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, w i * r i) Filter.atTop
      (nhds (∑' i, w i * r i)) := hwr.hasSum
  have hWK : Filter.Tendsto (fun s : Finset ι => ∑ i ∈ s, w i * InformationTheory.klFun (r i))
      Filter.atTop (nhds (∑' i, w i * InformationTheory.klFun (r i))) := hkl.hasSum
  have hEv : ∀ᶠ s : Finset ι in Filter.atTop, (0:ℝ) < ∑ i ∈ s, w i :=
    hW.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))
  have hFin : ∀ᶠ s : Finset ι in Filter.atTop,
      (∑ i ∈ s, w i) * InformationTheory.klFun ((∑ i ∈ s, w i * r i) / (∑ i ∈ s, w i))
        ≤ ∑ i ∈ s, w i * InformationTheory.klFun (r i) := by
    filter_upwards [hEv] with s hs
    have hWne : (∑ i ∈ s, w i) ≠ 0 := ne_of_gt hs
    have hJ := InformationTheory.convexOn_klFun.map_sum_le (t := s)
      (w := fun i => w i / (∑ j ∈ s, w j)) (p := r)
      (fun i _ => div_nonneg (hw i) hs.le)
      (by rw [← Finset.sum_div, div_self hWne])
      (fun i _ => Set.mem_Ici.mpr (hr i))
    have hnum : ∑ i ∈ s, (w i / (∑ j ∈ s, w j)) • r i
        = (∑ i ∈ s, w i * r i) / (∑ i ∈ s, w i) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul]
      field_simp
    have hden : ∑ i ∈ s, (w i / (∑ j ∈ s, w j)) • InformationTheory.klFun (r i)
        = (∑ i ∈ s, w i * InformationTheory.klFun (r i)) / (∑ i ∈ s, w i) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [smul_eq_mul]
      field_simp
    rw [hnum, hden] at hJ
    rw [mul_comm]; exact (le_div_iff₀ hs).mp hJ
  have hLHS : Filter.Tendsto
      (fun s : Finset ι => (∑ i ∈ s, w i) *
        InformationTheory.klFun ((∑ i ∈ s, w i * r i) / (∑ i ∈ s, w i)))
      Filter.atTop (nhds (1 * InformationTheory.klFun (∑' i, w i * r i))) := by
    apply Filter.Tendsto.mul hW
    have hdiv0 := Filter.Tendsto.div hWR hW (by norm_num)
    simp only [div_one] at hdiv0
    exact (InformationTheory.continuous_klFun.tendsto _).comp hdiv0
  have hineq := le_of_tendsto_of_tendsto hLHS hWK hFin
  simpa using hineq


/-! ### klAtom identification (ENNReal ↔ real klFun). -/

private lemma klAtom_eq_ofReal {a b : ℝ≥0∞} (hb : b ≠ ∞) (hb0 : b ≠ 0) :
    klAtom a b = ENNReal.ofReal (b.toReal * InformationTheory.klFun (a.toReal / b.toReal)) := by
  have hbnn : (0:ℝ) ≤ b.toReal := ENNReal.toReal_nonneg
  have hnnK : (0:ℝ) ≤ InformationTheory.klFun (a.toReal / b.toReal) := by
    apply InformationTheory.klFun_nonneg
    positivity
  by_cases ha0 : a = 0
  · subst ha0
    simp only [klAtom, ↓reduceIte, ENNReal.toReal_zero, zero_div, InformationTheory.klFun_apply]
    rw [ENNReal.ofReal_mul hbnn, ENNReal.ofReal_toReal hb]
    simp
  · simp only [klAtom, ha0, hb0, ↓reduceIte, InformationTheory.klFun_apply,
      ENNReal.ofReal_mul hbnn]
    rw [ENNReal.ofReal_toReal hb]
    congr 2
    ring

/-! ### The two-point (partition) Pinsker bound in ℝ≥0∞.

Group by `S = {a | q a ≤ p a}`.  On each side, klFun-Jensen (tsum version above)
gives `(∑' S, q) * klFun ((∑' S, p)/(∑' S, q)) ≤ ∑' S, q * klFun (p/q)` in ℝ,
provided the klAtom tsum over that side is finite; summing both sides and
converting to ENNReal yields the binary KL bound `∑' klAtom ≥ ofReal (binKL)`.
Binary Pinsker then gives `2 * δ² ≤ binKL` where `δ = P_S - Q_S = fullL1.toReal/2`. -/


/-! ### Main theorem: `pinsker_full_l1`.

Strategy.  Let `P a = (p a).toReal`, `Q a = (q a).toReal` (real masses, sum 1).
Let `S = {a | q a ≤ p a}` (ENNReal order, equivalently `Q a ≤ P a`).

* If `discreteKLDivergence p q = ⊤`, trivial.
* Otherwise the real klAtom terms `K a = (klAtom (p a) (q a)).toReal` are summable
  (via `ENNReal.summable_toReal`), and `∑' a, K a = (∑' a, klAtom …).toReal < ∞`.
  Termwise, for `q a ≠ 0`: `K a = Q a * klFun (P a / Q a)` (from `klAtom_eq_ofReal`).
* Grouping (Jensen over each side of the partition, via `tsum_jensen_klFun` on
  the subtypes, renormalized): if `Q_S := ∑'_{a ∈ S} Q a > 0`,
  `Q_S * klFun (P_S / Q_S) ≤ ∑'_{a ∈ S} K a` — but careful: points with `Q a = 0`
  inside `S` have `P a = 0` too (since `q ≤ p` and … no: `Q a = 0 ≤ P a` always,
  and `p a > 0` with `q a = 0` gives `klAtom = ⊤`, excluded by finiteness).
  So on `S` (up to null terms) `K a = Q a * klFun (P a / Q a)` with `Q a > 0`
  wherever `P a > 0`; the weights `w a = Q a / Q_S` and points `r a = P a / Q a`
  are well-defined (with `0/0 = 0`), and Jensen applies once we check
  summability of `w * r = P/Q_S` on `S` and `w * klFun r = K/Q_S` on `S`.
  Similarly for `Sᶜ`.  If `Q_S = 0` then `P_S = 0` (finiteness: `P a > 0` on `S`
  forces `Q a > 0`), and the grouped term is `0`.
* Binary Pinsker on `(P_S, Q_S)` gives `2(P_S - Q_S)² ≤ binKL₁ + binKL₂`
  where `binKL₁ = Q_S klFun(P_S/Q_S) + (1-Q_S) klFun((1-P_S)/(1-Q_S))`,
  and `1 - P_S = P_{Sᶜ}`, `1 - Q_S = Q_{Sᶜ}`.
* `fullL1 p q = ∑' ((p-q)+(q-p))` in ℝ≥0∞.  Termwise
  `(p a - q a) + (q a - p a)` in ENNReal has `toReal = |P a - Q a|`
  (for finite masses, using `ENNReal.toReal_add`/`toReal_sub`).
  Summing: `(fullL1 p q).toReal = ∑' |P a - Q a| = 2 (P_S - Q_S)`
  (the two halves are equal since `∑' P = ∑' Q = 1`).
* Convert back: `fullL1²/2 ≤ ofReal(binKL) ≤ discreteKLDivergence`
  in ℝ≥0∞, using `ENNReal.ofReal_tsum_of_nonneg` and
  `ENNReal.tsum_toReal_eq`.

The subtype/grouping bookkeeping is the bulk; we structure it as a standalone
real-valued grouping lemma then convert. -/


/-! ### Real-valued grouping lemma.

Let `P Q : Ω → ℝ` be nonnegative summable with `∑' P = ∑' Q = 1`, and
`K : Ω → ℝ` nonnegative summable with `K a = Q a * klFun (P a / Q a)` whenever
`Q a > 0`, and `K a = 0` whenever `Q a = 0` (so `P a = 0` there too in our use).
For `S = {a | Q a ≤ P a}`:
`2 * (∑'_{a∈S} P a - ∑'_{a∈S} Q a)^2 ≤ ∑' a, K a`. -/

private lemma grouping_klFun {Ω : Type*} {P Q K : Ω → ℝ}
    (hPnn : ∀ a, 0 ≤ P a) (hQnn : ∀ a, 0 ≤ Q a) (hKnn : ∀ a, 0 ≤ K a)
    (hPS : Summable P) (hQS : Summable Q) (hKS : Summable K)
    (hPsum : ∑' a, P a = 1) (hQsum : ∑' a, Q a = 1)
    (hK : ∀ a, Q a ≠ 0 → K a = Q a * InformationTheory.klFun (P a / Q a))
    (hK0 : ∀ a, Q a = 0 → K a = 0)
    (hP0 : ∀ a, Q a = 0 → P a = 0) :
    2 * ((∑' a : ↥{a | Q a ≤ P a}, P a) - (∑' a : ↥{a | Q a ≤ P a}, Q a))^2 ≤ ∑' a, K a := by
  classical
  set S : Set Ω := {a | Q a ≤ P a} with hSdef
  -- Abbreviations for grouped masses.
  set PS : ℝ := ∑' a : S, P a with hPSdef
  set QS : ℝ := ∑' a : S, Q a with hQSdef
  set PC : ℝ := ∑' a : ↥Sᶜ, P a with hPCdef
  set QC : ℝ := ∑' a : ↥Sᶜ, Q a with hQCdef
  have hsplitP : PS + PC = 1 := by
    have h := Summable.tsum_add_tsum_compl (f := P) (s := S)
      (hPS.comp_injective Subtype.val_injective) (hPS.comp_injective Subtype.val_injective)
    rwa [hPsum] at h
  have hsplitQ : QS + QC = 1 := by
    have h := Summable.tsum_add_tsum_compl (f := Q) (s := S)
      (hQS.comp_injective Subtype.val_injective) (hQS.comp_injective Subtype.val_injective)
    rwa [hQsum] at h
  have hPSnn : 0 ≤ PS := tsum_nonneg (fun a => hPnn a)
  have hQSnn : 0 ≤ QS := tsum_nonneg (fun a => hQnn a)
  have hPCnn : 0 ≤ PC := tsum_nonneg (fun a => hPnn a)
  have hQCnn : 0 ≤ QC := tsum_nonneg (fun a => hQnn a)
  have hPSle : PS ≤ 1 := by linarith
  have hQSle : QS ≤ 1 := by linarith
  have hPCle : PC ≤ 1 := by linarith
  have hQCle : QC ≤ 1 := by linarith
  -- Grouped Jensen on each side.
  have hgroup : ∀ (T : Set Ω),
      (∑' a : ↥T, Q a) * InformationTheory.klFun ((∑' a : ↥T, P a) / (∑' a : ↥T, Q a))
        ≤ ∑' a : ↥T, K a := by
    intro T
    by_cases hQT : (∑' a : ↥T, Q a) = 0
    · -- All grouped Q-mass zero ⇒ each K-term on T is zero.
      have hK0T : ∀ a : ↥T, Q a = 0 := by
        intro a
        have hle := (hQS.comp_injective Subtype.val_injective).le_tsum a (fun j _ => hQnn j)
        simp only [Function.comp_apply] at hle
        rw [hQT] at hle
        exact le_antisymm hle (hQnn a)
      rw [hQT]
      simp only [zero_mul]
      exact tsum_nonneg (fun a => hKnn a)
    · have hQTpos : 0 < (∑' a : ↥T, Q a) := lt_of_le_of_ne (tsum_nonneg (fun a => hQnn a)) (Ne.symm hQT)
      -- Weights and points on the subtype.
      set w : ↥T → ℝ := fun a => Q a / (∑' b : ↥T, Q b) with hwdef
      set r : ↥T → ℝ := fun a => P a / Q a with hrdef
      have hw_nn : ∀ a, 0 ≤ w a := fun a => div_nonneg (hQnn a) hQTpos.le
      have hw_summ : Summable w := by
        apply Summable.div_const
        exact hQS.comp_injective Subtype.val_injective
      have hw_sum : ∑' a, w a = 1 := by
        rw [hwdef]
        simp only []
        rw [tsum_div_const]
        exact div_self hQT
      -- Summability of the two Jensen inputs.
      have hKS_T : Summable fun a : ↥T => K a := hKS.comp_injective Subtype.val_injective
      have hwr_term : ∀ a : ↥T, w a * r a = P a / (∑' b : ↥T, Q b) := by
        intro a
        by_cases hQa : Q a = 0
        · simp [hwdef, hrdef, hQa, hP0 a hQa]
        · rw [hwdef, hrdef]
          field_simp
      have hwr_summ : Summable fun a : ↥T => w a * r a := by
        simp only [hwr_term]
        exact (hPS.comp_injective Subtype.val_injective).div_const _
      have hwkr_term : ∀ a : ↥T, w a * InformationTheory.klFun (r a)
          = K a / (∑' b : ↥T, Q b) := by
        intro a
        by_cases hQa : Q a = 0
        · simp [hwdef, hQa, hK0 a]
        · rw [hwdef, hK a hQa]
          field_simp
          ring
      have hwkr_summ : Summable fun a : ↥T => w a * InformationTheory.klFun (r a) := by
        simp only [hwkr_term]
        exact hKS_T.div_const _
      have hJ := tsum_jensen_klFun (w := w) (r := r) hw_nn hw_sum
        (fun a => div_nonneg (hPnn a) (hQnn a)) hw_summ hwr_summ hwkr_summ
      -- Rewrite both sides of Jensen in grouped form.
      have hwr_sum : (∑' a, w a * r a) = (∑' a : ↥T, P a) / (∑' b : ↥T, Q b) := by
        simp only [hwr_term]
        rw [tsum_div_const]
      have hwkr_sum : (∑' a, w a * InformationTheory.klFun (r a))
          = (∑' a : ↥T, K a) / (∑' b : ↥T, Q b) := by
        simp only [hwkr_term]
        rw [tsum_div_const]
      rw [hwr_sum, hwkr_sum] at hJ
      have h2 := (le_div_iff₀ hQTpos).mp hJ
      rwa [mul_comm] at h2
  -- Apply grouping on both sides and binary Pinsker.
  have hS1 := hgroup S
  have hS2 := hgroup Sᶜ
  -- Split ∑' K into the two sides.
  have hKsplit : (∑' a : ↥S, K a) + (∑' a : ↥Sᶜ, K a) = ∑' a, K a :=
    Summable.tsum_add_tsum_compl (hKS.comp_injective Subtype.val_injective)
      (hKS.comp_injective Subtype.val_injective)
  -- Binary KL expansion: QS*klFun(PS/QS) + QC*klFun(PC/QC) (with 0-mass sides
  -- contributing 0 via the convention in hgroup when the mass is 0).
  have hbin_eq : ∀ (X Y : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 →
      (Y = 0 → X = 0) → (Y = 1 → X = 1) →
      2 * (X - Y)^2 ≤ X * Real.log (X / Y) + (1 - X) * Real.log ((1 - X) / (1 - Y)) :=
    fun X Y hX0 hX1 hY0 hY1 hac0 hac1 => binary_pinsker X Y hX0 hX1 hY0 hY1 hac0 hac1
  -- Support conditions for binary Pinsker on (PS, QS).
  have hac0 : QS = 0 → PS = 0 := by
    intro h0
    have hQ0 : ∀ a : ↥S, Q a = 0 := by
      intro a
      have hle := (hQS.comp_injective Subtype.val_injective).le_tsum a (fun j _ => hQnn j)
      simp only [Function.comp_apply] at hle
      rw [← hQSdef] at hle
      rw [h0] at hle
      exact le_antisymm hle (hQnn a)
    rw [hPSdef]
    rw [tsum_congr (fun (a : ↥S) => hP0 (a : Ω) (hQ0 a))]
    simp
  have hac1 : (1:ℝ) - QS = 0 → 1 - PS = 0 := by
    intro h0
    have hQC0 : QC = 0 := by linarith
    have hQ0 : ∀ a : ↥Sᶜ, Q a = 0 := by
      intro a
      have hle := (hQS.comp_injective Subtype.val_injective).le_tsum a (fun j _ => hQnn j)
      simp only [Function.comp_apply] at hle
      rw [← hQCdef] at hle
      rw [hQC0] at hle
      exact le_antisymm hle (hQnn a)
    have hPC0 : PC = 0 := by
      rw [hPCdef]
      rw [tsum_congr (fun (a : ↥Sᶜ) => hP0 (a : Ω) (hQ0 a))]
      simp
    linarith
  -- The binary Pinsker inequality at (PS, QS), using 1 - PS = PC etc.
  have hac1' : QS = 1 → PS = 1 := by
    intro h1
    have h := hac1 (by linarith)
    linarith
  have hbin := hbin_eq PS QS hPSnn hPSle hQSnn hQSle hac0 hac1'
  have ePS : (1:ℝ) - PS = PC := by linarith
  have eQS : (1:ℝ) - QS = QC := by linarith
  rw [ePS, eQS] at hbin
  -- Expand the binary KL terms into klFun form.
  have hexp1 : PS * Real.log (PS / QS) + PC * Real.log (PC / QC)
      = QS * InformationTheory.klFun (PS / QS) + QC * InformationTheory.klFun (PC / QC) - (PS - QS) - (PC - QC) := by
    by_cases hQS0 : QS = 0
    · rw [hQS0, hac0 hQS0]
      by_cases hQC0 : QC = 0
      · have hPC0 : PC = 0 := by linarith [hsplitP, hsplitQ]
        rw [hQC0, hPC0]
        simp [InformationTheory.klFun_apply]
      · have hPC1 : PC = 1 := by linarith [hsplitP, hac0 hQS0]
        have hQC1 : QC = 1 := by linarith [hsplitQ, hQS0]
        simp only [InformationTheory.klFun_apply]
        field_simp
        rw [hPC1, hQC1]
        norm_num
    · by_cases hQC0 : QC = 0
      · have hPC0 : PC = 0 := by
          -- PC = 0 from QC = 0 via support (mirrors hac1 contrapositive):
          have hQ0 : ∀ a : ↥Sᶜ, Q a = 0 := by
            intro a
            have hle := (hQS.comp_injective Subtype.val_injective).le_tsum a (fun j _ => hQnn j)
            simp only [Function.comp_apply] at hle
            rw [← hQCdef] at hle
            rw [hQC0] at hle
            exact le_antisymm hle (hQnn a)
          rw [hPCdef]
          rw [tsum_congr (fun (a : ↥Sᶜ) => hP0 (a : Ω) (hQ0 a))]
          simp
        rw [hQC0, hPC0]
        have hPS1 : PS = 1 := by linarith [hsplitP, hPC0]
        have hQS1 : QS = 1 := by linarith [hsplitQ, hQC0]
        simp [InformationTheory.klFun_apply]
        field_simp
        rw [hPS1, hQS1]
        norm_num
      · simp only [InformationTheory.klFun_apply]
        field_simp
        linear_combination 2 * hsplitP - 2 * hsplitQ
  -- Combine: binary KL ≤ grouped terms ≤ ∑' K.
  have hmain : 2 * (PS - QS)^2 ≤ QS * InformationTheory.klFun (PS / QS) + QC * InformationTheory.klFun (PC / QC) := by
    have h3 : (PS - QS) + (PC - QC) = 0 := by linarith
    linarith [hbin, hexp1, h3]
  have hsum_bound : QS * InformationTheory.klFun (PS / QS) + QC * InformationTheory.klFun (PC / QC)
      ≤ (∑' a : ↥S, K a) + (∑' a : ↥Sᶜ, K a) := by
    have h1 := hgroup S
    have h2 := hgroup Sᶜ
    -- h1, h2 are exactly the grouped bounds in these abbreviations.
    linarith
  rw [hKsplit] at hsum_bound
  -- PS, QS are the stated tsums by definition.
  show 2 * (PS - QS)^2 ≤ ∑' a, K a
  linarith

/-! ### Assembly: PMF Pinsker in ENNReal, from `grouping_klFun`. -/

theorem pinsker_full_l1 {Omega : Type*} (p q : PMF Omega) :
    fullL1 p q ^ 2 / 2 ≤ discreteKLDivergence p q := by
  classical
  -- Real masses and KL-atom terms.
  set P : Omega → ℝ := fun a => (p a).toReal with hPdef
  set Q : Omega → ℝ := fun a => (q a).toReal with hQdef
  set K : Omega → ℝ := fun a => (klAtom (p a) (q a)).toReal with hKdef
  have hp0 : ∀ a, p a ≠ ∞ := fun a => p.apply_ne_top a
  have hq0 : ∀ a, q a ≠ ∞ := fun a => q.apply_ne_top a
  have hPnn0 : ∀ a, 0 ≤ P a := fun a => ENNReal.toReal_nonneg
  have hQnn0 : ∀ a, 0 ≤ Q a := fun a => ENNReal.toReal_nonneg
  have hPsumE : (∑' a, p a : ℝ≥0∞) = 1 := p.tsum_coe
  have hQsumE : (∑' a, q a : ℝ≥0∞) = 1 := q.tsum_coe
  have hPsum0 : (∑' a, p a : ℝ≥0∞) ≠ ∞ := p.tsum_coe_ne_top
  have hQsum0 : (∑' a, q a : ℝ≥0∞) ≠ ∞ := q.tsum_coe_ne_top
  have hPS : Summable P := ENNReal.summable_toReal hPsum0
  have hQS : Summable Q := ENNReal.summable_toReal hQsum0
  have hPsum : ∑' a, P a = 1 := by
    have h := ENNReal.tsum_toReal_eq hp0
    rw [hPsumE] at h
    exact h.symm
  have hQsum : ∑' a, Q a = 1 := by
    have h := ENNReal.tsum_toReal_eq hq0
    rw [hQsumE] at h
    exact h.symm
  -- ENNReal masses are ≤ 1 pointwise (term ≤ tsum = 1).
  have hp_le1 : ∀ a, p a ≤ 1 := by
    intro a
    have h : p a ≤ ∑' b, p b := ENNReal.le_tsum a
    rwa [p.tsum_coe] at h
  have hq_le1 : ∀ a, q a ≤ 1 := by
    intro a
    have h : q a ≤ ∑' b, q b := ENNReal.le_tsum a
    rwa [q.tsum_coe] at h
  -- Trivial case KL = ∞.
  by_cases htop : discreteKLDivergence p q = ∞
  · rw [htop]; exact le_top
  -- Finite case: real KL terms summable.
  have hKLne : (∑' a, klAtom (p a) (q a)) ≠ ∞ := by
    have h := htop
    simp only [discreteKLDivergence] at h
    exact h
  have hKterm_ne : ∀ a, klAtom (p a) (q a) ≠ ∞ := fun a =>
    ENNReal.ne_top_of_tsum_ne_top hKLne a
  have hKS : Summable K := ENNReal.summable_toReal hKLne
  have hKnn0 : ∀ a, 0 ≤ K a := fun a => ENNReal.toReal_nonneg
  -- Finiteness forces absolute continuity: q a = 0 → p a = 0.
  have hac : ∀ a, q a = 0 → p a = 0 := by
    intro a ha
    by_contra hp
    have : klAtom (p a) (q a) = ∞ := by simp [klAtom, hp, ha]
    exact hKterm_ne a this
  -- Real identifications of K.
  have hKeq : ∀ a, Q a ≠ 0 → K a = Q a * InformationTheory.klFun (P a / Q a) := by
    intro a hQa
    have hb0 : q a ≠ 0 := by
      intro h
      apply hQa
      simp [hQdef, h]
    have h := klAtom_eq_ofReal (a := p a) (b := q a) (hq0 a) hb0
    have hKval : K a = (ENNReal.ofReal (Q a * InformationTheory.klFun (P a / Q a))).toReal := by
      rw [hKdef]
      simp only []
      rw [h]
    rw [hKval]
    rw [ENNReal.toReal_ofReal]
    apply mul_nonneg (hQnn0 a)
    exact InformationTheory.klFun_nonneg (div_nonneg (hPnn0 a) (hQnn0 a))
  have hb0_of_Q0 : ∀ a, Q a = 0 → q a = 0 := by
    intro a hQa
    by_contra h
    have hpos : (0:ℝ) < (q a).toReal := ENNReal.toReal_pos h (hq0 a)
    have : Q a ≠ 0 := ne_of_gt hpos
    exact this hQa
  have hK0eq : ∀ a, Q a = 0 → K a = 0 := by
    intro a hQa
    have hb0 : q a = 0 := hb0_of_Q0 a hQa
    have hp_a := hac a hb0
    simp [hKdef, klAtom, hp_a, hb0]
  have hP0eq : ∀ a, Q a = 0 → P a = 0 := by
    intro a hQa
    simp [hPdef, hac a (hb0_of_Q0 a hQa)]
  -- Grouping bound in ℝ.
  set Sgrp : Set Omega := {a | Q a ≤ P a} with hSgrpdef
  have hgroup_bound := grouping_klFun hPnn0 hQnn0 hKnn0 hPS hQS hKS hPsum hQsum hKeq hK0eq hP0eq
  -- Half-L1 identity in ℝ: fullL1.toReal = 2 * (PSgrp - QSgrp), PSgrp,Q Sgrp grouped.
  set PSg : ℝ := ∑' a : ↥Sgrp, P a with hPSgdef
  set QSg : ℝ := ∑' a : ↥Sgrp, Q a with hQSgdef
  have hterm : ∀ a, (((p a - q a) + (q a - p a)) : ℝ≥0∞).toReal = |P a - Q a| := by
    intro a
    have hfin1 : (p a - q a) ≠ ∞ := ne_top_of_le_ne_top (hp0 a) (by exact tsub_le_self)
    have hfin2 : (q a - p a) ≠ ∞ := ne_top_of_le_ne_top (hq0 a) (by exact tsub_le_self)
    rw [ENNReal.toReal_add hfin1 hfin2]
    rcases le_total (q a) (p a) with hab | hab
    · have hqp : q a - p a = 0 := tsub_eq_zero_of_le hab
      rw [hqp, ENNReal.toReal_sub_of_le hab (hp0 a)]
      simp only [ENNReal.toReal_zero, add_zero]
      have hnn : (0:ℝ) ≤ P a - Q a := sub_nonneg.mpr (ENNReal.toReal_mono (hp0 a) hab)
      rw [abs_of_nonneg hnn]
    · rw [ENNReal.toReal_sub_of_le hab (hq0 a), tsub_eq_zero_of_le hab]
      simp only [ENNReal.toReal_zero, zero_add]
      have hnp : P a - Q a ≤ 0 := sub_nonpos.mpr (ENNReal.toReal_mono (hq0 a) hab)
      rw [abs_of_nonpos hnp]
      ring
  -- fullL1 finite and its toReal is the real L1 sum.
  have hfull_ne : fullL1 p q ≠ ∞ := by
    have hle : fullL1 p q ≤ ∑' a, (p a + q a) := by
      apply ENNReal.tsum_le_tsum
      intro a
      exact add_le_add tsub_le_self tsub_le_self
    have hsum : (∑' a, (p a + q a)) ≠ ∞ := by
      rw [ENNReal.tsum_add]
      simp [p.tsum_coe, q.tsum_coe]
    exact ne_top_of_le_ne_top hsum hle
  have hfull_toReal : (fullL1 p q).toReal = ∑' a, |P a - Q a| := by
    have h1 : (fullL1 p q).toReal = ∑' a, (((p a - q a) + (q a - p a)) : ℝ≥0∞).toReal := by
      unfold fullL1
      rw [ENNReal.tsum_toReal_eq]
      intro a
      exact ne_top_of_le_ne_top (by simp [hp0 a, hq0 a]) (add_le_add tsub_le_self tsub_le_self)
    rw [h1]
    exact tsum_congr hterm
  have habs_summ : Summable fun a => |P a - Q a| := by
    refine Summable.of_nonneg_of_le (f := fun a => P a + Q a) (g := fun a => |P a - Q a|) ?_ ?_ ?_
    · intro a; exact abs_nonneg _
    · intro a
      have h1 := hPnn0 a; have h2 := hQnn0 a
      rw [abs_le]
      constructor <;> linarith
    · exact hPS.add hQS
  -- Half identity: ∑' |P-Q| = 2*(PSg - QSg).
  have hhalf : (∑' a, |P a - Q a|) = 2 * (PSg - QSg) := by
    have hsplit_abs : (∑' a, |P a - Q a|)
        = (∑' a : ↥Sgrp, |P a - Q a|) + (∑' a : ↥Sgrpᶜ, |P a - Q a|) := by
      exact (Summable.tsum_add_tsum_compl (habs_summ.comp_injective Subtype.val_injective) (habs_summ.comp_injective Subtype.val_injective)).symm
    have eS : ∀ a : ↥Sgrp, |P a - Q a| = P a - Q a := by
      intro a
      have hle : Q a ≤ P a := a.property
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    have eC : ∀ a : ↥Sgrpᶜ, |P a - Q a| = Q a - P a := by
      intro a
      have hle : ¬ (Q a ≤ P a) := a.property
      have hle2 : P a ≤ Q a := le_of_not_ge hle
      rw [abs_of_nonpos (sub_nonpos.mpr hle2)]
      ring
    rw [hsplit_abs, tsum_congr eS, tsum_congr eC]
    have hPSsumm : Summable fun a : ↥Sgrp => P a := hPS.comp_injective Subtype.val_injective
    have hQSsumm : Summable fun a : ↥Sgrp => Q a := hQS.comp_injective Subtype.val_injective
    have hPCsumm : Summable fun a : ↥Sgrpᶜ => P a := hPS.comp_injective Subtype.val_injective
    have hQC2 : Summable fun a : ↥Sgrpᶜ => Q a := hQS.comp_injective Subtype.val_injective
    rw [hPSsumm.tsum_sub hQSsumm, hQC2.tsum_sub hPCsumm]
    have hsplitP2 : PSg + (∑' a : ↥Sgrpᶜ, P a) = 1 := by
      have h := Summable.tsum_add_tsum_compl (s := Sgrp) (f := P)
        (hPS.comp_injective Subtype.val_injective) (hPS.comp_injective Subtype.val_injective)
      rwa [hPsum] at h
    have hsplitQ2 : QSg + (∑' a : ↥Sgrpᶜ, Q a) = 1 := by
      have h := Summable.tsum_add_tsum_compl (s := Sgrp) (f := Q)
        (hQS.comp_injective Subtype.val_injective) (hQS.comp_injective Subtype.val_injective)
      rwa [hQsum] at h
    linarith
  -- Real Pinsker consequence.
  have hreal : (fullL1 p q).toReal ^ 2 / 2 ≤ (discreteKLDivergence p q).toReal := by
    rw [hfull_toReal, hhalf]
    have hKsum : ∑' a, K a = (discreteKLDivergence p q).toReal := by
      have h := ENNReal.tsum_toReal_eq hKterm_ne
      simp only [hKdef] at *
      -- h : (∑' a, klAtom (p a) (q a)).toReal = ∑' a, (klAtom (p a) (q a)).toReal
      unfold discreteKLDivergence
      rw [h]
    rw [← hKsum]
    have hgb : 2 * (PSg - QSg) ^ 2 ≤ ∑' a, K a := hgroup_bound
    have hnn : (0:ℝ) ≤ PSg - QSg := by
      have hQS' : Summable fun a : ↥Sgrp => Q a := hQS.comp_injective Subtype.val_injective
      have hPS' : Summable fun a : ↥Sgrp => P a := hPS.comp_injective Subtype.val_injective
      have hle : QSg ≤ PSg := Summable.tsum_le_tsum (fun a => a.property) hQS' hPS'
      linarith
    -- (2*d)^2/2 = 2*d^2
    have heq : (2 * (PSg - QSg)) ^ 2 / 2 = 2 * (PSg - QSg) ^ 2 := by ring
    rw [heq]
    exact hgb
  -- Convert back to ENNReal: ofReal LHS = fullL1^2/2, and ofReal monotone.
  have hfinL : (fullL1 p q ^ 2 / 2 : ℝ≥0∞) ≠ ∞ := by
    have hsq : (fullL1 p q ^ 2 : ℝ≥0∞) ≠ ∞ := by simp [hfull_ne]
    have hle2 : (fullL1 p q ^ 2 / 2 : ℝ≥0∞) ≤ fullL1 p q ^ 2 := by
      have hh : (fullL1 p q ^ 2 / 2 : ℝ≥0∞) = fullL1 p q ^ 2 * ((2:ℝ≥0∞)⁻¹) := by rw [div_eq_mul_inv]
      rw [hh]
      calc fullL1 p q ^ 2 * (2:ℝ≥0∞)⁻¹ ≤ fullL1 p q ^ 2 * 1 := by
            apply mul_le_mul le_rfl _ bot_le bot_le
            rw [ENNReal.inv_le_one]
            norm_num
        _ = fullL1 p q ^ 2 := mul_one _
    exact ne_top_of_le_ne_top hsq hle2
  have hofReal : ENNReal.ofReal ((fullL1 p q).toReal ^ 2 / 2) = fullL1 p q ^ 2 / 2 := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2), ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    rw [ENNReal.ofReal_toReal hfull_ne]
    norm_num
  have hle_ofReal : ENNReal.ofReal ((fullL1 p q).toReal ^ 2 / 2) ≤ discreteKLDivergence p q := by
    have h1 : ENNReal.ofReal ((fullL1 p q).toReal ^ 2 / 2)
        ≤ ENNReal.ofReal ((discreteKLDivergence p q).toReal) := ENNReal.ofReal_le_ofReal hreal
    have hKLne' : discreteKLDivergence p q ≠ ∞ := htop
    rwa [ENNReal.ofReal_toReal hKLne'] at h1
  rwa [hofReal] at hle_ofReal

end PinskerBridge3783

theorem solution {Omega : Type*} (p q : PMF Omega) :
    QAlgorithms.Papers.Independent.Intake100.P73.fullL1 p q ^ 2 / 2 ≤ QAlgorithms.Papers.Independent.Intake100.P73.discreteKLDivergence p q :=
  PinskerBridge3783.pinsker_full_l1 p q

