-- Prove2me | Definitions.hex_1e.hex_7d.Def_YuQ9_E798
-- name    : YuQ9_E798
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T10:36:39.519566+00:00
-- url     : https://prove2.me/theorems/1e7dcbb4-6337-5a50-a986-f01eec101c8e

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Definitions.hex_12.hex_c0.Def_YuQ9_E797
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Borell's Reverse Hypercontractivity & `√·`-RHC (Section 5.1, Rows 99–102)

This module proves:

1. **Reverse Minkowski in `L^s` (`0 < s ≤ 1`)**:
   `((E[F^s])^{1/s} + (E[G^s])^{1/s})^s ≤ E[(F + G)^s]` for nonnegative `F, G`.
2. **General Borell Reverse Hypercontractivity (`reverse_hc_nonneg`)**:
   for `0 < q ≤ p < 1`, `0 ≤ r`, `r² ≤ (1 - p) / (1 - q)`, and nonnegative `h`,
   `(E[h^p])^{q / p} ≤ E[(T_r h)^q]`.
3. **Borell `√·`-Reverse Hypercontractivity (`sqrt_reverse_hc_nonneg`, `sqrt_reverse_hc_indicator`)**:
   for any `{0, 1}`-valued indicator `h` with mean `μ = E[h]` and `0 ≤ r ≤ r₀ ≤ 1`,
   `μ^{1 / (2 - r₀^2)} ≤ μ^{1 / (2 - r^2)} ≤ E[√(T_r h)]`.
4. **Concave secant linearization (`neg_rpow_le_upper_secant`)** for Rows 99–102.
-/

namespace YuQ9.HC

open Finset QStab

universe u

section ReverseHC

variable {α : Type u} [Fintype α] [DecidableEq α]

/-- Concavity of `x ↦ x^s` on `[0, ∞)` for `0 < s ≤ 1`. -/
lemma concaveOn_rpow_Ici {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ s) := by
  have hcont : ContinuousOn (fun x : ℝ => x ^ s) (Set.Ici 0) :=
    (continuous_id.rpow_const fun _ => Or.inr hs0.le).continuousOn
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => t ^ s) (s * x ^ (s - 1)) x := by
    intro x hx
    simpa using (hasDerivAt_id x).rpow_const (Or.inl hx.ne')
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0) hcont ?_ ?_
  · intro x hx
    rw [interior_Ici] at hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ici] at hx hy
    rw [(hderiv x hx).deriv, (hderiv y hy).deriv]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hs0.le

/-- Reverse Minkowski inequality in `L^s` for `0 < s ≤ 1` and nonnegative `F, G`:
`((E[F^s])^{1/s} + (E[G^s])^{1/s})^s ≤ E[(F + G)^s]`. -/
lemma E_add_rpow_ge {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {F G : (α → Bool) → ℝ}
    (hF : ∀ x, 0 ≤ F x) (hG : ∀ x, 0 ≤ G x) :
    (E (fun x => F x ^ s) ^ (1 / s) + E (fun x => G x ^ s) ^ (1 / s)) ^ s ≤
      E (fun x => (F x + G x) ^ s) := by
  set A : ℝ := E (fun x => F x ^ s) ^ (1 / s)
  set B : ℝ := E (fun x => G x ^ s) ^ (1 / s)
  have hFs_nn : 0 ≤ E (fun x => F x ^ s) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hF x) s
  have hGs_nn : 0 ≤ E (fun x => G x ^ s) := QStab.HC.E_nonneg_of fun x => Real.rpow_nonneg (hG x) s
  have hA_nn : 0 ≤ A := Real.rpow_nonneg hFs_nn _
  have hB_nn : 0 ≤ B := Real.rpow_nonneg hGs_nn _
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hFs0 : E (fun x => F x ^ s) = 0 := by
      have : A ^ s = E (fun x => F x ^ s) := by
        dsimp [A]; rw [← Real.rpow_mul hFs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
      rw [← hA0, Real.zero_rpow hs0.ne'] at this; exact this.symm
    have hFz : ∀ x, F x = 0 := fun x => by
      have := QStab.HC.eq_zero_of_E_nonpos (f := fun x => F x ^ s)
        (fun x => Real.rpow_nonneg (hF x) s) hFs0.le x
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hF x) (Ne.symm hne)) s
      linarith
    simp only [hFz, zero_add, ← hA0]
    dsimp [B]
    rw [← Real.rpow_mul hGs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
  rcases eq_or_lt_of_le hB_nn with hB0 | hB_pos
  · have hGs0 : E (fun x => G x ^ s) = 0 := by
      have : B ^ s = E (fun x => G x ^ s) := by
        dsimp [B]; rw [← Real.rpow_mul hGs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
      rw [← hB0, Real.zero_rpow hs0.ne'] at this; exact this.symm
    have hGz : ∀ x, G x = 0 := fun x => by
      have := QStab.HC.eq_zero_of_E_nonpos (f := fun x => G x ^ s)
        (fun x => Real.rpow_nonneg (hG x) s) hGs0.le x
      by_contra hne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne (hG x) (Ne.symm hne)) s
      linarith
    simp only [hGz, add_zero, ← hB0]
    dsimp [A]
    rw [← Real.rpow_mul hFs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
  have hAB : 0 < A + B := add_pos hA_pos hB_pos
  have hconc := concaveOn_rpow_Ici hs0 hs1
  have hpt : ∀ x, (A / (A + B)) * (F x / A) ^ s + (B / (A + B)) * (G x / B) ^ s ≤
      ((F x + G x) / (A + B)) ^ s := by
    intro x
    have hcomb : (F x + G x) / (A + B) = (A / (A + B)) * (F x / A) + (B / (A + B)) * (G x / B) := by
      field_simp [hA_pos.ne', hB_pos.ne', hAB.ne']
    rw [hcomb]
    have hc := hconc.2 (div_nonneg (hF x) hA_pos.le) (div_nonneg (hG x) hB_pos.le)
      (div_nonneg hA_pos.le hAB.le) (div_nonneg hB_pos.le hAB.le)
      (by field_simp [hAB.ne'])
    simpa [smul_eq_mul] using hc
  have hE := E_mono hpt
  rw [E_add, E_smul, E_smul] at hE
  have hE1 : E (fun x => (F x / A) ^ s) = 1 := by
    have : (fun x => (F x / A) ^ s) = fun x => A ^ (-s) * F x ^ s := by
      funext x; rw [Real.div_rpow (hF x) hA_pos.le, div_eq_inv_mul, Real.rpow_neg hA_pos.le]
    rw [this, E_smul]
    have hAs : A ^ s = E (fun x => F x ^ s) := by
      dsimp [A]; rw [← Real.rpow_mul hFs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
    rw [← hAs, Real.rpow_neg hA_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hA_pos s).ne']
  have hE2 : E (fun x => (G x / B) ^ s) = 1 := by
    have : (fun x => (G x / B) ^ s) = fun x => B ^ (-s) * G x ^ s := by
      funext x; rw [Real.div_rpow (hG x) hB_pos.le, div_eq_inv_mul, Real.rpow_neg hB_pos.le]
    rw [this, E_smul]
    have hBs : B ^ s = E (fun x => G x ^ s) := by
      dsimp [B]; rw [← Real.rpow_mul hGs_nn, one_div_mul_cancel hs0.ne', Real.rpow_one]
    rw [← hBs, Real.rpow_neg hB_pos.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hB_pos s).ne']
  rw [hE1, hE2, mul_one, mul_one, show A / (A + B) + B / (A + B) = 1 by field_simp [hAB.ne']] at hE
  have hscale : E (fun x => ((F x + G x) / (A + B)) ^ s) =
      E (fun x => (F x + G x) ^ s) / (A + B) ^ s := by
    have : (fun x => ((F x + G x) / (A + B)) ^ s) = fun x => ((A + B) ^ s)⁻¹ * (F x + G x) ^ s := by
      funext x; rw [Real.div_rpow (add_nonneg (hF x) (hG x)) hAB.le, div_eq_inv_mul]
    rw [this, E_smul, div_eq_inv_mul]
  rw [hscale, one_le_div (Real.rpow_pos_of_pos hAB s)] at hE
  exact hE

/-- **Borell's General Reverse Hypercontractive Inequality**:
for `0 < q ≤ p < 1`, `0 ≤ r`, `r² ≤ (1 - p) / (1 - q)`, and nonnegative `h : (ι → Bool) → ℝ`,
`(E[h^p])^{q / p} ≤ E[(T_r h)^q]`. -/
theorem reverse_hc_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q p r : ℝ} (hq : 0 < q) (hqp : q ≤ p) (hp : p < 1)
    (hr0 : 0 ≤ r) (hr : r ^ 2 ≤ (1 - p) / (1 - q))
    {h : (ι → Bool) → ℝ} (hh : ∀ x, 0 ≤ h x) :
    E (fun x => h x ^ p) ^ (q / p) ≤ E (fun x => T r h x ^ q) := by
  have hp0 : 0 < p := by linarith
  have hr1 : r ≤ 1 := by
    have h1 : (1 - p) / (1 - q) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    nlinarith
  have habs_r : |r| ≤ 1 := abs_le.mpr ⟨by linarith, hr1⟩
  suffices ∀ (h : (ι → Bool) → ℝ), (∀ x, 0 ≤ h x) →
      E (fun x => h x ^ p) ^ (q / p) ≤ E (fun x => T r h x ^ q) from this h hh
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (h : (α → Bool) → ℝ), (∀ x, 0 ≤ h x) →
      E (fun x => h x ^ p) ^ (q / p) ≤ E (fun x => T r h x ^ q)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα h hh
    have h1 := hα (fun y => h (y ∘ e.symm)) (fun y => hh _)
    rw [show (fun x => T r (fun y => h (y ∘ e.symm)) x ^ q) = (fun x => T r h (x ∘ e.symm) ^ q)
      from funext fun x => by rw [QStab.HC.T_comp_equiv e r h x]] at h1
    rwa [QStab.HC.E_comp_equiv e (fun z => T r h z ^ q),
      QStab.HC.E_comp_equiv e (fun z => h z ^ p)] at h1
  · intro α _ _ _ h hh
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true), QStab.HC.E_of_isEmpty _ (fun _ => true),
      QStab.HC.T_of_isEmpty, ← Real.rpow_mul (hh _), mul_div_cancel₀ q hp0.ne']
  · intro α _ _ ih h hh
    set hT : (α → Bool) → ℝ := fun y => h (QStab.HC.ocons true y)
    set hF : (α → Bool) → ℝ := fun y => h (QStab.HC.ocons false y)
    have hhT : ∀ y, 0 ≤ hT y := fun y => hh _
    have hhF : ∀ y, 0 ≤ hF y := fun y => hh _
    have hTrT : ∀ y, 0 ≤ T r hT y := fun y => T_nonneg habs_r hhT y
    have hTrF : ∀ y, 0 ≤ T r hF y := fun y => T_nonneg habs_r hhF y
    have hE_rhs : E (fun x => T r h x ^ q) =
        E (fun y => (((1 + r) / 2 * T r hT y + (1 - r) / 2 * T r hF y) ^ q +
                     ((1 - r) / 2 * T r hT y + (1 + r) / 2 * T r hF y) ^ q) / 2) := by
      rw [QStab.HC.E_option, QStab.HC.E_half_add]
      congr 1; funext y
      simp only [T_option_split, if_true, Bool.false_eq_true, if_false]; rfl
    have hE_lhs : E (fun x => h x ^ p) = (E (fun y => hT y ^ p) + E (fun y => hF y ^ p)) / 2 := by
      rw [QStab.HC.E_option]
    rw [hE_lhs, hE_rhs]
    have hstep1 : E (fun y => ((T r hT y ^ p + T r hF y ^ p) / 2) ^ (q / p)) ≤
        E (fun y => (((1 + r) / 2 * T r hT y + (1 - r) / 2 * T r hF y) ^ q +
                     ((1 - r) / 2 * T r hT y + (1 + r) / 2 * T r hF y) ^ q) / 2) :=
      E_mono fun y => two_point_reverse_hc hq hqp hp hr0 hr (hTrT y) (hTrF y)
    have hs0 : 0 < q / p := div_pos hq hp0
    have hs1 : q / p ≤ 1 := (div_le_one hp0).mpr hqp
    have hmink := E_add_rpow_ge (s := q / p) hs0 hs1
      (F := fun y => T r hT y ^ p / 2) (G := fun y => T r hF y ^ p / 2)
      (fun y => div_nonneg (Real.rpow_nonneg (hTrT y) p) (by norm_num))
      (fun y => div_nonneg (Real.rpow_nonneg (hTrF y) p) (by norm_num))
    have hsum_eq : (fun y => (T r hT y ^ p / 2 + T r hF y ^ p / 2) ^ (q / p)) =
        fun y => ((T r hT y ^ p + T r hF y ^ p) / 2) ^ (q / p) := by
      funext y; rw [← add_div]
    rw [hsum_eq] at hmink
    have hsimp_term : ∀ g : (α → Bool) → ℝ, (∀ y, 0 ≤ g y) →
        E (fun y => g y ^ p) / 2 ≤ E (fun y => (T r g y ^ p / 2) ^ (q / p)) ^ (1 / (q / p)) := by
      intro g hg
      have hTg : ∀ y, 0 ≤ T r g y := fun y => T_nonneg habs_r hg y
      have hrew : (fun y => (T r g y ^ p / 2) ^ (q / p)) =
          fun y => (1 / 2 : ℝ) ^ (q / p) * T r g y ^ q := by
        funext y
        rw [div_eq_mul_inv, mul_comm, ← one_div, Real.mul_rpow (by norm_num) (Real.rpow_nonneg (hTg y) p),
          ← Real.rpow_mul (hTg y), mul_div_cancel₀ q hp0.ne']
      rw [hrew, E_smul, Real.mul_rpow (Real.rpow_nonneg (by norm_num) _)
        (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hTg y) q),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
        mul_one_div_cancel hs0.ne', Real.rpow_one]
      have hih := ih g hg
      have hqp_inv : 0 ≤ 1 / (q / p) := by positivity
      have hpow := Real.rpow_le_rpow
        (Real.rpow_nonneg (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hg y) p) _) hih hqp_inv
      rw [← Real.rpow_mul (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hg y) p),
        mul_one_div_cancel hs0.ne', Real.rpow_one] at hpow
      linarith
    have hT_bd := hsimp_term hT hhT
    have hF_bd := hsimp_term hF hhF
    have hnn : 0 ≤ (E (fun y => hT y ^ p) + E (fun y => hF y ^ p)) / 2 :=
      div_nonneg (add_nonneg (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hhT y) p)
        (QStab.HC.E_nonneg_of fun y => Real.rpow_nonneg (hhF y) p)) (by norm_num)
    calc ((E (fun y => hT y ^ p) + E (fun y => hF y ^ p)) / 2) ^ (q / p)
        ≤ (E (fun y => (T r hT y ^ p / 2) ^ (q / p)) ^ (1 / (q / p)) +
           E (fun y => (T r hF y ^ p / 2) ^ (q / p)) ^ (1 / (q / p))) ^ (q / p) := by
          apply Real.rpow_le_rpow hnn _ hs0.le
          linarith
      _ ≤ E (fun y => ((T r hT y ^ p + T r hF y ^ p) / 2) ^ (q / p)) := hmink
      _ ≤ _ := hstep1

/-- **Borell `√·`-Reverse Hypercontractivity** for nonnegative functions (`0 < r ≤ 1`):
`(E[h^{(2 - r²)/2}])^{1 / (2 - r²)} ≤ E[√(T_r h)]`. -/
theorem sqrt_reverse_hc_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {h : (ι → Bool) → ℝ} (hh : ∀ x, 0 ≤ h x) :
    E (fun x => h x ^ ((2 - r ^ 2) / 2)) ^ (1 / (2 - r ^ 2)) ≤
      E (fun x => Real.sqrt (T r h x)) := by
  set p : ℝ := (2 - r ^ 2) / 2
  have hq : (0 : ℝ) < 1 / 2 := by norm_num
  have hqp : (1 / 2 : ℝ) ≤ p := by dsimp [p]; nlinarith
  have hp1 : p < 1 := by dsimp [p]; nlinarith [sq_pos_of_pos hr0]
  have hreq : r ^ 2 ≤ (1 - p) / (1 - 1 / 2) := by
    have : (1 - p) / (1 - 1 / 2 : ℝ) = r ^ 2 := by dsimp [p]; ring
    linarith
  have hrhc := reverse_hc_nonneg hq hqp hp1 hr0.le hreq hh
  have hexp : (1 / 2 : ℝ) / p = 1 / (2 - r ^ 2) := by
    dsimp [p]; field_simp [show 2 - r ^ 2 ≠ 0 by nlinarith]
  have hsqrt : (fun x => T r h x ^ (1 / 2 : ℝ)) = fun x => Real.sqrt (T r h x) := by
    funext x; rw [Real.sqrt_eq_rpow]
  rwa [hexp, hsqrt] at hrhc

/-- **Borell `√·`-Reverse Hypercontractivity for Indicators** (Section 5.1, Rows 99–102):
for any `{0, 1}`-valued indicator `h` with mean `μ = E[h]` and `0 ≤ r ≤ r₀ ≤ 1`,
`μ^{1 / (2 - r₀^2)} ≤ μ^{1 / (2 - r^2)} ≤ E[√(T_r h)]`. -/
theorem sqrt_reverse_hc_indicator {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {h : (ι → Bool) → ℝ} (hh : ∀ x, h x = 0 ∨ h x = 1) :
    E h ^ (1 / (2 - r₀ ^ 2)) ≤ E (fun x => Real.sqrt (T r h x)) := by
  have hh0 : ∀ x, 0 ≤ h x := fun x => by rcases hh x with h0 | h1 <;> linarith
  have hh1 : ∀ x, h x ≤ 1 := fun x => by rcases hh x with h0 | h1 <;> linarith
  have hE0 : 0 ≤ E h := QStab.HC.E_nonneg_of hh0
  have hE1 : E h ≤ 1 := by simpa [E_const] using E_mono (g := fun _ => (1 : ℝ)) hh1
  have hr1 : r ≤ 1 := le_trans hrr₀ hr₀1
  have hbase : E h ^ (1 / (2 - r ^ 2)) ≤ E (fun x => Real.sqrt (T r h x)) := by
    rcases eq_or_lt_of_le hr0 with rfl | hr_pos
    · have hT0 : ∀ x, T 0 h x = E h := by
        intro x
        rw [T_eq_sum_fc]
        have honly : ∀ S : Finset ι, S ≠ ∅ → (0 : ℝ) ^ S.card * fc h S * chi S x = 0 := by
          intro S hS; rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]; ring
        rw [Finset.sum_eq_single ∅ (fun S _ hS => honly S hS) (by simp)]
        simp [fc_empty, chi_empty]
      simp only [hT0, E_const, sq, mul_zero, sub_zero, Real.sqrt_eq_rpow, le_refl]
    · have h1 := sqrt_reverse_hc_nonneg hr_pos hr1 hh0
      have hpow : (fun x => h x ^ ((2 - r ^ 2) / 2)) = h := by
        funext x
        rcases hh x with h0 | h1
        · rw [h0, Real.zero_rpow (by nlinarith)]
        · rw [h1, Real.one_rpow]
      rwa [hpow] at h1
  refine le_trans ?_ hbase
  have hexp_le : 1 / (2 - r ^ 2) ≤ 1 / (2 - r₀ ^ 2) := by
    apply one_div_le_one_div_of_le (by nlinarith)
    nlinarith
  rcases eq_or_lt_of_le hE0 with hEz | hEp
  · rw [← hEz, Real.zero_rpow (ne_of_gt (div_pos one_pos (by nlinarith))),
      Real.zero_rpow (ne_of_gt (div_pos one_pos (by nlinarith)))]
  · exact Real.rpow_le_rpow_of_exponent_ge hEp hE1 hexp_le

/-- Concave upper secant for `-μ^e` (`0 < e ≤ 1`) on `[μ_lo, μ_hi] ⊆ [0, ∞)`:
if `l_lo ≤ μ_lo^e` and `l_hi ≤ μ_hi^e`, then
`-μ^e ≤ -l_lo - ((l_hi - l_lo) / (μ_hi - μ_lo)) * (μ - μ_lo)` (and `-μ^e ≤ -l_lo` when `μ_lo = μ_hi`). -/
theorem neg_rpow_le_upper_secant {e μ_lo μ_hi μ l_lo l_hi : ℝ}
    (he0 : 0 < e) (he1 : e ≤ 1) (h0 : 0 ≤ μ_lo) (hlo : μ_lo ≤ μ) (hhi : μ ≤ μ_hi)
    (hl_lo : l_lo ≤ μ_lo ^ e) (hl_hi : l_hi ≤ μ_hi ^ e) :
    -μ ^ e ≤ if μ_lo = μ_hi then -l_lo else
      -l_lo + (-l_hi - (-l_lo)) / (μ_hi - μ_lo) * (μ - μ_lo) := by
  split_ifs with heq
  · have : μ = μ_lo := by linarith
    rw [this]; linarith
  · have hlt : μ_lo < μ_hi := lt_of_le_of_ne (le_trans hlo hhi) heq
    set t : ℝ := (μ - μ_lo) / (μ_hi - μ_lo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hμ : μ = (1 - t) * μ_lo + t * μ_hi := by
      dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have hconc := (concaveOn_rpow_Ici he0 he1).2 h0 (le_trans h0 (le_trans hlo hhi))
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconc
    rw [← hμ] at hconc
    have hlb : (1 - t) * l_lo + t * l_hi ≤ μ ^ e := by
      calc (1 - t) * l_lo + t * l_hi ≤ (1 - t) * μ_lo ^ e + t * μ_hi ^ e := by gcongr
        _ ≤ μ ^ e := hconc
    have hlin : -((1 - t) * l_lo + t * l_hi) = -l_lo + (-l_hi - (-l_lo)) / (μ_hi - μ_lo) * (μ - μ_lo) := by
      dsimp [t]; ring
    linarith

end ReverseHC

end YuQ9.HC
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# YuQ9: Specification (Trusted Statement File)

Standalone formal statements of **Lei Yu's symmetric `q`-stability conjecture**
(Conjecture 1.4, *Ann. Appl. Probab.* **36** (2026), no. 6, 4842--4880) across the entire
correlation interval `ρ ∈ [-1, 1]`, for all finite dimensions `N ≥ 0`, for both balanced Boolean
(`{-1, 1}`-valued) and balanced bounded (`[-1, 1]`-valued) functions on the discrete cube
`{-1, 1}^N`, and across the full exponent range **`q ∈ [1/2, 9]`** (including the `q → 1`
Shannon-entropy limit, i.e., balanced Courtade--Kumar, and strict dictator-only equality cases):

* **Stage H0 (Intermediate exponents `q ∈ [1/2, 2]` and Balanced Courtade--Kumar `q = 1`):**
  Obtained directly from the already-formalized `q = 1/2` theorem (`YuHalf`) together with the
  exponential Descartes rule of signs and convex-hull extremality.
* **Stage H1 (Endpoint `q = 9`):**
  `E[F_9(T_ρ f)] ≤ F_9(|ρ|)` for all `ρ ∈ [-1, 1]`, where
  `F_9(t) = 36 t^2 + 126 t^4 + 84 t^6 + 9 t^8 = 256 S_9(t) - 1`, with equality for `0 < |ρ| < 1`
  if and only if `f` is a signed dictator.
* **Stage H2 (Full `q ∈ [2, 9]` and `q ∈ [1, 9]` Conjecture 1.4):**
  `E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for every `q ∈ [1, 9]` and `ρ ∈ [-1, 1]`, where
  `S_q(t) = ((1 + t)/2)^q + ((1 - t)/2)^q`, with equality for `1 < q ≤ 9` and `0 < |ρ| < 1`
  if and only if `f` is a signed dictator.

This file imports only Mathlib modules and contains only plain definitions, `Prop` statements of
the headlines, and self-contained sanity `example`s. Every headline theorem proved in
`YuQ9/Headline.lean` has a type that is literally one of the `Prop` definitions below.

## The Model

* A point of the cube `{-1, 1}^N` is `x : Fin N → Bool`, with `true` read as `+1` and `false` as
  `-1`; every dimension `N ≥ 0` is included.
* The uniform expectation is `expect f = 2^{-N} Σ_x f(x)`.
* `f` is *balanced* if `Σ_x f(x) = 0` (equivalently `expect f = 0`), *Boolean* if `f(x) ∈ {1, -1}`
  for all `x`, and *bounded* if `|f(x)| ≤ 1` for all `x`.
* `f` is a *dictator* (including anti-dictators) if `f = x_i` or `f = -x_i` for some coordinate
  `i : Fin N`.
* `noiseOp ρ f` is the Bonami--Beckner noise operator `T_ρ f`, defined directly via its product
  transition kernel: each coordinate agrees independently with weight `(1 + ρ)/2` and flips with
  weight `(1 - ρ)/2`.
* `Sq q t = ((1 + t) / 2) ^ q + ((1 - t) / 2) ^ q`, `F9 t = 36 t^2 + 126 t^4 + 84 t^6 + 9 t^8`,
  and `h2 p = -(p * log p + (1 - p) * log (1 - p))` (natural-logarithm binary entropy, with
  Mathlib's standard `Real.log 0 = 0` giving `h2 0 = h2 1 = 0`).
-/

namespace YuQ9.Spec

/-! ## The Cube, Uniform Expectation, and Function Classes -/

/-- The uniform average `E f = 2^{-N} Σ_{x ∈ {-1,1}^N} f(x)` of a real function on the discrete cube. -/
noncomputable def expect {N : ℕ} (f : (Fin N → Bool) → ℝ) : ℝ :=
  (∑ x, f x) / 2 ^ N

/-- `f` is balanced: `E f = 0`, i.e. `Σ_x f(x) = 0`. -/
def IsBalanced {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∑ x, f x = 0

/-- `f` is Boolean: every value of `f` is `1` or `-1`. -/
def IsBoolean {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, f x = 1 ∨ f x = -1

/-- `f` is bounded: every value of `f` lies in `[-1, 1]`. -/
def IsBounded {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x, |f x| ≤ 1

/-- `f` is a dictator (or anti-dictator): `f = x_i` or `f = -x_i` for some coordinate `i : Fin N`,
where `x_i = 1` if `x i = true` and `x_i = -1` if `x i = false`. -/
def IsDictator {N : ℕ} (f : (Fin N → Bool) → ℝ) : Prop :=
  ∃ i : Fin N, (∀ x, f x = if x i then 1 else -1) ∨ (∀ x, f x = if x i then -1 else 1)

/-! ## The Bonami–Beckner Noise Operator -/

/-- The Bonami–Beckner noise kernel `∏_i k_ρ(x_i, y_i)`, where `k_ρ(a, b) = (1 + ρ)/2` if `a = b` and
`(1 - ρ)/2` otherwise. For `ρ ∈ [-1, 1]` this is the probability that a `ρ`-correlated copy of `x` equals `y`. -/
noncomputable def noiseKernel {N : ℕ} (ρ : ℝ) (x y : Fin N → Bool) : ℝ :=
  ∏ i, if x i = y i then (1 + ρ) / 2 else (1 - ρ) / 2

/-- The Bonami–Beckner noise operator `(T_ρ f)(x) = Σ_y noiseKernel ρ x y · f(y)`. -/
noncomputable def noiseOp {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) (x : Fin N → Bool) : ℝ :=
  ∑ y, noiseKernel ρ x y * f y

/-! ## Symmetric `q`-Stability Functionals `Sq`, `F9`, and Binary Entropy `h2` -/

/-- Symmetric `q`-stability potential `S_q(t) = ((1 + t)/2)^q + ((1 - t)/2)^q`. -/
noncomputable def Sq (q t : ℝ) : ℝ :=
  ((1 + t) / 2) ^ q + ((1 - t) / 2) ^ q

/-- Exact shifted polynomial potential at `q = 9`: `F_9(t) = 36 t^2 + 126 t^4 + 84 t^6 + 9 t^8 = 256 S_9(t) - 1`. -/
def F9 (t : ℝ) : ℝ :=
  36 * t ^ 2 + 126 * t ^ 4 + 84 * t ^ 6 + 9 * t ^ 8

/-- Natural-logarithm binary entropy `h_2(p) = -p ln p - (1 - p) ln(1 - p)` (with `0 · ln 0 = 0`). -/
noncomputable def h2 (p : ℝ) : ℝ :=
  -(p * Real.log p + (1 - p) * Real.log (1 - p))

/-! ## Stage H0: Balanced Courtade–Kumar (`q = 1`) and `q ∈ [1/2, 2]` (All `ρ ∈ [-1, 1]`) -/

/-- **H0a (Balanced Courtade–Kumar, bounded):** For every `N ≥ 0`, every balanced bounded
`f : {-1,1}^N → [-1,1]`, and every `ρ ∈ [-1, 1]`, `E[h_2((1 + T_ρ f)/2)] ≥ h_2((1 + |ρ|)/2)`. -/
def YuBalancedCKBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      h2 ((1 + |ρ|) / 2) ≤ expect (fun x => h2 ((1 + noiseOp ρ f x) / 2))

/-- **H0b (Balanced Courtade–Kumar equality cases):** For `0 < |ρ| < 1`, equality holds iff `f` is a dictator. -/
def YuBalancedCKBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => h2 ((1 + noiseOp ρ f x) / 2)) = h2 ((1 + |ρ|) / 2) ↔ IsDictator f)

/-- **H0c (`q ∈ [1/2, 1]` bounded inequality):** For `1/2 ≤ q ≤ 1` and `|ρ| ≤ 1`,
`S_q(|ρ|) ≤ E[S_q(T_ρ f)]`. -/
def YuQHalfToOneBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 / 2 ≤ q → q ≤ 1 →
      Sq q |ρ| ≤ expect (fun x => Sq q (noiseOp ρ f x))

/-- **H0d (`q ∈ [1/2, 1)` bounded equality cases):** For `1/2 ≤ q < 1` and `0 < |ρ| < 1`,
equality holds iff `f` is a dictator. -/
def YuQHalfToOneBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 / 2 ≤ q → q < 1 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-- **H0e (`q ∈ [1, 2]` bounded inequality):** For `1 ≤ q ≤ 2` and `|ρ| ≤ 1`,
`E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
def YuQOneToTwoBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 2 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H0f (`q ∈ (1, 2]` bounded equality cases):** For `1 < q ≤ 2` and `0 < |ρ| < 1`,
equality holds iff `f` is a dictator. -/
def YuQOneToTwoBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 2 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-! ## Stage H1: Endpoint `q = 9` Across All `ρ ∈ [-1, 1]` -/

/-- **H1a (`q = 9` Boolean inequality):** For all `N ≥ 0`, balanced Boolean `f`, and `|ρ| ≤ 1`,
`E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
def YuQ9AtNineBoolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|

/-- **H1b (`q = 9` bounded inequality):** For all `N ≥ 0`, balanced bounded `f`, and `|ρ| ≤ 1`,
`E[F_9(T_ρ f)] ≤ F_9(|ρ|)`. -/
def YuQ9AtNineBounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 →
      expect (fun x => F9 (noiseOp ρ f x)) ≤ F9 |ρ|

/-- **H1c (`q = 9` bounded equality cases):** For `0 < |ρ| < 1`, equality holds iff `f` is a dictator. -/
def YuQ9AtNineBoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 →
      (expect (fun x => F9 (noiseOp ρ f x)) = F9 |ρ| ↔ IsDictator f)

/-! ## Stage H2: Full Lei Yu Conjecture 1.4 Across `q ∈ [2, 9]` and `q ∈ [1, 9]`, All `ρ ∈ [-1, 1]` -/

/-- **H2a (Theorem 1.1: `q ∈ [2, 9]`, Boolean):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
def YuQ9Interval29Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 2 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H2b (Corollary 1.2: `q ∈ [1, 9]`, Boolean):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)`. -/
def YuQ9Interval19Boolean : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBoolean f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H2c (`q ∈ [1, 9]`, bounded lift):** `E[S_q(T_ρ f)] ≤ S_q(|ρ|)` for all balanced `[-1, 1]`-valued `f`. -/
def YuQ9Interval19Bounded : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → |ρ| ≤ 1 → 1 ≤ q → q ≤ 9 →
      expect (fun x => Sq q (noiseOp ρ f x)) ≤ Sq q |ρ|

/-- **H2d (`q ∈ (1, 9]` bounded equality cases):** For `1 < q ≤ 9` and `0 < |ρ| < 1`,
`E[S_q(T_ρ f)] = S_q(|ρ|) ↔ IsDictator f`. -/
def YuQ9Interval19BoundedEq : Prop :=
  ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ q : ℝ),
    IsBalanced f → IsBounded f → 0 < |ρ| → |ρ| < 1 → 1 < q → q ≤ 9 →
      (expect (fun x => Sq q (noiseOp ρ f x)) = Sq q |ρ| ↔ IsDictator f)

/-! ## Non-Vacuity & Edge-Case Sanity Checks (more in `YuQ9/SpecSanity.lean`) -/

/-- Special values of `F9` and `h2`. -/
example : F9 0 = 0 ∧ F9 1 = 255 ∧ F9 (-1) = 255 ∧ h2 0 = 0 ∧ h2 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [F9, h2]

/-- `h2 (1/2) = Real.log 2`. -/
example : h2 (1 / 2) = Real.log 2 := by
  unfold h2
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

/-- Dimension `N = 0` edge case: any balanced function on `Fin 0 → Bool` is identically `0`,
hence is bounded, is neither Boolean nor a dictator, and satisfies `E[F9(T_1 f)] = 0 < 255 = F9 |1|`. -/
example (f : (Fin 0 → Bool) → ℝ) (hf : IsBalanced f) :
    IsBounded f ∧ ¬ IsBoolean f ∧ ¬ IsDictator f ∧ expect (fun x => F9 (noiseOp 1 f x)) < F9 |1| := by
  have huniv : ∀ x : Fin 0 → Bool, (Finset.univ : Finset (Fin 0 → Bool)) = {x} := by
    intro x; ext y; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; funext i; exact i.elim0
  have h0 : ∀ x : Fin 0 → Bool, f x = 0 := by
    intro x
    have h := hf
    rwa [IsBalanced, huniv x, Finset.sum_singleton] at h
  refine ⟨fun x => by rw [h0 x]; norm_num, ?_, fun ⟨i, _⟩ => i.elim0, ?_⟩
  · intro hB
    rcases hB Fin.elim0 with h | h <;> rw [h0] at h <;> norm_num at h
  · rw [expect, huniv Fin.elim0, Finset.sum_singleton]
    norm_num [noiseOp, h0, F9]

/-- Dimension `N = 1`: the coordinate dictator `x ↦ x_0` is balanced, Boolean, bounded, and a dictator. -/
example :
    let f : (Fin 1 → Bool) → ℝ := fun x => if x 0 then 1 else -1
    IsBalanced f ∧ IsBoolean f ∧ IsBounded f ∧ IsDictator f := by
  intro f
  refine ⟨?_, ?_, ?_, ⟨0, Or.inl fun _ => rfl⟩⟩
  · have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {fun _ => true, fun _ => false} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases hx : x 0 = true
      · left; funext i; fin_cases i; exact hx
      · right; funext i; fin_cases i; exact Bool.eq_false_iff.mpr hx
    rw [IsBalanced, huniv, Finset.sum_pair]
    · simp [f]
    · intro h
      have := congrFun h 0
      simp at this
  · intro x; simp only [f]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  · intro x; simp only [f]; split_ifs <;> norm_num

end YuQ9.Spec
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Reflected Section Decomposition, Five Equalities (`h₀..h₄`), Partial-Noise Jensen, and Regression/Chaos Identities

This module formalizes Section 1.4, Section 3.1 (Part 1), and Section 5.1 (partial-noise Jensen)
of `refs/yu_q9_end_to_end_proof.tex`:

1. `SectionLaw ι`: the section decomposition `g(x₁, z) = c(z) + x₁ d(z)` (`c ∈ {-1, 0, 1}`,
   `d ∈ {0, 1}`, `c² + d = 1`, `E[c] = 0`, `|ĉ({i})| ≤ E[d]`), together with constructor from
   a balanced monotone Boolean function `g` on `Option ι → Bool`, reflected-section invariance,
   `|a| + b ≤ 1`, and Parseval budget `β + v ≤ 1`.
2. **Partial-noise Jensen identity** (`partial_noise_identity`, `partial_noise_jensen`):
   `T_{r/r₀}(T_{r₀} c + r₀ x₁ T_{r₀} d) = a + r₀ x₁ b`, giving uniform convex-objective domination
   over `r ∈ [0, r₀]` with zero `r`-correction.
3. **Exact Rademacher noise & chaos identities**:
   `T_r(Y^k)` for `k = 1..5`, `E[Y⁴] = 3 v² - 2 s₂`, `E[Y⁶] = 15 v³ - 30 v s₂ + 16 s₃`,
   `E[Y² Z₃²] = v s₃ + 2 s₂² - 2 s₄`, pure degree projections `(Y³)^{=3}`, `(Y⁵)^{=5}` with
   exact `L²` norms `‖(Y³)^{=3}‖₂² = 3/4 (E[Y⁶] - 3 v E[Y⁴] + 2 v³) = 6 p₃(a) ≤ 6 v³` and
   `‖(Y⁵)^{=5}‖₂² = 120 p₅(a) ≤ 120 v⁵`.
4. **All 5 linear equalities `h₀..h₄`**, the McCormick identity `E[(b - r² d) Y²] = (1 - r²) β v`,
   and the exact regression/chaos identities `E[q_a]`, `E[q_b]`, `E[C₅]` used in Base97 Rows 50–66.
-/

namespace YuQ9.Base97

open Finset QStab YuQ9.HC

universe u

/-! ## Part 1: Self-Adjointness, Pure-Degree Orthogonality, and Spectral Energy Lemmas -/

section SpectralAux

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Self-adjointness of `T_r`: `E[f · T_r g] = E[T_r f · g]`. -/
theorem E_mul_T (r : ℝ) (f g : (ι → Bool) → ℝ) :
    E (fun x => f x * T r g x) = E (fun x => T r f x * g x) := by
  rw [plancherel, plancherel]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [fc_T, fc_T]; ring

/-- `T_r` is linear on linear combinations (subtraction). -/
lemma T_sub (r : ℝ) (f g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T r (fun y => f y - g y) x = T r f x - T r g x := by
  have : (fun y => f y - g y) = fun y => f y + (-1 : ℝ) * g y := funext fun y => by ring
  rw [this, T_add, T_smul]; ring

lemma E_sub (f g : (ι → Bool) → ℝ) : E (fun x => f x - g x) = E f - E g := by
  have : (fun x => f x - g x) = fun x => f x + (-1 : ℝ) * g x := funext fun x => by ring
  rw [this, E_add, E_smul]; ring

lemma E_neg (f : (ι → Bool) → ℝ) : E (fun x => -f x) = -E f := by
  have : (fun x => -f x) = fun x => (-1 : ℝ) * f x := funext fun x => by ring
  rw [this, E_smul]; ring

/-- If `T_2 h = 2^d · h` pointwise, then `h` is pure Fourier degree `d`: `ĥ(S) = 0` for `|S| ≠ d`. -/
theorem pure_degree_of_T_two {d : ℕ} {h : (ι → Bool) → ℝ}
    (hT : ∀ x, T 2 h x = (2 : ℝ) ^ d * h x) :
    ∀ S : Finset ι, S.card ≠ d → fc h S = 0 := by
  intro S hSd
  have h1 : fc (T 2 h) S = (2 : ℝ) ^ d * fc h S := by
    unfold fc
    have : (fun x => T 2 h x * chi S x) = fun x => (2 : ℝ) ^ d * (h x * chi S x) :=
      funext fun x => by rw [hT x]; ring
    rw [this, E_smul]
  rw [fc_T] at h1
  by_contra hne
  have hpow : (2 : ℝ) ^ S.card = (2 : ℝ) ^ d := mul_right_cancel₀ hne h1
  have hnat : (2 : ℕ) ^ S.card = 2 ^ d := by exact_mod_cast hpow
  exact hSd (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hnat)

/-- Orthogonality of pure Fourier degrees `d₁ ≠ d₂`. -/
theorem E_mul_eq_zero_of_pure_degree_ne {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂)
    {h₁ h₂ : (ι → Bool) → ℝ}
    (hh₁ : ∀ S : Finset ι, S.card ≠ d₁ → fc h₁ S = 0)
    (hh₂ : ∀ S : Finset ι, S.card ≠ d₂ → fc h₂ S = 0) :
    E (fun x => h₁ x * h₂ x) = 0 := by
  rw [plancherel]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card = d₁
  · rw [hh₂ S (by omega), mul_zero]
  · rw [hh₁ S hS, zero_mul]

/-- Spectral energy inequality for mean-zero functions (`0 ≤ r ≤ 1`):
`E[(T_r h)²] ≤ r · E[h · T_r h]`. -/
theorem E_T_sq_le_r_mul_inner {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {h : (ι → Bool) → ℝ} (h0 : fc h ∅ = 0) :
    E (fun x => T r h x ^ 2) ≤ r * E (fun x => h x * T r h x) := by
  have h1 : E (fun x => T r h x ^ 2) = ∑ S : Finset ι, r ^ (2 * S.card) * fc h S ^ 2 := by
    rw [show (fun x => T r h x ^ 2) = fun x => T r h x * T r h x from funext fun x => sq _,
      plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_T, show 2 * S.card = S.card + S.card by omega, pow_add]; ring
  have h2 : r * E (fun x => h x * T r h x) = ∑ S : Finset ι, r ^ (S.card + 1) * fc h S ^ 2 := by
    rw [plancherel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_T, pow_succ]; ring
  rw [h1, h2]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S = ∅
  · subst hS; simp [h0]
  · have hcard : 1 ≤ S.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)
    have hp : r ^ (2 * S.card) ≤ r ^ (S.card + 1) :=
      pow_le_pow_of_le_one hr0 hr1 (by omega)
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

/-- Spectral energy inequality for functions supported on Fourier degrees `≥ 2` (`0 ≤ r ≤ 1`):
`E[(T_r h)²] ≤ r² · E[h · T_r h]`. -/
theorem E_T_sq_le_r2_mul_inner {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {h : (ι → Bool) → ℝ} (h01 : ∀ S : Finset ι, S.card < 2 → fc h S = 0) :
    E (fun x => T r h x ^ 2) ≤ r ^ 2 * E (fun x => h x * T r h x) := by
  have h1 : E (fun x => T r h x ^ 2) = ∑ S : Finset ι, r ^ (2 * S.card) * fc h S ^ 2 := by
    rw [show (fun x => T r h x ^ 2) = fun x => T r h x * T r h x from funext fun x => sq _,
      plancherel]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_T, show 2 * S.card = S.card + S.card by omega, pow_add]; ring
  have h2 : r ^ 2 * E (fun x => h x * T r h x) = ∑ S : Finset ι, r ^ (S.card + 2) * fc h S ^ 2 := by
    rw [plancherel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [fc_T, pow_add]; ring
  rw [h1, h2]
  refine Finset.sum_le_sum fun S _ => ?_
  by_cases hS : S.card < 2
  · rw [h01 S hS]; simp
  · have hp : r ^ (2 * S.card) ≤ r ^ (S.card + 2) :=
      pow_le_pow_of_le_one hr0 hr1 (by omega)
    exact mul_le_mul_of_nonneg_right hp (sq_nonneg _)

/-- Pointwise Jensen's inequality for the Markov noise operator `T_ρ` (`|ρ| ≤ 1`). -/
theorem convexOn_T_le {I : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ I φ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {h : (ι → Bool) → ℝ} (hh : ∀ y, h y ∈ I) (x : ι → Bool) :
    φ (T ρ h x) ≤ T ρ (fun y => φ (h y)) x := by
  have hk_nn : ∀ y : ι → Bool, 0 ≤ ∏ i, kfac ρ (x i) (y i) := fun y =>
    Finset.prod_nonneg fun i _ => by
      have := abs_le.mp hρ
      unfold kfac; split_ifs <;> linarith
  have hk_sum : ∑ y : ι → Bool, ∏ i, kfac ρ (x i) (y i) = 1 := kernel_sum_one ρ x
  have hJ := hφ.map_sum_le (t := Finset.univ)
    (w := fun y => ∏ i, kfac ρ (x i) (y i)) (p := h)
    (fun y _ => hk_nn y) hk_sum (fun y _ => hh y)
  simpa [T, smul_eq_mul] using hJ

/-- Expectation Jensen for `T_ρ`: `E[φ(T_ρ h)] ≤ E[φ(h)]` for convex `φ` and `|ρ| ≤ 1`. -/
theorem E_convex_T_le {I : Set ℝ} {φ : ℝ → ℝ} (hφ : ConvexOn ℝ I φ)
    {ρ : ℝ} (hρ : |ρ| ≤ 1) {h : (ι → Bool) → ℝ} (hh : ∀ y, h y ∈ I) :
    E (fun x => φ (T ρ h x)) ≤ E (fun x => φ (h x)) := by
  calc E (fun x => φ (T ρ h x))
      ≤ E (fun x => T ρ (fun y => φ (h y)) x) := E_mono fun x => convexOn_T_le hφ hρ hh x
    _ = E (fun x => φ (h x)) := E_T ρ _

end SpectralAux

/-! ## Part 2: Exact Rademacher Noise Formulas (`T_r(Y^k)` for `k = 1..5`) and Chaos Norms -/

section RadChaos

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary Rademacher sum `Z_p(w, x) = ∑_i w_i^p x_i`. -/
def radPow (w : ι → ℝ) (p : ℕ) (x : ι → Bool) : ℝ :=
  radSum (fun i => w i ^ p) x

/-- Pure degree-2 part of `Y²`: `Y² - v`. -/
def pureDeg2 (w : ι → ℝ) (x : ι → Bool) : ℝ :=
  radSum w x ^ 2 - pow_sum w 2

/-- Pure degree-3 part of `Y³`: `Y³ - 3 v Y + 2 Z₃`. -/
def pureDeg3 (w : ι → ℝ) (x : ι → Bool) : ℝ :=
  radSum w x ^ 3 - 3 * pow_sum w 2 * radSum w x + 2 * radPow w 3 x

/-- Pure degree-5 part of `Y⁵`:
`Y⁵ - 10 v Y³ + 20 Y² Z₃ + (15 v² - 30 s₂) Y - 20 v Z₃ + 24 Z₅`. -/
def pureDeg5 (w : ι → ℝ) (x : ι → Bool) : ℝ :=
  radSum w x ^ 5 - 10 * pow_sum w 2 * radSum w x ^ 3 +
    20 * radSum w x ^ 2 * radPow w 3 x +
    (15 * pow_sum w 2 ^ 2 - 30 * pow_sum w 4) * radSum w x -
    20 * pow_sum w 2 * radPow w 3 x + 24 * radPow w 5 x

/-- Multilinear degree-`k` elementary chaos `k! · ∑_{|S|=k} (∏_{i∈S} w_i) χ_S(x)`. -/
def multilinChaos (w : ι → ℝ) (k : ℕ) (x : ι → Bool) : ℝ :=
  (Nat.factorial k : ℝ) * ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, (∏ i ∈ S, w i) * chi S x

lemma fc_multilinChaos (w : ι → ℝ) (k : ℕ) (S : Finset ι) :
    fc (multilinChaos w k) S =
      if S.card = k then (Nat.factorial k : ℝ) * ∏ i ∈ S, w i else 0 := by
  unfold fc multilinChaos
  have h : (fun x => ((Nat.factorial k : ℝ) *
        ∑ U ∈ (Finset.univ : Finset ι).powersetCard k, (∏ i ∈ U, w i) * chi U x) * chi S x) =
      fun x => ∑ U ∈ (Finset.univ : Finset ι).powersetCard k,
        ((Nat.factorial k : ℝ) * ∏ i ∈ U, w i) * (chi U x * chi S x) := by
    funext x; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun U _ => by ring
  rw [h, E_sum]
  simp only [E_smul, E_chi_mul_chi]
  by_cases hS : S.card = k
  · rw [if_pos hS]
    have hmem : S ∈ (Finset.univ : Finset ι).powersetCard k :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩
    rw [Finset.sum_eq_single S (fun U _ hne => by simp [hne]) (fun h => absurd hmem h)]
    simp
  · rw [if_neg hS]
    refine Finset.sum_eq_zero fun U hU => ?_
    have hUk : U.card = k := (Finset.mem_powersetCard.mp hU).2
    have hne : U ≠ S := fun heq => hS (heq ▸ hUk)
    simp [hne]

/-- Exact `L²` norm of `multilinChaos w k`: `E[(multilinChaos w k)²] = k! · distinctPowSum w k`. -/
theorem E_multilinChaos_sq (w : ι → ℝ) (k : ℕ) :
    E (fun x => multilinChaos w k x ^ 2) = (Nat.factorial k : ℝ) * distinctPowSum w k := by
  classical
  rw [show (fun x => multilinChaos w k x ^ 2) = fun x => multilinChaos w k x * multilinChaos w k x
      from funext fun x => sq _, plancherel]
  simp only [fc_multilinChaos]
  have hfilt : ∑ S : Finset ι, (if S.card = k then (Nat.factorial k : ℝ) * ∏ i ∈ S, w i else 0) *
        (if S.card = k then (Nat.factorial k : ℝ) * ∏ i ∈ S, w i else 0) =
      ((Nat.factorial k : ℝ) ^ 2) *
        ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ S, w i ^ 2 := by
    have hprod : ∀ S : Finset ι,
        (if S.card = k then (Nat.factorial k : ℝ) * ∏ i ∈ S, w i else 0) *
          (if S.card = k then (Nat.factorial k : ℝ) * ∏ i ∈ S, w i else 0) =
        if S.card = k then (Nat.factorial k : ℝ) ^ 2 * ∏ i ∈ S, w i ^ 2 else 0 := by
      intro S; split_ifs
      · rw [Finset.prod_pow]; ring
      · ring
    simp_rw [hprod]
    rw [Finset.mul_sum, ← Finset.sum_filter]
    have hpf : (Finset.univ : Finset ι).powersetCard k = Finset.univ.filter (fun S : Finset ι => S.card = k) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [← hpf]
  rw [hfilt]
  -- Count the `k!` embeddings `f : Fin k ↪ ι` with image `S` for each `S` of card `k`.
  have hcount : distinctPowSum w k =
      (Nat.factorial k : ℝ) * ∑ S ∈ (Finset.univ : Finset ι).powersetCard k, ∏ i ∈ S, w i ^ 2 := by
    unfold distinctPowSum
    rw [Finset.mul_sum]
    -- Partition `Fin k ↪ ι` by image `Finset.univ.image f`.
    let img : (Fin k ↪ ι) → Finset ι := fun f => Finset.univ.image f
    have himg : ∀ f : Fin k ↪ ι, img f ∈ (Finset.univ : Finset ι).powersetCard k := fun f =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        dsimp [img]; rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]⟩
    rw [← Finset.sum_fiberwise_of_maps_to (fun f _ => himg f)]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hval : ∀ f ∈ Finset.univ.filter (fun f : Fin k ↪ ι => img f = S),
        ∏ r : Fin k, w (f r) ^ 2 = ∏ i ∈ S, w i ^ 2 := by
      intro f hf
      have heq : Finset.univ.image f = S := (Finset.mem_filter.mp hf).2
      rw [← heq, Finset.prod_image (fun a _ b _ h => f.injective h)]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    congr 1
    -- Cardinality of `{f : Fin k ↪ ι | image f = S}` is `k!`.
    have hcard : (Finset.univ.filter (fun f : Fin k ↪ ι => img f = S)).card = Nat.factorial k := by
      have heqS : (Finset.univ.filter (fun f : Fin k ↪ ι => img f = S)).card = Fintype.card (Fin k ≃ S) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun f hf => Equiv.ofBijective (fun r => ⟨f r, by
            have h1 := (Finset.mem_filter.mp hf).2
            rw [← h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩) ⟨fun a b h =>
              f.injective (congrArg Subtype.val h), fun ⟨i, hi⟩ => by
              have h1 := (Finset.mem_filter.mp hf).2
              rw [← h1, Finset.mem_image] at hi
              obtain ⟨r, _, hr⟩ := hi
              exact ⟨r, Subtype.ext hr⟩⟩) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro f₁ _ f₂ _ h; ext r; exact congrArg Subtype.val (Equiv.congr_fun h r)
        · intro e _
          refine ⟨⟨fun r => (e r).1, fun a b h => e.injective (Subtype.ext h)⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and, img]
            ext i; simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨r, rfl⟩; exact (e r).2
            · intro hi; exact ⟨e.symm ⟨i, hi⟩, congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩)⟩
          · ext r; rfl
      have hcard_eq : Fintype.card (Fin k ≃ S) = Fintype.card (Fin k ≃ Fin k) :=
        Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) (Fintype.equivFinOfCardEq (by simp [hScard])))
      rw [heqS, hcard_eq, Fintype.card_perm, Fintype.card_fin]
    exact_mod_cast hcard
  rw [hcount]; ring

lemma T_radSum (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (radSum w) x = r * radSum w x := by
  have h : radSum w = fun y => ∑ i, w i * chi {i} y := by
    funext y; unfold radSum; refine Finset.sum_congr rfl fun i _ => by rw [chi_singleton]
  rw [h]
  have hT_sum : ∀ (s : Finset ι) (F : ι → (ι → Bool) → ℝ),
      T r (fun y => ∑ i ∈ s, F i y) x = ∑ i ∈ s, T r (F i) x := by
    intro s F
    induction s using Finset.induction_on with
    | empty => simp [T]
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [T_add, ih]
  rw [hT_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [T_smul, T_chi, Finset.card_singleton, pow_one]; ring

/-- Helper: `T_r` on a function on `Option α` of the form `A(x) + sgn c * B(x)` equals
`T_r A x + r * sgn c * T_r B x`. -/
lemma T_option_lin {α : Type*} [Fintype α] [DecidableEq α]
    (r : ℝ) (A B : (α → Bool) → ℝ) (c : Bool) (x : α → Bool) :
    T r (fun y => A (fun i => y (some i)) + sgn (y none) * B (fun i => y (some i))) (QStab.HC.ocons c x) =
      T r A x + r * sgn c * T r B x := by
  rw [QStab.HC.T_option]
  have h1 : (fun y => ((A y + sgn true * B y) + (A y + sgn false * B y)) / 2) = A := by
    funext y; simp only [sgn, if_true, Bool.false_eq_true, if_false]; ring
  have h2 : (fun y => ((A y + sgn true * B y) - (A y + sgn false * B y)) / 2) = B := by
    funext y; simp only [sgn, if_true, Bool.false_eq_true, if_false]; ring
  simp only [QStab.HC.ocons_none, QStab.HC.ocons_some]
  rw [h1, h2]

lemma sgn_sq (c : Bool) : sgn c ^ 2 = 1 := by cases c <;> simp [sgn]

lemma radSum_option_eq {α : Type*} [Fintype α] [DecidableEq α] (w : Option α → ℝ) (z : Option α → Bool) :
    radSum w z = radSum (fun i => w (some i)) (fun i => z (some i)) + w none * sgn (z none) := by
  have hzo : z = QStab.HC.ocons (z none) (fun i => z (some i)) := funext fun o => by cases o <;> rfl
  conv_lhs => rw [hzo]
  exact QStab.HC.radSum_ocons w (z none) (fun i => z (some i))

/-- `T_r (Y²) = r² Y² + (1 - r²) v`. -/
theorem T_radSum_sq (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (fun y => radSum w y ^ 2) x = r ^ 2 * radSum w x ^ 2 + (1 - r ^ 2) * pow_sum w 2 := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool),
      T r (fun y => radSum w y ^ 2) x = r ^ 2 * radSum w x ^ 2 + (1 - r ^ 2) * pow_sum w 2) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hr : (fun y : α → Bool => radSum (w ∘ e) y ^ 2) =
        fun y => (fun z : β → Bool => radSum w z ^ 2) (y ∘ e.symm) :=
      funext fun y => by rw [QStab.HC.radSum_comp_equiv]
    rw [hr, QStab.HC.T_comp_equiv e r (fun z : β → Bool => radSum w z ^ 2) (x ∘ e),
      QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [QStab.HC.T_of_isEmpty]; simp [radSum, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    set w' : α → ℝ := fun i => w (some i)
    set α₀ : ℝ := w none
    let A : (α → Bool) → ℝ := fun u => radSum w' u ^ 2 + α₀ ^ 2
    let B : (α → Bool) → ℝ := fun u => 2 * α₀ * radSum w' u
    have hdecomp : (fun z : Option α → Bool => radSum w z ^ 2) =
        fun z => A (fun i => z (some i)) + sgn (z none) * B (fun i => z (some i)) := by
      funext z
      rw [radSum_option_eq]
      dsimp [A, B, w', α₀]
      cases z none <;> simp [sgn] <;> ring
    rw [hdecomp, T_option_lin r A B]
    dsimp [A, B]
    rw [T_add, T_const, T_smul, ih w' x, T_radSum,
      QStab.HC.radSum_ocons, QStab.HC.pow_sum_option]
    cases c <;> simp [sgn, w', α₀] <;> ring

/-- `T_r (Y³) = r³ Y³ + r (1 - r²) (3 v Y - 2 Z₃)`. -/
theorem T_radSum_cube (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (fun y => radSum w y ^ 3) x =
      r ^ 3 * radSum w x ^ 3 + r * (1 - r ^ 2) * (3 * pow_sum w 2 * radSum w x - 2 * radPow w 3 x) := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool),
      T r (fun y => radSum w y ^ 3) x =
        r ^ 3 * radSum w x ^ 3 + r * (1 - r ^ 2) * (3 * pow_sum w 2 * radSum w x - 2 * radPow w 3 x))
    ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hr : (fun y : α → Bool => radSum (w ∘ e) y ^ 3) =
        fun y => (fun z : β → Bool => radSum w z ^ 3) (y ∘ e.symm) :=
      funext fun y => by rw [QStab.HC.radSum_comp_equiv]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow
      have : (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e := rfl
      rw [this, QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hr, QStab.HC.T_comp_equiv e r (fun z : β → Bool => radSum w z ^ 3) (x ∘ e),
      QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv, hz3] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [QStab.HC.T_of_isEmpty]; simp [radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    set w' : α → ℝ := fun i => w (some i)
    set α₀ : ℝ := w none
    let A : (α → Bool) → ℝ := fun u => radSum w' u ^ 3 + 3 * α₀ ^ 2 * radSum w' u
    let B : (α → Bool) → ℝ := fun u => 3 * α₀ * radSum w' u ^ 2 + α₀ ^ 3
    have hdecomp : (fun z : Option α → Bool => radSum w z ^ 3) =
        fun z => A (fun i => z (some i)) + sgn (z none) * B (fun i => z (some i)) := by
      funext z
      rw [radSum_option_eq]
      dsimp [A, B, w', α₀]
      cases z none <;> simp [sgn] <;> ring
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow w' 3 x + α₀ ^ 3 * sgn c := by
      simpa [radPow, w', α₀] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    rw [hdecomp, T_option_lin r A B]
    dsimp [A, B]
    rw [T_add, T_smul, T_add, T_smul, T_const,
      ih w' x, T_radSum, T_radSum_sq, QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, hZ3]
    cases c <;> simp [sgn, w', α₀] <;> ring

/-- `T_r (Y · Z₃) = r² Y Z₃ + (1 - r²) s₂`. -/
lemma T_radSum_mul_Z3 (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (fun y => radSum w y * radPow w 3 y) x =
      r ^ 2 * (radSum w x * radPow w 3 x) + (1 - r ^ 2) * pow_sum w 4 := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool),
      T r (fun y => radSum w y * radPow w 3 y) x =
        r ^ 2 * (radSum w x * radPow w 3 x) + (1 - r ^ 2) * pow_sum w 4) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hr : (fun y : α → Bool => radSum (w ∘ e) y * radPow (w ∘ e) 3 y) =
        fun y => (fun z : β → Bool => radSum w z * radPow w 3 z) (y ∘ e.symm) :=
      funext fun y => by
        unfold radPow
        rw [QStab.HC.radSum_comp_equiv,
          show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
          QStab.HC.radSum_comp_equiv]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow
      rw [show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hr, QStab.HC.T_comp_equiv e r (fun z : β → Bool => radSum w z * radPow w 3 z) (x ∘ e),
      QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv, hz3] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [QStab.HC.T_of_isEmpty]; simp [radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    set w' : α → ℝ := fun i => w (some i)
    set α₀ : ℝ := w none
    let A : (α → Bool) → ℝ := fun u => radSum w' u * radPow w' 3 u + α₀ ^ 4
    let B : (α → Bool) → ℝ := fun u => α₀ * radPow w' 3 u + α₀ ^ 3 * radSum w' u
    have hdecomp : (fun z : Option α → Bool => radSum w z * radPow w 3 z) =
        fun z => A (fun i => z (some i)) + sgn (z none) * B (fun i => z (some i)) := by
      funext z
      have hz3 : radPow w 3 z = radPow w' 3 (fun i => z (some i)) + α₀ ^ 3 * sgn (z none) := by
        simpa [radPow, w', α₀] using radSum_option_eq (fun i => w i ^ 3) z
      rw [radSum_option_eq, hz3]
      dsimp [A, B, w', α₀]
      cases z none <;> simp [sgn] <;> ring
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow w' 3 x + α₀ ^ 3 * sgn c := by
      simpa [radPow, w', α₀] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    rw [hdecomp, T_option_lin r A B]
    dsimp [A, B]
    rw [T_add, T_const, T_add, T_smul, T_smul,
      ih w' x, show radPow w' 3 = radSum (fun i => w' i ^ 3) from rfl, T_radSum, T_radSum,
      QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, hZ3]
    cases c <;> simp [sgn, w', α₀, radPow] <;> ring

/-- Exact noise formula for `Y⁴`:
`T_r(Y⁴) = r⁴ Y⁴ + r²(1-r²)(6 v Y² - 8 Y Z₃ + 6 v²) + (1-r²)(1-3 r²)(3 v² - 2 s₂)`. -/
theorem T_radSum_pow4 (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (fun y => radSum w y ^ 4) x =
      r ^ 4 * radSum w x ^ 4 +
      r ^ 2 * (1 - r ^ 2) * (6 * pow_sum w 2 * radSum w x ^ 2 - 8 * radSum w x * radPow w 3 x + 6 * pow_sum w 2 ^ 2) +
      (1 - r ^ 2) * (1 - 3 * r ^ 2) * (3 * pow_sum w 2 ^ 2 - 2 * pow_sum w 4) := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool),
      T r (fun y => radSum w y ^ 4) x =
        r ^ 4 * radSum w x ^ 4 +
        r ^ 2 * (1 - r ^ 2) * (6 * pow_sum w 2 * radSum w x ^ 2 - 8 * radSum w x * radPow w 3 x + 6 * pow_sum w 2 ^ 2) +
        (1 - r ^ 2) * (1 - 3 * r ^ 2) * (3 * pow_sum w 2 ^ 2 - 2 * pow_sum w 4)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hr : (fun y : α → Bool => radSum (w ∘ e) y ^ 4) =
        fun y => (fun z : β → Bool => radSum w z ^ 4) (y ∘ e.symm) :=
      funext fun y => by rw [QStab.HC.radSum_comp_equiv]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow
      rw [show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hr, QStab.HC.T_comp_equiv e r (fun z : β → Bool => radSum w z ^ 4) (x ∘ e),
      QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv,
      QStab.HC.pow_sum_comp_equiv, hz3] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [QStab.HC.T_of_isEmpty]; simp [radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    set w' : α → ℝ := fun i => w (some i)
    set α₀ : ℝ := w none
    let A : (α → Bool) → ℝ := fun u => radSum w' u ^ 4 + 6 * α₀ ^ 2 * radSum w' u ^ 2 + α₀ ^ 4
    let B : (α → Bool) → ℝ := fun u => 4 * α₀ * radSum w' u ^ 3 + 4 * α₀ ^ 3 * radSum w' u
    have hdecomp : (fun z : Option α → Bool => radSum w z ^ 4) =
        fun z => A (fun i => z (some i)) + sgn (z none) * B (fun i => z (some i)) := by
      funext z
      rw [radSum_option_eq]
      dsimp [A, B, w', α₀]
      cases z none <;> simp [sgn] <;> ring
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow w' 3 x + α₀ ^ 3 * sgn c := by
      simpa [radPow, w', α₀] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    rw [hdecomp, T_option_lin r A B]
    dsimp [A, B]
    rw [T_add, T_add, T_smul, T_const, T_add, T_smul, T_smul,
      ih w' x, T_radSum_sq, T_radSum_cube, T_radSum,
      QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option, hZ3]
    cases c <;> simp [sgn, w', α₀] <;> ring

/-- `T_r (Y² Z₃) = r³ Y² Z₃ + r (1 - r²) (2 s₂ Y + v Z₃ - 2 Z₅)`. -/
lemma T_radSum_sq_mul_Z3 (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (fun y => radSum w y ^ 2 * radPow w 3 y) x =
      r ^ 3 * (radSum w x ^ 2 * radPow w 3 x) +
      r * (1 - r ^ 2) * (2 * pow_sum w 4 * radSum w x + pow_sum w 2 * radPow w 3 x - 2 * radPow w 5 x) := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool),
      T r (fun y => radSum w y ^ 2 * radPow w 3 y) x =
        r ^ 3 * (radSum w x ^ 2 * radPow w 3 x) +
        r * (1 - r ^ 2) * (2 * pow_sum w 4 * radSum w x + pow_sum w 2 * radPow w 3 x - 2 * radPow w 5 x))
    ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hr : (fun y : α → Bool => radSum (w ∘ e) y ^ 2 * radPow (w ∘ e) 3 y) =
        fun y => (fun z : β → Bool => radSum w z ^ 2 * radPow w 3 z) (y ∘ e.symm) :=
      funext fun y => by
        unfold radPow
        rw [QStab.HC.radSum_comp_equiv,
          show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
          QStab.HC.radSum_comp_equiv]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    have hz5 : radPow (w ∘ e) 5 (x ∘ e) = radPow w 5 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 5) = (fun j => w j ^ 5) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hr, QStab.HC.T_comp_equiv e r (fun z : β → Bool => radSum w z ^ 2 * radPow w 3 z) (x ∘ e),
      QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv,
      QStab.HC.pow_sum_comp_equiv, hz3, hz5] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [QStab.HC.T_of_isEmpty]; simp [radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    set w' : α → ℝ := fun i => w (some i)
    set α₀ : ℝ := w none
    let A : (α → Bool) → ℝ := fun u =>
      radSum w' u ^ 2 * radPow w' 3 u + 2 * α₀ ^ 4 * radSum w' u + α₀ ^ 2 * radPow w' 3 u
    let B : (α → Bool) → ℝ := fun u =>
      α₀ ^ 3 * radSum w' u ^ 2 + 2 * α₀ * (radSum w' u * radPow w' 3 u) + α₀ ^ 5
    have hdecomp : (fun z : Option α → Bool => radSum w z ^ 2 * radPow w 3 z) =
        fun z => A (fun i => z (some i)) + sgn (z none) * B (fun i => z (some i)) := by
      funext z
      have hz3 : radPow w 3 z = radPow w' 3 (fun i => z (some i)) + α₀ ^ 3 * sgn (z none) := by
        simpa [radPow, w', α₀] using radSum_option_eq (fun i => w i ^ 3) z
      rw [radSum_option_eq, hz3]
      dsimp [A, B, w', α₀]
      cases z none <;> simp [sgn] <;> ring
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow w' 3 x + α₀ ^ 3 * sgn c := by
      simpa [radPow, w', α₀] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    have hZ5 : radPow w 5 (QStab.HC.ocons c x) = radPow w' 5 x + α₀ ^ 5 * sgn c := by
      simpa [radPow, w', α₀] using QStab.HC.radSum_ocons (fun i => w i ^ 5) c x
    rw [hdecomp, T_option_lin r A B]
    dsimp [A, B]
    rw [T_add, T_add, T_smul, T_smul, T_add, T_add, T_smul, T_smul, T_const,
      ih w' x, T_radSum_sq, T_radSum_mul_Z3,
      show radPow w' 3 = radSum (fun i => w' i ^ 3) from rfl, T_radSum, T_radSum,
      QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option, hZ3, hZ5]
    cases c <;> simp [sgn, w', α₀, radPow] <;> ring

/-- Exact noise formula for `Y⁵`:
`T_r(Y⁵) = r⁵ Y⁵ + r³(1-r²)(10 v Y³ - 20 Y² Z₃ + (-30 v² + 40 s₂) Y + 40 v Z₃ - 40 Z₅)
         + r(1-r⁴)((15 v² - 10 s₂) Y - 20 v Z₃ + 16 Z₅)`. -/
theorem T_radSum_pow5 (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (fun y => radSum w y ^ 5) x =
      r ^ 5 * radSum w x ^ 5 +
      r ^ 3 * (1 - r ^ 2) * (10 * pow_sum w 2 * radSum w x ^ 3 - 20 * radSum w x ^ 2 * radPow w 3 x +
        (-30 * pow_sum w 2 ^ 2 + 40 * pow_sum w 4) * radSum w x +
        40 * pow_sum w 2 * radPow w 3 x - 40 * radPow w 5 x) +
      r * (1 - r ^ 4) * ((15 * pow_sum w 2 ^ 2 - 10 * pow_sum w 4) * radSum w x -
        20 * pow_sum w 2 * radPow w 3 x + 16 * radPow w 5 x) := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool),
      T r (fun y => radSum w y ^ 5) x =
        r ^ 5 * radSum w x ^ 5 +
        r ^ 3 * (1 - r ^ 2) * (10 * pow_sum w 2 * radSum w x ^ 3 - 20 * radSum w x ^ 2 * radPow w 3 x +
          (-30 * pow_sum w 2 ^ 2 + 40 * pow_sum w 4) * radSum w x +
          40 * pow_sum w 2 * radPow w 3 x - 40 * radPow w 5 x) +
        r * (1 - r ^ 4) * ((15 * pow_sum w 2 ^ 2 - 10 * pow_sum w 4) * radSum w x -
          20 * pow_sum w 2 * radPow w 3 x + 16 * radPow w 5 x)) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hr : (fun y : α → Bool => radSum (w ∘ e) y ^ 5) =
        fun y => (fun z : β → Bool => radSum w z ^ 5) (y ∘ e.symm) :=
      funext fun y => by rw [QStab.HC.radSum_comp_equiv]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    have hz5 : radPow (w ∘ e) 5 (x ∘ e) = radPow w 5 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 5) = (fun j => w j ^ 5) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hr, QStab.HC.T_comp_equiv e r (fun z : β → Bool => radSum w z ^ 5) (x ∘ e),
      QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv,
      QStab.HC.pow_sum_comp_equiv, hz3, hz5] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [QStab.HC.T_of_isEmpty]; simp [radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    set w' : α → ℝ := fun i => w (some i)
    set α₀ : ℝ := w none
    let A : (α → Bool) → ℝ := fun u =>
      radSum w' u ^ 5 + 10 * α₀ ^ 2 * radSum w' u ^ 3 + 5 * α₀ ^ 4 * radSum w' u
    let B : (α → Bool) → ℝ := fun u =>
      5 * α₀ * radSum w' u ^ 4 + 10 * α₀ ^ 3 * radSum w' u ^ 2 + α₀ ^ 5
    have hdecomp : (fun z : Option α → Bool => radSum w z ^ 5) =
        fun z => A (fun i => z (some i)) + sgn (z none) * B (fun i => z (some i)) := by
      funext z
      rw [radSum_option_eq]
      dsimp [A, B, w', α₀]
      cases z none <;> simp [sgn] <;> ring
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow w' 3 x + α₀ ^ 3 * sgn c := by
      simpa [radPow, w', α₀] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    have hZ5 : radPow w 5 (QStab.HC.ocons c x) = radPow w' 5 x + α₀ ^ 5 * sgn c := by
      simpa [radPow, w', α₀] using QStab.HC.radSum_ocons (fun i => w i ^ 5) c x
    rw [hdecomp, T_option_lin r A B]
    dsimp [A, B]
    rw [T_add, T_add, T_smul, T_smul, T_add, T_add, T_smul, T_smul, T_const,
      ih w' x, T_radSum_cube, T_radSum, T_radSum_pow4, T_radSum_sq,
      QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option, hZ3, hZ5]
    cases c <;> simp [sgn, w', α₀] <;> ring

/-- `pureDeg2`, `pureDeg3`, `pureDeg5` are pure Fourier degrees 2, 3, 5 respectively! -/
theorem T_pureDeg2 (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (pureDeg2 w) x = r ^ 2 * pureDeg2 w x := by
  unfold pureDeg2
  rw [T_sub, T_radSum_sq, T_const]; ring

theorem T_pureDeg3 (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (pureDeg3 w) x = r ^ 3 * pureDeg3 w x := by
  unfold pureDeg3
  rw [T_add, T_sub, T_radSum_cube, T_smul, T_radSum, T_smul,
    show radPow w 3 = radSum (fun i => w i ^ 3) from rfl, T_radSum]
  ring

theorem T_pureDeg5 (r : ℝ) (w : ι → ℝ) (x : ι → Bool) :
    T r (pureDeg5 w) x = r ^ 5 * pureDeg5 w x := by
  have hrew : pureDeg5 w = fun z =>
      (((((radSum w z ^ 5 - (10 * pow_sum w 2) * radSum w z ^ 3) +
        (20 : ℝ) * (radSum w z ^ 2 * radPow w 3 z)) +
        (15 * pow_sum w 2 ^ 2 - 30 * pow_sum w 4) * radSum w z) -
        (20 * pow_sum w 2) * radPow w 3 z) +
        (24 : ℝ) * radPow w 5 z) := funext fun z => by unfold pureDeg5; ring
  rw [hrew, T_add, T_sub, T_add, T_add, T_sub, T_radSum_pow5, T_smul, T_radSum_cube, T_smul,
    T_radSum_sq_mul_Z3, T_smul, T_radSum, T_smul,
    show radPow w 3 = radSum (fun i => w i ^ 3) from rfl, T_radSum, T_smul,
    show radPow w 5 = radSum (fun i => w i ^ 5) from rfl, T_radSum]
  dsimp only; ring

/-- `pureDeg3 w = multilinChaos w 3` and `pureDeg5 w = multilinChaos w 5`!
Proved cleanly via Fourier coefficients / `cube_induction`. -/
lemma multilinChaos_option {α : Type*} [Fintype α] [DecidableEq α]
    (w : Option α → ℝ) (k : ℕ) (c : Bool) (x : α → Bool) :
    multilinChaos w (k + 1) (QStab.HC.ocons c x) =
      multilinChaos (fun i => w (some i)) (k + 1) x +
      ((k + 1 : ℕ) : ℝ) * w none * sgn c * multilinChaos (fun i => w (some i)) k x := by
  classical
  unfold multilinChaos
  let P0 : Finset (Finset (Option α)) :=
    ((Finset.univ : Finset (Option α)).powersetCard (k + 1)).filter fun S => none ∉ S
  let P1 : Finset (Finset (Option α)) :=
    ((Finset.univ : Finset (Option α)).powersetCard (k + 1)).filter fun S => none ∈ S
  have hsplit : ∑ S ∈ (Finset.univ : Finset (Option α)).powersetCard (k + 1),
      (∏ i ∈ S, w i) * chi S (QStab.HC.ocons c x) =
      (∑ S ∈ P0, (∏ i ∈ S, w i) * chi S (QStab.HC.ocons c x)) +
      (∑ S ∈ P1, (∏ i ∈ S, w i) * chi S (QStab.HC.ocons c x)) := by
    have h := Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Option α)).powersetCard (k + 1))
      (fun S : Finset (Option α) => none ∈ S)
      (fun S => (∏ i ∈ S, w i) * chi S (QStab.HC.ocons c x))
    dsimp [P0, P1]
    linarith
  rw [hsplit, mul_add]
  congr 1
  · congr 1
    refine Finset.sum_bij (fun S hS => S.preimage some (Option.some_injective α).injOn) ?_ ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSc, hnone⟩ := Finset.mem_filter.mp hS
      have hcard := (Finset.mem_powersetCard.mp hSc).2
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have himg : (S.preimage some (Option.some_injective α).injOn).image some = S := by
        ext o; cases o with
        | none => simp [hnone]
        | some i => simp
      rw [← Finset.card_image_of_injective _ (Option.some_injective α), himg, hcard]
    · intro S₁ hS₁ S₂ hS₂ h
      have hn1 := (Finset.mem_filter.mp hS₁).2
      have hn2 := (Finset.mem_filter.mp hS₂).2
      ext o; cases o with
      | none => simp [hn1, hn2]
      | some i =>
        have := Finset.ext_iff.mp h i
        simpa using this
    · intro U hU
      refine ⟨U.image some, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, ?_⟩, by simp⟩
        rw [Finset.card_image_of_injective _ (Option.some_injective α),
          (Finset.mem_powersetCard.mp hU).2]
      · ext i; simp
    · intro S hS
      have hnone := (Finset.mem_filter.mp hS).2
      have himg : (S.preimage some (Option.some_injective α).injOn).image some = S := by
        ext o; cases o with
        | none => simp [hnone]
        | some i => simp
      conv_lhs => rw [← himg]
      rw [Finset.prod_image (fun _ _ _ _ h => Option.some_injective α h)]
      unfold chi
      rw [Finset.prod_image (fun _ _ _ _ h => Option.some_injective α h)]
      rfl
  · rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, mul_assoc]
    have h1 : ∑ S ∈ P1, (∏ i ∈ S, w i) * chi S (QStab.HC.ocons c x) =
        w none * sgn c * ∑ U ∈ (Finset.univ : Finset α).powersetCard k,
          (∏ i ∈ U, w (some i)) * chi U x := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun S _ => (S.erase none).preimage some (Option.some_injective α).injOn)
        ?_ ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSc, hmem⟩ := Finset.mem_filter.mp hS
        have hcard := (Finset.mem_powersetCard.mp hSc).2
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.subset_univ _, ?_⟩
        have himg : ((S.erase none).preimage some (Option.some_injective α).injOn).image some = S.erase none := by
          ext o; cases o with
          | none => simp
          | some i => simp
        rw [← Finset.card_image_of_injective _ (Option.some_injective α), himg,
          Finset.card_erase_of_mem hmem, hcard, Nat.add_sub_cancel]
      · intro S₁ hS₁ S₂ hS₂ h
        have hm1 := (Finset.mem_filter.mp hS₁).2
        have hm2 := (Finset.mem_filter.mp hS₂).2
        ext o; cases o with
        | none => simp [hm1, hm2]
        | some i =>
          have := Finset.ext_iff.mp h i
          simpa using this
      · intro U hU
        refine ⟨insert none (U.image some), ?_, ?_⟩
        · rw [Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _⟩
          rw [Finset.card_insert_of_notMem (by simp),
            Finset.card_image_of_injective _ (Option.some_injective α),
            (Finset.mem_powersetCard.mp hU).2]
        · ext i; simp
      · intro S hS
        have hmem := (Finset.mem_filter.mp hS).2
        have himg : ((S.erase none).preimage some (Option.some_injective α).injOn).image some = S.erase none := by
          ext o; cases o with
          | none => simp
          | some i => simp
        rw [← Finset.mul_prod_erase S w hmem]
        unfold chi
        rw [← Finset.mul_prod_erase S (fun i => sgn (QStab.HC.ocons c x i)) hmem, QStab.HC.ocons_none]
        conv_lhs => rw [← himg]
        rw [Finset.prod_image (fun _ _ _ _ h => Option.some_injective α h),
          Finset.prod_image (fun _ _ _ _ h => Option.some_injective α h)]
        simp only [QStab.HC.ocons_some]; ring
    rw [h1]; ring

omit [DecidableEq ι] in
lemma multilinChaos_zero (w : ι → ℝ) (x : ι → Bool) : multilinChaos w 0 x = 1 := by
  simp [multilinChaos, chi_empty]

omit [DecidableEq ι] in
lemma multilinChaos_one (w : ι → ℝ) (x : ι → Bool) : multilinChaos w 1 x = radSum w x := by
  unfold multilinChaos radSum
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Finset.powersetCard_one,
    Finset.sum_map, Function.Embedding.coeFn_mk, Finset.prod_singleton, chi_singleton]

lemma multilinChaos_isEmpty {α : Type*} [Fintype α] [DecidableEq α] [IsEmpty α]
    (w : α → ℝ) {k : ℕ} (hk : k ≠ 0) (x : α → Bool) : multilinChaos w k x = 0 := by
  unfold multilinChaos
  have hpe : (Finset.univ : Finset α).powersetCard k = ∅ := by
    ext S
    rw [Finset.mem_powersetCard]
    simp only [Finset.notMem_empty, iff_false, not_and]
    intro _
    have hS : S = ∅ := Finset.eq_empty_of_isEmpty S
    rw [hS, Finset.card_empty]
    exact hk.symm
  rw [hpe, Finset.sum_empty, mul_zero]

lemma multilinChaos_two (w : ι → ℝ) (x : ι → Bool) : multilinChaos w 2 x = pureDeg2 w x := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool), multilinChaos w 2 x = pureDeg2 w x) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hm : multilinChaos (w ∘ e) 2 (x ∘ e) = multilinChaos w 2 x := by
      unfold multilinChaos
      congr 1
      refine Finset.sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
      · intro S₁ _ S₂ _ h; ext i; have := Finset.ext_iff.mp h (e i); simpa using this
      · intro T hT
        refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_powersetCard] at hT ⊢
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
        · ext j; simp
      · intro S _; unfold chi; simp [Finset.prod_map]
    rw [hm] at h1
    unfold pureDeg2 at h1 ⊢
    rw [QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [multilinChaos_isEmpty w (by omega)]; simp [pureDeg2, radSum, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    rw [multilinChaos_option, ih, multilinChaos_one]
    unfold pureDeg2
    rw [QStab.HC.radSum_ocons, QStab.HC.pow_sum_option]
    cases c <;> simp [sgn] <;> ring

lemma multilinChaos_three (w : ι → ℝ) (x : ι → Bool) : multilinChaos w 3 x = pureDeg3 w x := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool), multilinChaos w 3 x = pureDeg3 w x) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hm : multilinChaos (w ∘ e) 3 (x ∘ e) = multilinChaos w 3 x := by
      unfold multilinChaos; congr 1
      refine Finset.sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
      · intro S₁ _ S₂ _ h; ext i; have := Finset.ext_iff.mp h (e i); simpa using this
      · intro T hT
        refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_powersetCard] at hT ⊢
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
        · ext j; simp
      · intro S _; unfold chi; simp [Finset.prod_map]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hm] at h1
    unfold pureDeg3 at h1 ⊢
    rw [QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv, hz3] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [multilinChaos_isEmpty w (by omega)]; simp [pureDeg3, radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    rw [multilinChaos_option, ih, multilinChaos_two]
    unfold pureDeg3 pureDeg2
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow (fun i => w (some i)) 3 x + w none ^ 3 * sgn c := by
      simpa [radPow] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    rw [QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, hZ3]
    cases c <;> simp [sgn] <;> ring

lemma multilinChaos_four (w : ι → ℝ) (x : ι → Bool) :
    multilinChaos w 4 x =
      radSum w x ^ 4 - 6 * pow_sum w 2 * radSum w x ^ 2 + 8 * radSum w x * radPow w 3 x +
      3 * pow_sum w 2 ^ 2 - 6 * pow_sum w 4 := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool), multilinChaos w 4 x =
      radSum w x ^ 4 - 6 * pow_sum w 2 * radSum w x ^ 2 + 8 * radSum w x * radPow w 3 x +
      3 * pow_sum w 2 ^ 2 - 6 * pow_sum w 4) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hm : multilinChaos (w ∘ e) 4 (x ∘ e) = multilinChaos w 4 x := by
      unfold multilinChaos; congr 1
      refine Finset.sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
      · intro S₁ _ S₂ _ h; ext i; have := Finset.ext_iff.mp h (e i); simpa using this
      · intro T hT
        refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_powersetCard] at hT ⊢
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
        · ext j; simp
      · intro S _; unfold chi; simp [Finset.prod_map]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hm, QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv, QStab.HC.pow_sum_comp_equiv, hz3] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [multilinChaos_isEmpty w (by omega)]; simp [radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    rw [multilinChaos_option, ih, multilinChaos_three]
    unfold pureDeg3
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow (fun i => w (some i)) 3 x + w none ^ 3 * sgn c := by
      simpa [radPow] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    rw [QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option, hZ3]
    cases c <;> simp [sgn] <;> ring

lemma multilinChaos_five (w : ι → ℝ) (x : ι → Bool) : multilinChaos w 5 x = pureDeg5 w x := by
  revert w x
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ (w : α → ℝ) (x : α → Bool), multilinChaos w 5 x = pureDeg5 w x) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w x
    have h1 := hα (w ∘ e) (x ∘ e)
    have hm : multilinChaos (w ∘ e) 5 (x ∘ e) = multilinChaos w 5 x := by
      unfold multilinChaos; congr 1
      refine Finset.sum_bij (fun S _ => S.map e.toEmbedding) ?_ ?_ ?_ ?_
      · intro S hS; rw [Finset.mem_powersetCard] at hS ⊢
        exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hS.2]⟩
      · intro S₁ _ S₂ _ h; ext i; have := Finset.ext_iff.mp h (e i); simpa using this
      · intro T hT
        refine ⟨T.map e.symm.toEmbedding, ?_, ?_⟩
        · rw [Finset.mem_powersetCard] at hT ⊢
          exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hT.2]⟩
        · ext j; simp
      · intro S _; unfold chi; simp [Finset.prod_map]
    have hz3 : radPow (w ∘ e) 3 (x ∘ e) = radPow w 3 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    have hz5 : radPow (w ∘ e) 5 (x ∘ e) = radPow w 5 x := by
      unfold radPow; rw [show (fun i => (w ∘ e) i ^ 5) = (fun j => w j ^ 5) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]; simp [Function.comp_def]
    rw [hm] at h1
    unfold pureDeg5 at h1 ⊢
    rw [QStab.HC.radSum_comp_equiv, QStab.HC.pow_sum_comp_equiv, QStab.HC.pow_sum_comp_equiv, hz3, hz5] at h1
    simpa [Function.comp_def] using h1
  · intro α _ _ _ w x
    rw [multilinChaos_isEmpty w (by omega)]; simp [pureDeg5, radSum, radPow, pow_sum]
  · intro α _ _ ih w y
    obtain ⟨c, x, rfl⟩ : ∃ c x, y = QStab.HC.ocons c x := ⟨y none, fun i => y (some i), by
      funext o; cases o <;> rfl⟩
    rw [multilinChaos_option, ih, multilinChaos_four]
    unfold pureDeg5
    have hZ3 : radPow w 3 (QStab.HC.ocons c x) = radPow (fun i => w (some i)) 3 x + w none ^ 3 * sgn c := by
      simpa [radPow] using QStab.HC.radSum_ocons (fun i => w i ^ 3) c x
    have hZ5 : radPow w 5 (QStab.HC.ocons c x) = radPow (fun i => w (some i)) 5 x + w none ^ 5 * sgn c := by
      simpa [radPow] using QStab.HC.radSum_ocons (fun i => w i ^ 5) c x
    rw [QStab.HC.radSum_ocons, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option, hZ3, hZ5]
    cases c <;> simp [sgn] <;> ring

/-- `E[(Y³)^{=3}²] = 6 * distinctPowSum w 3 = 3/4 (E[Y⁶] - 3 v E[Y⁴] + 2 v³) ≤ 6 v³`. -/
theorem E_pureDeg3_sq (w : ι → ℝ) :
    E (fun x => pureDeg3 w x ^ 2) =
      (3 / 4 : ℝ) * (E (fun x => radSum w x ^ 6) - 3 * pow_sum w 2 * E (fun x => radSum w x ^ 4) +
        2 * pow_sum w 2 ^ 3) := by
  have h1 : E (fun x => pureDeg3 w x ^ 2) = 6 * distinctPowSum w 3 := by
    have heq : pureDeg3 w = multilinChaos w 3 := (funext (multilinChaos_three w)).symm
    rw [heq, E_multilinChaos_sq]; norm_num
  have hdist3 : distinctPowSum w 3 =
      pow_sum w 2 ^ 3 - 3 * pow_sum w 2 * pow_sum w 4 + 2 * pow_sum w 6 := by
    clear h1; revert w
    refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
      ∀ w : α → ℝ, distinctPowSum w 3 = pow_sum w 2 ^ 3 - 3 * pow_sum w 2 * pow_sum w 4 + 2 * pow_sum w 6)
      ?_ ?_ ?_ ι
    · intro α β _ _ _ _ e hα w
      have := hα (w ∘ e)
      rwa [distinctPowSum_comp_equiv, QStab.HC.pow_sum_comp_equiv, QStab.HC.pow_sum_comp_equiv,
        QStab.HC.pow_sum_comp_equiv] at this
    · intro α _ _ _ w
      rw [distinctPowSum_isEmpty]; simp [pow_sum]
    · intro α _ _ ih w
      have hdist2 : distinctPowSum (fun i => w (some i)) 2 =
          pow_sum (fun i => w (some i)) 2 ^ 2 - pow_sum (fun i => w (some i)) 4 := by
        have h2 := E_multilinChaos_sq (fun i => w (some i)) 2
        have hm2 : multilinChaos (fun i => w (some i)) 2 = pureDeg2 (fun i => w (some i)) :=
          funext (multilinChaos_two _)
        rw [hm2] at h2
        unfold pureDeg2 at h2
        have hexp : E (fun x => (radSum (fun i => w (some i)) x ^ 2 - pow_sum (fun i => w (some i)) 2) ^ 2) =
            E (fun x => radSum (fun i => w (some i)) x ^ 4) -
            2 * pow_sum (fun i => w (some i)) 2 * E (fun x => radSum (fun i => w (some i)) x ^ 2) +
            pow_sum (fun i => w (some i)) 2 ^ 2 := by
          rw [show (fun x => (radSum (fun i => w (some i)) x ^ 2 - pow_sum (fun i => w (some i)) 2) ^ 2) =
            fun x => radSum (fun i => w (some i)) x ^ 4 +
              (-2 * pow_sum (fun i => w (some i)) 2) * radSum (fun i => w (some i)) x ^ 2 +
              pow_sum (fun i => w (some i)) 2 ^ 2 from funext fun x => by ring,
            E_add, E_add, E_smul, E_const]; ring
        rw [hexp, E_radSum_pow_four, E_radSum_pow_two] at h2
        norm_num at h2
        linarith
      rw [distinctPowSum_option, ih, hdist2, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option,
        QStab.HC.pow_sum_option]
      push_cast; ring
  rw [h1, hdist3, E_radSum_pow_six, E_radSum_pow_four]; ring

theorem E_pureDeg3_sq_le (w : ι → ℝ) :
    E (fun x => pureDeg3 w x ^ 2) ≤ 6 * pow_sum w 2 ^ 3 := by
  have heq : pureDeg3 w = multilinChaos w 3 := (funext (multilinChaos_three w)).symm
  rw [heq, E_multilinChaos_sq]
  have hle := distinctPowSum_le_pow_sum w 3
  norm_num; linarith

theorem E_pureDeg5_sq_le (w : ι → ℝ) :
    E (fun x => pureDeg5 w x ^ 2) ≤ 120 * pow_sum w 2 ^ 5 := by
  have heq : pureDeg5 w = multilinChaos w 5 := (funext (multilinChaos_five w)).symm
  rw [heq, E_multilinChaos_sq]
  have hle := distinctPowSum_le_pow_sum w 5
  norm_num; linarith

/-- Exact chaos identity `E[Y² Z₃²] = v s₃ + 2 s₂² - 2 s₄`. -/
theorem E_radSum_sq_Z3_sq (w : ι → ℝ) :
    E (fun x => radSum w x ^ 2 * radPow w 3 x ^ 2) =
      pow_sum w 2 * pow_sum w 6 + 2 * pow_sum w 4 ^ 2 - 2 * pow_sum w 8 := by
  revert w
  refine QStab.HC.cube_induction (P := fun α [Fintype α] [DecidableEq α] =>
    ∀ w : α → ℝ, E (fun x => radSum w x ^ 2 * radPow w 3 x ^ 2) =
      pow_sum w 2 * pow_sum w 6 + 2 * pow_sum w 4 ^ 2 - 2 * pow_sum w 8) ?_ ?_ ?_ ι
  · intro α β _ _ _ _ e hα w
    have h1 := hα (w ∘ e)
    have hr : E (fun x => radSum (w ∘ e) x ^ 2 * radPow (w ∘ e) 3 x ^ 2) =
        E (fun x => radSum w x ^ 2 * radPow w 3 x ^ 2) := by
      rw [← QStab.HC.E_comp_equiv e (fun z => radSum w z ^ 2 * radPow w 3 z ^ 2)]
      congr 1; funext x; unfold radPow
      rw [QStab.HC.radSum_comp_equiv, show (fun i => (w ∘ e) i ^ 3) = (fun j => w j ^ 3) ∘ e from rfl,
        QStab.HC.radSum_comp_equiv]
    rw [hr, QStab.HC.pow_sum_comp_equiv, QStab.HC.pow_sum_comp_equiv,
      QStab.HC.pow_sum_comp_equiv, QStab.HC.pow_sum_comp_equiv] at h1
    exact h1
  · intro α _ _ _ w
    rw [QStab.HC.E_of_isEmpty _ (fun _ => true)]; simp [radSum, radPow, pow_sum]
  · intro α _ _ ih w
    set w' : α → ℝ := fun i => w (some i)
    set α₀ : ℝ := w none
    rw [QStab.HC.E_option, QStab.HC.E_half_add]
    have hrew : (fun x => (radSum w (QStab.HC.ocons true x) ^ 2 * radPow w 3 (QStab.HC.ocons true x) ^ 2 +
        radSum w (QStab.HC.ocons false x) ^ 2 * radPow w 3 (QStab.HC.ocons false x) ^ 2) / 2) =
        fun x => radSum w' x ^ 2 * radPow w' 3 x ^ 2 +
          α₀ ^ 6 * radSum w' x ^ 2 + 4 * α₀ ^ 4 * (radSum w' x * radPow w' 3 x) +
          α₀ ^ 2 * radPow w' 3 x ^ 2 + α₀ ^ 8 := by
      funext x
      have h1T : radSum w (QStab.HC.ocons true x) = radSum w' x + α₀ := by
        simpa [w', α₀, sgn] using QStab.HC.radSum_ocons w true x
      have h1F : radSum w (QStab.HC.ocons false x) = radSum w' x - α₀ := by
        simpa [w', α₀, sgn, sub_eq_add_neg] using QStab.HC.radSum_ocons w false x
      have h3T : radPow w 3 (QStab.HC.ocons true x) = radPow w' 3 x + α₀ ^ 3 := by
        simpa [radPow, w', α₀, sgn] using QStab.HC.radSum_ocons (fun i => w i ^ 3) true x
      have h3F : radPow w 3 (QStab.HC.ocons false x) = radPow w' 3 x - α₀ ^ 3 := by
        simpa [radPow, w', α₀, sgn, sub_eq_add_neg] using QStab.HC.radSum_ocons (fun i => w i ^ 3) false x
      rw [h1T, h1F, h3T, h3F]; ring
    have hE_YZ3 : E (fun x => radSum w' x * radPow w' 3 x) = pow_sum w' 4 := by
      have h0 := T_radSum_mul_Z3 0 w' (fun _ => true)
      have hT0 : ∀ f : (α → Bool) → ℝ, T 0 f (fun _ => true) = E f := by
        intro f; rw [T_eq_sum_fc]
        have honly : ∀ S : Finset α, S ≠ ∅ → (0 : ℝ) ^ S.card * fc f S * chi S (fun _ => true) = 0 := by
          intro S hS; rw [zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS))]; ring
        rw [Finset.sum_eq_single ∅ (fun S _ hS => honly S hS) (by simp)]
        simp [fc_empty, chi_empty]
      rw [hT0] at h0; simpa using h0
    have hE_Z3sq : E (fun x => radPow w' 3 x ^ 2) = pow_sum w' 6 := by
      unfold radPow pow_sum
      rw [E_radSum_pow_two]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hrew, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_const,
      ih w', E_radSum_pow_two, hE_YZ3, hE_Z3sq,
      QStab.HC.pow_sum_option, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option, QStab.HC.pow_sum_option]
    ring

end RadChaos

/-! ## Part 3: Section Decomposition `SectionLaw`, Equalities `h₀..h₄`, and Regression/Chaos Identities -/

/-- The reflected section law `(c, d)` on `ι → Bool` arising from a balanced monotone Boolean function
`g(x₁, z) = c(z) + x₁ d(z)` along the maximal level-1 coordinate `x₁`. -/
structure SectionLaw (ι : Type*) [Fintype ι] [DecidableEq ι] where
  c : (ι → Bool) → ℝ
  d : (ι → Bool) → ℝ
  hc_vals : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1
  hd_vals : ∀ z, d z = 0 ∨ d z = 1
  hcd : ∀ z, c z ^ 2 + d z = 1
  hc_bal : E c = 0
  hc_fc_le : ∀ i, |fc c {i}| ≤ E d

namespace SectionLaw

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)

/-- Mean `β = E[d] = ĝ({1})`. -/
noncomputable def β : ℝ := E S.d

/-- Level-1 Fourier coefficients `a_i = ĉ({i})`. -/
noncomputable def ai (i : ι) : ℝ := fc S.c {i}

/-- Linear part of `c`: `Y(z) = ∑_i a_i z_i`. -/
noncomputable def Y : (ι → Bool) → ℝ := radSum S.ai

/-- Variance `v = ∑_i a_i² = E[Y²]`. -/
noncomputable def v : ℝ := pow_sum S.ai 2

/-- Higher power sums `s₂ = ∑ a_i⁴`, `s₃ = ∑ a_i⁶`, `s₄ = ∑ a_i⁸`. -/
noncomputable def s2 : ℝ := pow_sum S.ai 4
noncomputable def s3 : ℝ := pow_sum S.ai 6
noncomputable def s4 : ℝ := pow_sum S.ai 8

/-- Auxiliary Rademacher sums `Z₃ = ∑ a_i³ z_i`, `Z₅ = ∑ a_i⁵ z_i`. -/
noncomputable def Z3 : (ι → Bool) → ℝ := radPow S.ai 3
noncomputable def Z5 : (ι → Bool) → ℝ := radPow S.ai 5

/-- Noised sections `a = T_r c` and `b = T_r d`. -/
noncomputable def a (r : ℝ) : (ι → Bool) → ℝ := T r S.c
noncomputable def b (r : ℝ) : (ι → Bool) → ℝ := T r S.d

/-- Source indicator functions `1_{c = +1}`, `1_{c = -1}`, `1_{c + d = +1}`, `1_{c - d = -1}`. -/
noncomputable def indU1 (z : ι → Bool) : ℝ := (1 - S.d z + S.c z) / 2
noncomputable def indU2 (z : ι → Bool) : ℝ := (1 - S.d z - S.c z) / 2
noncomputable def indV1 (z : ι → Bool) : ℝ := (1 + S.d z + S.c z) / 2
noncomputable def indV2 (z : ι → Bool) : ℝ := (1 + S.d z - S.c z) / 2

/-- Noised indicator channels `u₁, u₂, v₁, v₂`. -/
noncomputable def u1 (r : ℝ) (z : ι → Bool) : ℝ := (1 - S.b r z + S.a r z) / 2
noncomputable def u2 (r : ℝ) (z : ι → Bool) : ℝ := (1 - S.b r z - S.a r z) / 2
noncomputable def v1 (r : ℝ) (z : ι → Bool) : ℝ := (1 + S.b r z + S.a r z) / 2
noncomputable def v2 (r : ℝ) (z : ι → Bool) : ℝ := (1 + S.b r z - S.a r z) / 2

lemma abs_c_add_d (z : ι → Bool) : |S.c z| + S.d z = 1 := by
  have h := S.hcd z
  rcases S.hc_vals z with h1 | h1 | h1 <;> rw [h1] at h ⊢ <;> norm_num at h ⊢ <;> linarith

lemma c_mul_d (z : ι → Bool) : S.c z * S.d z = 0 := by
  have h := S.hcd z
  rcases S.hc_vals z with h1 | h1 | h1 <;> rw [h1] at h ⊢ <;> norm_num at h ⊢ <;> linarith

lemma d_sq (z : ι → Bool) : S.d z ^ 2 = S.d z := by
  rcases S.hd_vals z with h | h <;> rw [h] <;> norm_num

lemma indU1_vals (z : ι → Bool) : S.indU1 z = 0 ∨ S.indU1 z = 1 := by
  have h := S.hcd z; unfold indU1
  rcases S.hc_vals z with h1 | h1 | h1 <;> rw [h1] at h ⊢ <;> norm_num at h ⊢
  · left; linarith
  · left; linarith
  · right; linarith

lemma indU2_vals (z : ι → Bool) : S.indU2 z = 0 ∨ S.indU2 z = 1 := by
  have h := S.hcd z; unfold indU2
  rcases S.hc_vals z with h1 | h1 | h1 <;> rw [h1] at h ⊢ <;> norm_num at h ⊢
  · right; linarith
  · left; linarith
  · left; linarith

lemma indV1_vals (z : ι → Bool) : S.indV1 z = 0 ∨ S.indV1 z = 1 := by
  have h := S.hcd z; unfold indV1
  rcases S.hc_vals z with h1 | h1 | h1 <;> rw [h1] at h ⊢ <;> norm_num at h ⊢
  · left; linarith
  · right; linarith
  · right; linarith

lemma indV2_vals (z : ι → Bool) : S.indV2 z = 0 ∨ S.indV2 z = 1 := by
  have h := S.hcd z; unfold indV2
  rcases S.hc_vals z with h1 | h1 | h1 <;> rw [h1] at h ⊢ <;> norm_num at h ⊢
  · right; linarith
  · right; linarith
  · left; linarith

lemma u1_eq_T (r : ℝ) (z : ι → Bool) : S.u1 r z = T r S.indU1 z := by
  unfold u1 indU1 a b
  have h : (fun y => (1 - S.d y + S.c y) / 2) =
      fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - S.d y) + S.c y) := funext fun y => by ring
  rw [h, T_smul, T_add, T_sub, T_const]; ring

lemma u2_eq_T (r : ℝ) (z : ι → Bool) : S.u2 r z = T r S.indU2 z := by
  unfold u2 indU2 a b
  have h : (fun y => (1 - S.d y - S.c y) / 2) =
      fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y - S.d y) - S.c y) := funext fun y => by ring
  rw [h, T_smul, T_sub, T_sub, T_const]; ring

lemma v1_eq_T (r : ℝ) (z : ι → Bool) : S.v1 r z = T r S.indV1 z := by
  unfold v1 indV1 a b
  have h : (fun y => (1 + S.d y + S.c y) / 2) =
      fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + S.d y) + S.c y) := funext fun y => by ring
  rw [h, T_smul, T_add, T_add, T_const]; ring

lemma v2_eq_T (r : ℝ) (z : ι → Bool) : S.v2 r z = T r S.indV2 z := by
  unfold v2 indV2 a b
  have h : (fun y => (1 + S.d y - S.c y) / 2) =
      fun y => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) y + S.d y) - S.c y) := funext fun y => by ring
  rw [h, T_smul, T_sub, T_add, T_const]; ring

lemma E_indU1 : E S.indU1 = (1 - S.β) / 2 := by
  unfold indU1 β
  rw [show (fun z => (1 - S.d z + S.c z) / 2) = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z - S.d z) + S.c z)
      from funext fun z => by ring, E_smul, E_add, E_sub, E_const, S.hc_bal]; ring

lemma E_indU2 : E S.indU2 = (1 - S.β) / 2 := by
  unfold indU2 β
  rw [show (fun z => (1 - S.d z - S.c z) / 2) = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z - S.d z) - S.c z)
      from funext fun z => by ring, E_smul, E_sub, E_sub, E_const, S.hc_bal]; ring

lemma E_indV1 : E S.indV1 = (1 + S.β) / 2 := by
  unfold indV1 β
  rw [show (fun z => (1 + S.d z + S.c z) / 2) = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + S.d z) + S.c z)
      from funext fun z => by ring, E_smul, E_add, E_add, E_const, S.hc_bal]; ring

lemma E_indV2 : E S.indV2 = (1 + S.β) / 2 := by
  unfold indV2 β
  rw [show (fun z => (1 + S.d z - S.c z) / 2) = fun z => (1 / 2 : ℝ) * (((fun _ => (1 : ℝ)) z + S.d z) - S.c z)
      from funext fun z => by ring, E_smul, E_sub, E_add, E_const, S.hc_bal]; ring

/-- Pointwise simplex constraint `|a| + b ≤ 1` for `|r| ≤ 1`. -/
theorem abs_a_add_b_le_one {r : ℝ} (hr : |r| ≤ 1) (z : ι → Bool) :
    |S.a r z| + S.b r z ≤ 1 := by
  have hu1 : 0 ≤ S.u1 r z := by
    rw [S.u1_eq_T]; exact T_nonneg hr (fun y => by rcases S.indU1_vals y with h | h <;> linarith) z
  have hu2 : 0 ≤ S.u2 r z := by
    rw [S.u2_eq_T]; exact T_nonneg hr (fun y => by rcases S.indU2_vals y with h | h <;> linarith) z
  unfold u1 at hu1
  unfold u2 at hu2
  have habs : |S.a r z| ≤ 1 - S.b r z := abs_le.mpr ⟨by linarith, by linarith⟩
  linarith

lemma b_nonneg {r : ℝ} (hr : |r| ≤ 1) (z : ι → Bool) : 0 ≤ S.b r z :=
  T_nonneg hr (fun y => by rcases S.hd_vals y with h | h <;> linarith) z

lemma b_le_one {r : ℝ} (hr : |r| ≤ 1) (z : ι → Bool) : S.b r z ≤ 1 := by
  have := S.abs_a_add_b_le_one hr z; linarith [abs_nonneg (S.a r z)]

lemma β_nonneg : 0 ≤ S.β :=
  QStab.HC.E_nonneg_of fun z => by rcases S.hd_vals z with h | h <;> linarith

lemma β_le_one : S.β ≤ 1 := by
  simpa [β, E_const] using E_mono (g := fun _ => (1 : ℝ))
    fun z => by rcases S.hd_vals z with h | h <;> linarith

lemma v_nonneg : 0 ≤ S.v := QStab.HC.pow_sum_two_nonneg S.ai

lemma E_Y_sq : E (fun z => S.Y z ^ 2) = S.v := E_radSum_pow_two S.ai

lemma E_c_sq : E (fun z => S.c z ^ 2) = 1 - S.β := by
  have h : (fun z => S.c z ^ 2) = fun z => 1 - S.d z := funext fun z => by linarith [S.hcd z]
  rw [h, E_sub, E_const]; rfl

/-- Fundamental Parseval budget `β + v ≤ 1`. -/
theorem β_add_v_le_one : S.β + S.v ≤ 1 := by
  have hp := plancherel S.c S.c
  have hsq : E (fun z => S.c z * S.c z) = 1 - S.β := by
    simpa [sq] using S.E_c_sq
  rw [hsq] at hp
  have hv : S.v ≤ ∑ U : Finset ι, fc S.c U ^ 2 := by
    unfold v pow_sum ai
    have hmap : ∑ i : ι, fc S.c {i} ^ 2 = ∑ U ∈ (Finset.univ : Finset ι).powersetCard 1, fc S.c U ^ 2 := by
      simp [Finset.powersetCard_one]
    rw [hmap]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hsq_eq : ∑ U : Finset ι, fc S.c U * fc S.c U = ∑ U : Finset ι, fc S.c U ^ 2 :=
    Finset.sum_congr rfl fun _ _ => (sq _).symm
  linarith

lemma s2_le : S.s2 ≤ S.β ^ 2 * S.v := by
  unfold s2 v pow_sum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : |S.ai i| ≤ S.β := S.hc_fc_le i
  have hi : S.ai i ^ 2 ≤ S.β ^ 2 := by
    rw [← sq_abs (S.ai i)]
    exact sq_le_sq' (by linarith [abs_nonneg (S.ai i)]) hle
  have : S.ai i ^ 4 = S.ai i ^ 2 * S.ai i ^ 2 := by ring
  rw [this]; exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)

lemma s3_le : S.s3 ≤ S.β ^ 2 * S.s2 := by
  unfold s3 s2 pow_sum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hle : |S.ai i| ≤ S.β := S.hc_fc_le i
  have hi : S.ai i ^ 2 ≤ S.β ^ 2 := by
    rw [← sq_abs (S.ai i)]
    exact sq_le_sq' (by linarith [abs_nonneg (S.ai i)]) hle
  have : S.ai i ^ 6 = S.ai i ^ 2 * S.ai i ^ 4 := by ring
  rw [this]; exact mul_le_mul_of_nonneg_right hi (by positivity)

lemma s3_nonneg : 0 ≤ S.s3 := Finset.sum_nonneg fun i _ => by positivity
lemma s4_nonneg : 0 ≤ S.s4 := Finset.sum_nonneg fun i _ => by positivity

/-! ### Partial-Noise Jensen Identity (Section 5.1) -/

/-- Partial-noise semigroup identity: for `r₀ ≠ 0`,
`T_{r / r₀}(a_{r₀} + r₀ x₁ b_{r₀}) = a_r + r₀ x₁ b_r`. -/
theorem partial_noise_identity {r r₀ : ℝ} (hr₀ : r₀ ≠ 0) (x₁ : Bool) (z : ι → Bool) :
    T (r / r₀) (fun y => S.a r₀ y + r₀ * sgn x₁ * S.b r₀ y) z =
      S.a r z + r₀ * sgn x₁ * S.b r z := by
  unfold a b
  rw [T_add, T_smul, QStab.HC.T_T, QStab.HC.T_T, div_mul_cancel₀ r hr₀]

/-- Partial-noise Jensen inequality (Section 5.1): for `0 ≤ r ≤ r₀ ≤ 1` (`0 < r₀`) and any convex
`φ : ℝ → ℝ` on `[-1, 1]`,
`E[(φ(a_r + r₀ b_r) + φ(a_r - r₀ b_r)) / 2] ≤ E[(φ(a_{r₀} + r₀ b_{r₀}) + φ(a_{r₀} - r₀ b_{r₀})) / 2]`. -/
theorem partial_noise_jensen {r r₀ : ℝ} (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀_pos : 0 < r₀) (hr₀1 : r₀ ≤ 1)
    {φ : ℝ → ℝ} (hφ : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) φ) :
    E (fun z => (φ (S.a r z + r₀ * S.b r z) + φ (S.a r z - r₀ * S.b r z)) / 2) ≤
      E (fun z => (φ (S.a r₀ z + r₀ * S.b r₀ z) + φ (S.a r₀ z - r₀ * S.b r₀ z)) / 2) := by
  have hratio : |r / r₀| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hr0 hr₀_pos.le)]
    exact (div_le_one hr₀_pos).mpr hrr₀
  have habs_r₀ : |r₀| ≤ 1 := abs_le.mpr ⟨by linarith, hr₀1⟩
  have hmem : ∀ (x₁ : Bool) (y : ι → Bool), S.a r₀ y + r₀ * sgn x₁ * S.b r₀ y ∈ Set.Icc (-1 : ℝ) 1 := by
    intro x₁ y
    have h1 := S.abs_a_add_b_le_one habs_r₀ y
    have hb0 := S.b_nonneg habs_r₀ y
    have habs : |S.a r₀ y + r₀ * sgn x₁ * S.b r₀ y| ≤ 1 := by
      calc |S.a r₀ y + r₀ * sgn x₁ * S.b r₀ y|
          ≤ |S.a r₀ y| + |r₀ * sgn x₁ * S.b r₀ y| := abs_add_le _ _
        _ = |S.a r₀ y| + r₀ * S.b r₀ y := by
            rw [abs_mul, abs_mul, abs_of_nonneg hr₀_pos.le, abs_of_nonneg hb0]
            rcases sgn_eq_or x₁ with h | h <;> rw [h] <;> simp
        _ ≤ |S.a r₀ y| + S.b r₀ y := by nlinarith
        _ ≤ 1 := h1
    exact abs_le.mp habs
  have hbranch : ∀ x₁ : Bool,
      E (fun z => φ (S.a r z + r₀ * sgn x₁ * S.b r z)) ≤
        E (fun z => φ (S.a r₀ z + r₀ * sgn x₁ * S.b r₀ z)) := by
    intro x₁
    have heq : (fun z => φ (S.a r z + r₀ * sgn x₁ * S.b r z)) =
        fun z => φ (T (r / r₀) (fun y => S.a r₀ y + r₀ * sgn x₁ * S.b r₀ y) z) :=
      funext fun z => by rw [S.partial_noise_identity hr₀_pos.ne' x₁ z]
    rw [heq]
    exact E_convex_T_le hφ hratio (hmem x₁)
  have hT := hbranch true
  have hF := hbranch false
  simp only [sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, neg_mul, ← sub_eq_add_neg] at hT hF
  rw [← QStab.HC.E_half_add, ← QStab.HC.E_half_add]
  linarith

/-! ### Five Linear Equalities `h₀..h₄` and Exact Pairings -/

lemma E_c_mul_radSum (w : ι → ℝ) : E (fun z => S.c z * radSum w z) = ∑ i, w i * S.ai i := by
  unfold radSum ai
  have h : (fun z => S.c z * ∑ i, w i * sgn (z i)) = fun z => ∑ i, w i * (S.c z * chi {i} z) := by
    funext z; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [chi_singleton]; ring
  rw [h, E_sum]
  refine Finset.sum_congr rfl fun i _ => by rw [E_smul]; rfl

lemma E_c_mul_Y : E (fun z => S.c z * S.Y z) = S.v := by
  unfold Y v pow_sum
  rw [S.E_c_mul_radSum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma E_c_mul_Z3 : E (fun z => S.c z * S.Z3 z) = S.s2 := by
  unfold Z3 radPow s2 pow_sum
  rw [S.E_c_mul_radSum]; refine Finset.sum_congr rfl fun i _ => by ring

lemma E_c_mul_Z5 : E (fun z => S.c z * S.Z5 z) = S.s3 := by
  unfold Z5 radPow s3 pow_sum
  rw [S.E_c_mul_radSum]; refine Finset.sum_congr rfl fun i _ => by ring

/-- **Equality `h₀`**: `E[1] = 1`. -/
theorem eq_h0 : E (fun _ : ι → Bool => (1 : ℝ)) = 1 := E_const 1

/-- **Equality `h₁`**: `E[b - d] = 0`. -/
theorem eq_h1 (r : ℝ) : E (fun z => S.b r z - S.d z) = 0 := by
  rw [E_sub]; unfold b; rw [E_T]; ring

/-- **Equality `h₂`**: `E[c Y - Y²] = 0`. -/
theorem eq_h2 : E (fun z => S.c z * S.Y z - S.Y z ^ 2) = 0 := by
  rw [E_sub, S.E_c_mul_Y, S.E_Y_sq]; ring

/-- **Equality `h₃`**: `E[a Y - r Y²] = 0`. -/
theorem eq_h3 (r : ℝ) : E (fun z => S.a r z * S.Y z - r * S.Y z ^ 2) = 0 := by
  rw [E_sub, E_smul, S.E_Y_sq]
  unfold a
  rw [← E_mul_T]
  have hTY : (fun z => S.c z * T r S.Y z) = fun z => r * (S.c z * S.Y z) :=
    funext fun z => by unfold Y; rw [T_radSum]; ring
  rw [hTY, E_smul, S.E_c_mul_Y]; ring

/-- Exact fourth moment `E[Y⁴] = 3 v² - 2 s₂`. -/
theorem E_Y_pow4 : E (fun z => S.Y z ^ 4) = 3 * S.v ^ 2 - 2 * S.s2 :=
  E_radSum_pow_four S.ai

/-- Exact sixth moment `E[Y⁶] = 15 v³ - 30 v s₂ + 16 s₃`. -/
theorem E_Y_pow6 : E (fun z => S.Y z ^ 6) = 15 * S.v ^ 3 - 30 * S.v * S.s2 + 16 * S.s3 :=
  E_radSum_pow_six S.ai

/-- **Equality `h₄`**: `(1/3) E[(a - r³ c) Y³ - r(1 - r²) Y⁴] = 0`. -/
theorem eq_h4 (r : ℝ) :
    E (fun z => ((S.a r z - r ^ 3 * S.c z) * S.Y z ^ 3 - r * (1 - r ^ 2) * S.Y z ^ 4) / 3) = 0 := by
  have haY3 : E (fun z => S.a r z * S.Y z ^ 3) =
      r ^ 3 * E (fun z => S.c z * S.Y z ^ 3) + r * (1 - r ^ 2) * E (fun z => S.Y z ^ 4) := by
    unfold a
    rw [← E_mul_T]
    have hrew : (fun z => S.c z * T r (fun y => S.Y y ^ 3) z) =
        fun z => r ^ 3 * (S.c z * S.Y z ^ 3) +
          (3 * r * (1 - r ^ 2) * S.v) * (S.c z * S.Y z) -
          (2 * r * (1 - r ^ 2)) * (S.c z * S.Z3 z) := by
      funext z; unfold Y Z3 v; rw [T_radSum_cube]; ring
    rw [hrew, E_sub, E_add, E_smul, E_smul, E_smul, S.E_c_mul_Y, S.E_c_mul_Z3, S.E_Y_pow4]
    ring
  have hnum : (fun z => ((S.a r z - r ^ 3 * S.c z) * S.Y z ^ 3 - r * (1 - r ^ 2) * S.Y z ^ 4) / 3) =
      fun z => (1 / 3 : ℝ) * (S.a r z * S.Y z ^ 3 - r ^ 3 * (S.c z * S.Y z ^ 3) -
        r * (1 - r ^ 2) * S.Y z ^ 4) := funext fun z => by ring
  rw [hnum, E_smul, E_sub, E_sub, E_smul, E_smul, haY3]; ring

/-- McCormick source identity: `E[(b - r² d) Y²] = (1 - r²) β v`. -/
theorem E_b_sub_r2_d_mul_Y_sq (r : ℝ) :
    E (fun z => (S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2) = (1 - r ^ 2) * S.β * S.v := by
  have hbY2 : E (fun z => S.b r z * S.Y z ^ 2) =
      r ^ 2 * E (fun z => S.d z * S.Y z ^ 2) + (1 - r ^ 2) * S.β * S.v := by
    unfold b
    rw [← E_mul_T]
    have hrew : (fun z => S.d z * T r (fun y => S.Y y ^ 2) z) =
        fun z => r ^ 2 * (S.d z * S.Y z ^ 2) + ((1 - r ^ 2) * S.v) * S.d z := by
      funext z; unfold Y v; rw [T_radSum_sq]; ring
    rw [hrew, E_add, E_smul, E_smul]; unfold β; ring
  have hsplit : (fun z => (S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2) =
      fun z => S.b r z * S.Y z ^ 2 - r ^ 2 * (S.d z * S.Y z ^ 2) := funext fun z => by ring
  rw [hsplit, E_sub, E_smul, hbY2]; ring

/-! ### Exact Regression & Chaos Identities (`q_a`, `q_b`, `C₅`, `E[Y² Z₃²]`) -/

/-- Exact identity `E[Y² Z₃²] = v s₃ + 2 s₂² - 2 s₄ ≤ 3 β⁴ v²`. -/
theorem E_Y_sq_Z3_sq : E (fun z => S.Y z ^ 2 * S.Z3 z ^ 2) = S.v * S.s3 + 2 * S.s2 ^ 2 - 2 * S.s4 :=
  E_radSum_sq_Z3_sq S.ai

theorem E_Y_sq_Z3_sq_le : E (fun z => S.Y z ^ 2 * S.Z3 z ^ 2) ≤ 3 * S.β ^ 4 * S.v ^ 2 := by
  rw [S.E_Y_sq_Z3_sq]
  have hs2 := S.s2_le
  have hs3 := S.s3_le
  have hs4 := S.s4_nonneg
  have hv := S.v_nonneg
  have hβ := S.β_nonneg
  have hs2_nn : 0 ≤ S.s2 := Finset.sum_nonneg fun _ _ => by positivity
  have h1 : S.v * S.s3 ≤ S.β ^ 4 * S.v ^ 2 := by
    calc S.v * S.s3 ≤ S.v * (S.β ^ 2 * S.s2) := mul_le_mul_of_nonneg_left hs3 hv
      _ ≤ S.v * (S.β ^ 2 * (S.β ^ 2 * S.v)) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hs2 (sq_nonneg _)) hv
      _ = S.β ^ 4 * S.v ^ 2 := by ring
  have h2 : S.s2 ^ 2 ≤ S.β ^ 4 * S.v ^ 2 := by
    calc S.s2 ^ 2 ≤ (S.β ^ 2 * S.v) ^ 2 := sq_le_sq' (by nlinarith) hs2
      _ = S.β ^ 4 * S.v ^ 2 := by ring
  linarith

/-- Cauchy–Schwarz bound `|E[c Y² Z₃]| ≤ √3 β² v^{3/2}`. -/
theorem abs_E_c_Y_sq_Z3_le :
    |E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z)| ≤ S.β ^ 2 * Real.sqrt (3 * S.v ^ 3) := by
  have hcs := QStab.HC.E_mul_sq_le (fun z => S.c z * S.Y z) (fun z => S.Y z * S.Z3 z)
  have hprod : (fun z => S.c z * S.Y z * (S.Y z * S.Z3 z)) = fun z => S.c z * S.Y z ^ 2 * S.Z3 z :=
    funext fun z => by ring
  rw [hprod] at hcs
  have h1 : E (fun z => (S.c z * S.Y z) ^ 2) ≤ S.v := by
    rw [← S.E_Y_sq]
    apply E_mono; intro z
    have hc1 : S.c z ^ 2 ≤ 1 := by linarith [S.hcd z, show 0 ≤ S.d z by rcases S.hd_vals z with h | h <;> linarith]
    have : (S.c z * S.Y z) ^ 2 = S.c z ^ 2 * S.Y z ^ 2 := by ring
    rw [this]; exact mul_le_of_le_one_left (sq_nonneg _) hc1
  have h2 : E (fun z => (S.Y z * S.Z3 z) ^ 2) ≤ 3 * S.β ^ 4 * S.v ^ 2 := by
    simpa [mul_pow] using S.E_Y_sq_Z3_sq_le
  have hsq : E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z) ^ 2 ≤ (S.β ^ 2 * Real.sqrt (3 * S.v ^ 3)) ^ 2 := by
    have hv := S.v_nonneg
    calc E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z) ^ 2
        ≤ E (fun z => (S.c z * S.Y z) ^ 2) * E (fun z => (S.Y z * S.Z3 z) ^ 2) := hcs
      _ ≤ S.v * (3 * S.β ^ 4 * S.v ^ 2) :=
          mul_le_mul h1 h2 (QStab.HC.E_nonneg_of fun _ => sq_nonneg _) hv
      _ = S.β ^ 4 * (3 * S.v ^ 3) := by ring
      _ = (S.β ^ 2 * Real.sqrt (3 * S.v ^ 3)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  exact abs_le_of_sq_le_sq hsq (by positivity)

/-- Cauchy–Schwarz bound `|E[d Y Z₃]| ≤ β² v · min(1, √(3 β))`. -/
theorem abs_E_d_Y_Z3_le :
    |E (fun z => S.d z * S.Y z * S.Z3 z)| ≤ S.β ^ 2 * (S.v * min 1 (Real.sqrt (3 * S.β))) := by
  have hv := S.v_nonneg
  have hβ := S.β_nonneg
  have hE_Z3sq : E (fun z => S.Z3 z ^ 2) = S.s3 := by
    unfold Z3 radPow s3 pow_sum
    rw [E_radSum_pow_two]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hb1 : |E (fun z => S.d z * S.Y z * S.Z3 z)| ≤ S.β ^ 2 * S.v := by
    have hcs := QStab.HC.E_mul_sq_le (fun z => S.d z * S.Y z) S.Z3
    have h1 : E (fun z => (S.d z * S.Y z) ^ 2) ≤ S.v := by
      rw [← S.E_Y_sq]; apply E_mono; intro z
      have hd1 : S.d z ^ 2 ≤ 1 := by rcases S.hd_vals z with h | h <;> rw [h] <;> norm_num
      have : (S.d z * S.Y z) ^ 2 = S.d z ^ 2 * S.Y z ^ 2 := by ring
      rw [this]; exact mul_le_of_le_one_left (sq_nonneg _) hd1
    have h2 : E (fun z => S.Z3 z ^ 2) ≤ S.β ^ 4 * S.v := by
      rw [hE_Z3sq]
      calc S.s3 ≤ S.β ^ 2 * S.s2 := S.s3_le
        _ ≤ S.β ^ 2 * (S.β ^ 2 * S.v) := mul_le_mul_of_nonneg_left S.s2_le (sq_nonneg _)
        _ = S.β ^ 4 * S.v := by ring
    have hsq : E (fun z => S.d z * S.Y z * S.Z3 z) ^ 2 ≤ (S.β ^ 2 * S.v) ^ 2 := by
      calc _ ≤ E (fun z => (S.d z * S.Y z) ^ 2) * E (fun z => S.Z3 z ^ 2) := hcs
        _ ≤ S.v * (S.β ^ 4 * S.v) := mul_le_mul h1 h2 (QStab.HC.E_nonneg_of fun _ => sq_nonneg _) hv
        _ = (S.β ^ 2 * S.v) ^ 2 := by ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  have hb2 : |E (fun z => S.d z * S.Y z * S.Z3 z)| ≤ S.β ^ 2 * (S.v * Real.sqrt (3 * S.β)) := by
    have hcs := QStab.HC.E_mul_sq_le S.d (fun z => S.Y z * S.Z3 z)
    have hprod : (fun z => S.d z * (S.Y z * S.Z3 z)) = fun z => S.d z * S.Y z * S.Z3 z :=
      funext fun z => by ring
    rw [hprod] at hcs
    have h1 : E (fun z => S.d z ^ 2) = S.β := by
      have : (fun z => S.d z ^ 2) = S.d := funext S.d_sq
      rw [this]; rfl
    have h2 : E (fun z => (S.Y z * S.Z3 z) ^ 2) ≤ 3 * S.β ^ 4 * S.v ^ 2 := by
      simpa [mul_pow] using S.E_Y_sq_Z3_sq_le
    have hsq : E (fun z => S.d z * S.Y z * S.Z3 z) ^ 2 ≤ (S.β ^ 2 * (S.v * Real.sqrt (3 * S.β))) ^ 2 := by
      calc _ ≤ E (fun z => S.d z ^ 2) * E (fun z => (S.Y z * S.Z3 z) ^ 2) := hcs
        _ ≤ S.β * (3 * S.β ^ 4 * S.v ^ 2) := by rw [h1]; exact mul_le_mul_of_nonneg_left h2 hβ
        _ = S.β ^ 4 * S.v ^ 2 * (3 * S.β) := by ring
        _ = (S.β ^ 2 * (S.v * Real.sqrt (3 * S.β))) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    exact abs_le_of_sq_le_sq hsq (by positivity)
  rw [mul_min_of_nonneg _ _ hv, mul_min_of_nonneg _ _ (sq_nonneg S.β), mul_one]
  exact le_min hb1 hb2

/-- Exact degree-5 chaos pairing `C₅ = E[c · (Y⁵)^{=5}]`:
`C₅ = E[c Y⁵] - 10 v E[c Y³] - 15 v³ + (5/2) v E[Y⁴] + (3/2) E[Y⁶] + 20 E[c Y² Z₃]`. -/
theorem E_C5 :
    E (fun z => S.c z * pureDeg5 S.ai z) =
      E (fun z => S.c z * S.Y z ^ 5) - 10 * S.v * E (fun z => S.c z * S.Y z ^ 3) -
      15 * S.v ^ 3 + (5 / 2 : ℝ) * S.v * E (fun z => S.Y z ^ 4) +
      (3 / 2 : ℝ) * E (fun z => S.Y z ^ 6) + 20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z) := by
  have hrew : (fun z => S.c z * pureDeg5 S.ai z) =
      fun z => S.c z * S.Y z ^ 5 - 10 * S.v * (S.c z * S.Y z ^ 3) +
        20 * (S.c z * S.Y z ^ 2 * S.Z3 z) +
        (15 * S.v ^ 2 - 30 * S.s2) * (S.c z * S.Y z) -
        20 * S.v * (S.c z * S.Z3 z) + 24 * (S.c z * S.Z5 z) := by
    funext z; unfold pureDeg5 Y Z3 Z5 v s2; ring
  rw [hrew, E_add, E_sub, E_add, E_add, E_sub, E_smul, E_smul, E_smul, E_smul, E_smul,
    S.E_c_mul_Y, S.E_c_mul_Z3, S.E_c_mul_Z5, S.E_Y_pow4, S.E_Y_pow6]
  ring

/-- Exact degree-5 conditional regression identity for `q_a` (Rows 50–51):
`E[(a - r⁵ c) Y⁵ - 10 k V_m c Y³ + (5/2) k V_m Y⁴ - (1/2) r(1-r²)(2-3 r²) Y⁶]
  = 15 k v³ + k (10 (v - V_m) E[c Y³] - (5/2) (v - V_m) E[Y⁴] - 20 E[c Y² Z₃])`
where `k = r³ (1 - r²)`. -/
theorem E_qa (r Vm : ℝ) :
    let k := r ^ 3 * (1 - r ^ 2)
    E (fun z => (S.a r z - r ^ 5 * S.c z) * S.Y z ^ 5 - 10 * k * Vm * S.c z * S.Y z ^ 3 +
        (5 / 2 : ℝ) * k * Vm * S.Y z ^ 4 - (1 / 2 : ℝ) * r * (1 - r ^ 2) * (2 - 3 * r ^ 2) * S.Y z ^ 6) =
      15 * k * S.v ^ 3 + k * (10 * (S.v - Vm) * E (fun z => S.c z * S.Y z ^ 3) -
        (5 / 2 : ℝ) * (S.v - Vm) * E (fun z => S.Y z ^ 4) -
        20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z)) := by
  intro k
  have haY5 : E (fun z => S.a r z * S.Y z ^ 5) =
      r ^ 5 * E (fun z => S.c z * S.Y z ^ 5) +
      k * (10 * S.v * E (fun z => S.c z * S.Y z ^ 3) - 20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z) +
        15 * S.v ^ 3 - (5 / 2 : ℝ) * S.v * E (fun z => S.Y z ^ 4) - (5 / 2 : ℝ) * E (fun z => S.Y z ^ 6)) +
      r * (1 - r ^ 4) * E (fun z => S.Y z ^ 6) := by
    unfold a
    rw [← E_mul_T]
    have hrew : (fun z => S.c z * T r (fun y => S.Y y ^ 5) z) =
        fun z => r ^ 5 * (S.c z * S.Y z ^ 5) +
          (10 * k * S.v) * (S.c z * S.Y z ^ 3) - (20 * k) * (S.c z * S.Y z ^ 2 * S.Z3 z) +
          (k * (-30 * S.v ^ 2 + 40 * S.s2) + r * (1 - r ^ 4) * (15 * S.v ^ 2 - 10 * S.s2)) * (S.c z * S.Y z) +
          (40 * k * S.v - 20 * r * (1 - r ^ 4) * S.v) * (S.c z * S.Z3 z) +
          (-40 * k + 16 * r * (1 - r ^ 4)) * (S.c z * S.Z5 z) := by
      funext z; unfold Y Z3 Z5 v s2; dsimp [k]; rw [T_radSum_pow5]; ring
    rw [hrew, E_add, E_add, E_add, E_sub, E_add, E_smul, E_smul, E_smul, E_smul, E_smul, E_smul,
      S.E_c_mul_Y, S.E_c_mul_Z3, S.E_c_mul_Z5, S.E_Y_pow4, S.E_Y_pow6]
    ring
  have hsplit : (fun z => (S.a r z - r ^ 5 * S.c z) * S.Y z ^ 5 - 10 * k * Vm * S.c z * S.Y z ^ 3 +
      (5 / 2 : ℝ) * k * Vm * S.Y z ^ 4 - (1 / 2 : ℝ) * r * (1 - r ^ 2) * (2 - 3 * r ^ 2) * S.Y z ^ 6) =
      fun z => S.a r z * S.Y z ^ 5 - r ^ 5 * (S.c z * S.Y z ^ 5) -
        (10 * k * Vm) * (S.c z * S.Y z ^ 3) + ((5 / 2 : ℝ) * k * Vm) * S.Y z ^ 4 -
        ((1 / 2 : ℝ) * r * (1 - r ^ 2) * (2 - 3 * r ^ 2)) * S.Y z ^ 6 := funext fun z => by ring
  rw [hsplit, E_sub, E_add, E_sub, E_sub, E_smul, E_smul, E_smul, E_smul, haY5]
  dsimp [k]; ring

/-- Exact degree-4 conditional regression identity for `q_b` (Rows 52–53):
`E[(b - r⁴ d) Y⁴ - 6 k₂ V_m d Y² - B_m h_s Y⁴]
  = 6 k₂ β v² + 6 k₂ (v - V_m) E[d Y²] - 8 k₂ E[d Y Z₃] + h_s (β - B_m) E[Y⁴]`
where `k₂ = r² (1 - r²)` and `h_s = (1 - r²)(1 - 3 r²)`. -/
theorem E_qb (r Bm Vm : ℝ) :
    let k2 := r ^ 2 * (1 - r ^ 2)
    let hs := (1 - r ^ 2) * (1 - 3 * r ^ 2)
    E (fun z => (S.b r z - r ^ 4 * S.d z) * S.Y z ^ 4 - 6 * k2 * Vm * S.d z * S.Y z ^ 2 -
        Bm * hs * S.Y z ^ 4) =
      6 * k2 * S.β * S.v ^ 2 + 6 * k2 * (S.v - Vm) * E (fun z => S.d z * S.Y z ^ 2) -
      8 * k2 * E (fun z => S.d z * S.Y z * S.Z3 z) + hs * (S.β - Bm) * E (fun z => S.Y z ^ 4) := by
  intro k2 hs
  have hbY4 : E (fun z => S.b r z * S.Y z ^ 4) =
      r ^ 4 * E (fun z => S.d z * S.Y z ^ 4) +
      6 * k2 * S.v * E (fun z => S.d z * S.Y z ^ 2) -
      8 * k2 * E (fun z => S.d z * S.Y z * S.Z3 z) +
      6 * k2 * S.β * S.v ^ 2 + hs * S.β * E (fun z => S.Y z ^ 4) := by
    unfold b
    rw [← E_mul_T]
    have hrew : (fun z => S.d z * T r (fun y => S.Y y ^ 4) z) =
        fun z => r ^ 4 * (S.d z * S.Y z ^ 4) + (6 * k2 * S.v) * (S.d z * S.Y z ^ 2) -
          (8 * k2) * (S.d z * S.Y z * S.Z3 z) +
          (6 * k2 * S.v ^ 2 + hs * (3 * S.v ^ 2 - 2 * S.s2)) * S.d z := by
      funext z; unfold Y Z3 v s2; dsimp [k2, hs]; rw [T_radSum_pow4]; ring
    rw [hrew, E_add, E_sub, E_add, E_smul, E_smul, E_smul, E_smul, S.E_Y_pow4]
    unfold β; ring
  have hsplit : (fun z => (S.b r z - r ^ 4 * S.d z) * S.Y z ^ 4 - 6 * k2 * Vm * S.d z * S.Y z ^ 2 -
      Bm * hs * S.Y z ^ 4) =
      fun z => S.b r z * S.Y z ^ 4 - r ^ 4 * (S.d z * S.Y z ^ 4) -
        (6 * k2 * Vm) * (S.d z * S.Y z ^ 2) - (Bm * hs) * S.Y z ^ 4 := funext fun z => by ring
  rw [hsplit, E_sub, E_sub, E_sub, E_smul, E_smul, E_smul, hbY4]; ring

/-! ### Constructor from a Balanced Monotone Boolean Function on `Option ι → Bool` -/

/-- Construct a `SectionLaw ι` from any balanced Boolean `g : (Option ι → Bool) → ℝ` that is
monotone in coordinate `none` (`g(false, z) ≤ g(true, z)`) and maximizes `|ĝ({i})|` at `none`. -/
noncomputable def ofBalancedBoolean {g : (Option ι → Bool) → ℝ}
    (hbal : E g = 0) (hbool : IsBoolean g)
    (hmono0 : ∀ z : ι → Bool, g (QStab.HC.ocons false z) ≤ g (QStab.HC.ocons true z))
    (hmax : ∀ i : ι, |fc g {some i}| ≤ fc g {none}) : SectionLaw ι where
  c := fun z => (g (QStab.HC.ocons true z) + g (QStab.HC.ocons false z)) / 2
  d := fun z => (g (QStab.HC.ocons true z) - g (QStab.HC.ocons false z)) / 2
  hc_vals := fun z => by
    rcases hbool (QStab.HC.ocons true z) with hT | hT <;>
    rcases hbool (QStab.HC.ocons false z) with hF | hF <;> rw [hT, hF] <;> norm_num
  hd_vals := fun z => by
    have hm := hmono0 z
    rcases hbool (QStab.HC.ocons true z) with hT | hT <;>
    rcases hbool (QStab.HC.ocons false z) with hF | hF <;> rw [hT, hF] at hm ⊢
    · left; norm_num
    · right; norm_num
    · linarith
    · left; norm_num
  hcd := fun z => by
    have hm := hmono0 z
    rcases hbool (QStab.HC.ocons true z) with hT | hT <;>
    rcases hbool (QStab.HC.ocons false z) with hF | hF <;> rw [hT, hF] at hm ⊢
    · norm_num
    · norm_num
    · linarith
    · norm_num
  hc_bal := by
    rw [QStab.HC.E_option, QStab.HC.E_half_add] at hbal
    exact hbal
  hc_fc_le := fun i => by
    have hd_eq : E (fun z => (g (QStab.HC.ocons true z) - g (QStab.HC.ocons false z)) / 2) = fc g {none} := by
      unfold fc
      rw [QStab.HC.E_option, QStab.HC.E_half_add]
      congr 1; funext z; simp [chi_singleton, sgn]; ring
    have hc_eq : fc (fun z => (g (QStab.HC.ocons true z) + g (QStab.HC.ocons false z)) / 2) {i} =
        fc g {some i} := by
      unfold fc
      rw [QStab.HC.E_option, QStab.HC.E_half_add]
      congr 1; funext z; simp [chi_singleton]; ring
    rw [hd_eq, hc_eq]
    exact hmax i

/-- `E[F9(T_r g)] = E[(F9(a + r b) + F9(a - r b)) / 2]` for `g` decomposed into `SectionLaw`. -/
theorem E_F9_section_avg {g : (Option ι → Bool) → ℝ}
    (hbal : E g = 0) (hbool : IsBoolean g)
    (hmono0 : ∀ z : ι → Bool, g (QStab.HC.ocons false z) ≤ g (QStab.HC.ocons true z))
    (hmax : ∀ i : ι, |fc g {some i}| ≤ fc g {none}) (r : ℝ) :
    let S := ofBalancedBoolean hbal hbool hmono0 hmax
    E (fun x => Spec.F9 (T r g x)) =
      E (fun z => (Spec.F9 (S.a r z + r * S.b r z) + Spec.F9 (S.a r z - r * S.b r z)) / 2) := by
  intro S
  rw [QStab.HC.E_option, QStab.HC.E_half_add]
  congr 1; funext z
  rw [QStab.HC.T_option, QStab.HC.T_option]
  simp only [sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, neg_mul, ← sub_eq_add_neg]
  rfl

/-- `W1 g = S.β ^ 2 + S.v`. -/
theorem W1_eq_β_sq_add_v {g : (Option ι → Bool) → ℝ}
    (hbal : E g = 0) (hbool : IsBoolean g)
    (hmono0 : ∀ z : ι → Bool, g (QStab.HC.ocons false z) ≤ g (QStab.HC.ocons true z))
    (hmax : ∀ i : ι, |fc g {some i}| ≤ fc g {none}) :
    let S := ofBalancedBoolean hbal hbool hmono0 hmax
    W1 g = S.β ^ 2 + S.v := by
  intro S
  unfold W1
  rw [Fintype.sum_option]
  have hd_eq : fc g {none} = S.β := by
    unfold fc S ofBalancedBoolean β
    rw [QStab.HC.E_option, QStab.HC.E_half_add]
    congr 1; funext z; simp [chi_singleton, sgn]; ring
  have hc_eq : ∀ i : ι, fc g {some i} = S.ai i := fun i => by
    unfold fc S ofBalancedBoolean ai
    rw [QStab.HC.E_option, QStab.HC.E_half_add]
    congr 1; funext z; simp [chi_singleton]; ring
  rw [hd_eq]
  congr 1
  unfold v pow_sum
  exact Finset.sum_congr rfl fun i _ => by rw [hc_eq i]

end SectionLaw

end YuQ9.Base97


