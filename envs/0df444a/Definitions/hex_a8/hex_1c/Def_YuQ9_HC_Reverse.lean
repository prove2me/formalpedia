-- Prove2me | Definitions.hex_a8.hex_1c.Def_YuQ9_HC_Reverse
-- name    : YuQ9_HC_Reverse
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:31:11.290066+00:00
-- url     : https://prove2.me/theorems/a81ce81f-be0b-59e7-baca-a4bf45c6159a
-- title:
--   Upstream lift: YuQ9.HC.Reverse
-- statement:
--   Verbatim lift of the upstream file `YuQ9.HC.Reverse` from the symmetric-q-stability-lean Lean 4 release (arXiv:2612.11578). The file states: Concavity of `x ↦ x^s` on `[0, ∞)` for `0 < s ≤ 1`. -/ The card preserves the upstream text exactly, with only the import lines rewritten to the platform's card module names; no absolute-value bars were rewritten, because no card in this import closure defines its own absolute value.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
import Definitions.hex_8a.hex_a7.Def_YuQ9_HC_Forward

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


