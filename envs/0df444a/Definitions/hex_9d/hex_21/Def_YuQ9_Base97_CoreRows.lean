-- Prove2me | Definitions.hex_9d.hex_21.Def_YuQ9_Base97_CoreRows
-- name    : YuQ9_Base97_CoreRows
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:43:31.358414+00:00
-- url     : https://prove2.me/theorems/9d21a04d-a26f-5e9c-b84b-f72e7037f94d
-- title:
--   YuQ9.Base97.CoreRows: verbatim lift of upstream YuQ9/Base97/CoreRows.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Base97/CoreRows.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 54 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 898-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_21.hex_f0.Def_QStab_Fourier_Basic
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_8a.hex_a7.Def_YuQ9_HC_Forward
import Definitions.hex_a8.hex_1c.Def_YuQ9_HC_Reverse
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_cd.hex_7e.Def_YuQ9_Base97_Stein
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Base97 Core Active Inequality Rows (Rows 0–37, 40–66, 76–96)

This module proves the 86 active Base97 inequality rows for any `S : SectionLaw ι` on a box
`B_lo ≤ β ≤ B_hi`, `V_lo ≤ v ≤ V_hi`, `0 ≤ r ≤ r0 ≤ 1`:

1. **Secant & Tangent Helpers**: `CB`, `secSlope`, `secInt`, `pow_le_secant`, `tangent_pow_le`,
   `dfactOdd`, `TS_val`.
2. **Rows 0–10**: Box bounds, Parseval `d + Y² ≤ 1`, `W₁ ∈ [2/5, 29/32]` linearizations,
   and 4 McCormick enclosures on `(b - r² d) Y²`.
3. **Rows 11–16**: Six spectral energy inequalities on `c`, `d`, `1 - d`, and `g = c + x₁ d`.
4. **Rows 17–25**: Gaussian Rademacher even moments (`j = 2..6`) and `Y⁴, Y⁶` coefficient caps.
5. **Rows 26–37**: Eight coupled `(d, Y²)` spectral rows and four coupled `(c, Y³)` spectral rows.
6. **Rows 40–49**: Ten forward indicator hypercontractive rows on `(u₁^k + u₂^k)/2` and `b^k`.
7. **Rows 50–57**: Four degree-5/4 conditional regressions (`q_a`, `q_b`) and four lower Rademacher
   moment bounds (`j = 3, 4, 5, 6`).
8. **Rows 58–66**: Nine combined degree-3 / degree-5 chaos calibrations.
9. **Rows 76–96**: Twenty-one Khintchine / Stein coefficient-cap rows (`TS` tangents: 7 basic,
   7 refined, 7 Stein-kernel bootstrap).

Bonus HC/RHC Rows 99–114, the 12 source moment enclosures, and the 5 non-Fourier box exclusions
are provided in `YuQ9.Base97.Rows` (which re-exports this module).
-/

namespace YuQ9.Base97.Rows

open Finset QStab YuQ9.HC YuQ9.Base97 YuQ9.Base97.Stein

/-! ## Part 1: Box Secant / Tangent Helpers -/

/-- Upper secant of `β ↦ β²` on `[B_lo, B_hi]`: `C_B(d) = (B_lo + B_hi) d - B_lo B_hi`. -/
def CB (B_lo B_hi d : ℝ) : ℝ := (B_lo + B_hi) * d - B_lo * B_hi

lemma sq_le_CB {B_lo B_hi β : ℝ} (hlo : B_lo ≤ β) (hhi : β ≤ B_hi) :
    β ^ 2 ≤ CB B_lo B_hi β := by
  unfold CB; nlinarith

/-- Upper secant slope and intercept of `v ↦ v^j` on `[V_lo, V_hi]`. -/
noncomputable def secSlope (V_lo V_hi : ℝ) (j : ℕ) : ℝ :=
  if V_lo = V_hi then (j : ℝ) * V_lo ^ (j - 1)
  else (V_hi ^ j - V_lo ^ j) / (V_hi - V_lo)

noncomputable def secInt (V_lo V_hi : ℝ) (j : ℕ) : ℝ :=
  if V_lo = V_hi then (1 - (j : ℝ)) * V_lo ^ j
  else V_lo ^ j - ((V_hi ^ j - V_lo ^ j) / (V_hi - V_lo)) * V_lo

/-- Convex upper secant bound: for `j ≥ 1` and `0 ≤ V_lo ≤ v ≤ V_hi`,
`v^j ≤ secSlope V_lo V_hi j * v + secInt V_lo V_hi j`. -/
lemma pow_le_secant {V_lo V_hi v : ℝ} (h0 : 0 ≤ V_lo) (hlo : V_lo ≤ v) (hhi : v ≤ V_hi)
    {j : ℕ} (hj : 1 ≤ j) :
    v ^ j ≤ secSlope V_lo V_hi j * v + secInt V_lo V_hi j := by
  unfold secSlope secInt
  split_ifs with heq
  · have hv : v = V_lo := by linarith
    rw [hv]
    have hpow : V_lo ^ (j - 1) * V_lo = V_lo ^ j := by
      rw [← pow_succ, Nat.sub_add_cancel hj]
    exact le_of_eq (by
      calc V_lo ^ j = (j : ℝ) * V_lo ^ j + (1 - (j : ℝ)) * V_lo ^ j := by ring
        _ = (j : ℝ) * V_lo ^ (j - 1) * V_lo + (1 - (j : ℝ)) * V_lo ^ j := by
            rw [mul_assoc, hpow])
  · have hlt : V_lo < V_hi := lt_of_le_of_ne (le_trans hlo hhi) heq
    set t : ℝ := (v - V_lo) / (V_hi - V_lo)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hv : v = (1 - t) * V_lo + t * V_hi := by
      dsimp [t]; field_simp [ne_of_gt (sub_pos.mpr hlt)]; ring
    have hconv := (convexOn_pow j).2 (Set.mem_Ici.mpr h0)
      (Set.mem_Ici.mpr (le_trans h0 (le_trans hlo hhi))) (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul] at hconv
    rw [← hv] at hconv
    have hrhs : (1 - t) * V_lo ^ j + t * V_hi ^ j =
        (V_hi ^ j - V_lo ^ j) / (V_hi - V_lo) * v +
          (V_lo ^ j - (V_hi ^ j - V_lo ^ j) / (V_hi - V_lo) * V_lo) := by
      dsimp [t]; ring
    linarith

/-- Supporting tangent lower bound: for `j ≥ 1`, `0 ≤ Vm`, `0 ≤ v`,
`j * Vm^(j-1) * v - (j - 1) * Vm^j ≤ v^j`. -/
lemma tangent_pow_le {Vm v : ℝ} (hVm : 0 ≤ Vm) (hv : 0 ≤ v) :
    ∀ j : ℕ, 1 ≤ j → (j : ℝ) * Vm ^ (j - 1) * v - ((j : ℝ) - 1) * Vm ^ j ≤ v ^ j := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hstep : v ^ (k + 1 + 1) - ((k + 1 + 1 : ℕ) : ℝ) * Vm ^ (k + 1) * v +
        (((k + 1 + 1 : ℕ) : ℝ) - 1) * Vm ^ (k + 1 + 1) =
        v * (v ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * Vm ^ k * v + (((k + 1 : ℕ) : ℝ) - 1) * Vm ^ (k + 1)) +
        ((k + 1 : ℕ) : ℝ) * Vm ^ k * (v - Vm) ^ 2 := by
      push_cast; rw [pow_succ v (k + 1), pow_succ Vm (k + 1), pow_succ Vm k]; ring
    have hterm1 : 0 ≤ v * (v ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * Vm ^ k * v +
        (((k + 1 : ℕ) : ℝ) - 1) * Vm ^ (k + 1)) := by
      apply mul_nonneg hv
      have : k + 1 - 1 = k := by omega
      rw [this] at hih; linarith
    have hterm2 : 0 ≤ ((k + 1 : ℕ) : ℝ) * Vm ^ k * (v - Vm) ^ 2 := by positivity
    have hidx : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hidx]; linarith

/-- Odd double factorial `(2 j - 1)!!` (`1, 1, 3, 15, 105, 945, 10395`). -/
noncomputable def dfactOdd (j : ℕ) : ℝ := ((2 * j - 1).doubleFactorial : ℝ)

/-- Canonical 7 rational Khintchine tangent points `TS`. -/
noncomputable def TS_val : Fin 7 → ℝ
  | ⟨0, _⟩ => 5 / 8
  | ⟨1, _⟩ => 7 / 10
  | ⟨2, _⟩ => 3 / 4
  | ⟨3, _⟩ => 4 / 5
  | ⟨4, _⟩ => 17 / 20
  | ⟨5, _⟩ => 9 / 10
  | ⟨6, _⟩ => 19 / 20

lemma TS_val_pos (idx : Fin 7) : 0 < TS_val idx := by
  fin_cases idx <;> norm_num [TS_val]

/-! ## Part 2: Rows 0–10 (Box Bounds, Parseval, `W₁` Range, McCormick on `(b - r² d) Y²`) -/

section BaseRows

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)

lemma E_radSum_eq_zero (w : ι → ℝ) : E (radSum w) = 0 := by
  rw [← fc_empty, show radSum w = multilinChaos w 1 from (funext (multilinChaos_one w)).symm,
    fc_multilinChaos]
  simp

lemma E_Y_pow4_le : E (fun z => S.Y z ^ 4) ≤ 3 * S.v ^ 2 := E_radSum_pow_four_le S.ai

lemma E_Y_pow6_le : E (fun z => S.Y z ^ 6) ≤ 15 * S.v ^ 3 := E_radSum_pow_six_le S.ai

lemma E_Y_pow8_le : E (fun z => S.Y z ^ 8) ≤ 105 * S.v ^ 4 := E_radSum_pow_eight_le S.ai

theorem row0 {B_hi : ℝ} (hhi : S.β ≤ B_hi) : E S.d ≤ B_hi := hhi

theorem row1 {B_lo : ℝ} (hlo : B_lo ≤ S.β) : E (fun z => -S.d z) ≤ -B_lo := by
  rw [E_neg]; change -S.β ≤ -B_lo; linarith

theorem row2 {V_hi : ℝ} (hhi : S.v ≤ V_hi) : E (fun z => S.Y z ^ 2) ≤ V_hi := by
  rw [S.E_Y_sq]; exact hhi

theorem row3 {V_lo : ℝ} (hlo : V_lo ≤ S.v) : E (fun z => -S.Y z ^ 2) ≤ -V_lo := by
  rw [E_neg, S.E_Y_sq]; linarith

theorem row4 : E (fun z => S.Y z ^ 2 + S.d z) ≤ 1 := by
  rw [E_add, S.E_Y_sq]
  change S.v + S.β ≤ 1
  linarith [S.β_add_v_le_one]

theorem row5 {B_lo B_hi : ℝ} (hW1 : S.β ^ 2 + S.v ≤ 29 / 32) :
    let Bm := (B_lo + B_hi) / 2
    E (fun z => S.Y z ^ 2 + 2 * Bm * S.d z) ≤ 29 / 32 + Bm ^ 2 := by
  intro Bm
  rw [E_add, S.E_Y_sq, E_smul]
  change S.v + 2 * Bm * S.β ≤ 29 / 32 + Bm ^ 2
  nlinarith [sq_nonneg (S.β - Bm)]

theorem row6 {B_lo B_hi : ℝ} (hlo : B_lo ≤ S.β) (hhi : S.β ≤ B_hi) (hW1 : 2 / 5 ≤ S.β ^ 2 + S.v) :
    E (fun z => -S.Y z ^ 2 - (B_lo + B_hi) * S.d z) ≤ -(2 / 5 : ℝ) - B_lo * B_hi := by
  rw [E_sub, E_neg, S.E_Y_sq, E_smul]
  change -S.v - (B_lo + B_hi) * S.β ≤ -(2 / 5 : ℝ) - B_lo * B_hi
  nlinarith [sq_le_CB hlo hhi]

/-- Rows 7–8 (same-sign McCormick corners `(B0, V0) ∈ {(B_lo, V_lo), (B_hi, V_hi)}`):
when `(β - B0) * (v - V0) ≥ 0` and `r² ≤ 1`,
`E[-(b - r² d) Y² + (1 - r²)(B0 Y² + V0 d)] ≤ (1 - r²) B0 V0`. -/
theorem row7_8 {r B0 V0 : ℝ} (hr1 : r ^ 2 ≤ 1) (hmc : 0 ≤ (S.β - B0) * (S.v - V0)) :
    E (fun z => -(S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 +
      (1 - r ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z)) ≤ (1 - r ^ 2) * B0 * V0 := by
  have hrew : (fun z => -(S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 +
      (1 - r ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z)) =
      fun z => -((S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2) +
        ((1 - r ^ 2) * B0) * S.Y z ^ 2 + ((1 - r ^ 2) * V0) * S.d z := funext fun z => by ring
  rw [hrew, E_add, E_add, E_neg, S.E_b_sub_r2_d_mul_Y_sq, E_smul, S.E_Y_sq, E_smul]
  change -((1 - r ^ 2) * S.β * S.v) + (1 - r ^ 2) * B0 * S.v + (1 - r ^ 2) * V0 * S.β ≤ (1 - r ^ 2) * B0 * V0
  nlinarith

/-- Rows 9–10 (opposite-sign McCormick corners `(B0, V0) ∈ {(B_lo, V_hi), (B_hi, V_lo)}`):
when `(β - B0) * (v - V0) ≤ 0` and `r² ≤ 1`,
`E[(b - r² d) Y² - (1 - r²)(B0 Y² + V0 d)] ≤ -(1 - r²) B0 V0`. -/
theorem row9_10 {r B0 V0 : ℝ} (hr1 : r ^ 2 ≤ 1) (hmc : (S.β - B0) * (S.v - V0) ≤ 0) :
    E (fun z => (S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 -
      (1 - r ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z)) ≤ -((1 - r ^ 2) * B0 * V0) := by
  have hrew : (fun z => (S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 -
      (1 - r ^ 2) * (B0 * S.Y z ^ 2 + V0 * S.d z)) =
      fun z => (S.b r z - r ^ 2 * S.d z) * S.Y z ^ 2 -
        ((1 - r ^ 2) * B0) * S.Y z ^ 2 - ((1 - r ^ 2) * V0) * S.d z := funext fun z => by ring
  rw [hrew, E_sub, E_sub, S.E_b_sub_r2_d_mul_Y_sq, E_smul, S.E_Y_sq, E_smul]
  change (1 - r ^ 2) * S.β * S.v - (1 - r ^ 2) * B0 * S.v - (1 - r ^ 2) * V0 * S.β ≤ -((1 - r ^ 2) * B0 * V0)
  nlinarith

/-! ## Part 3: Rows 11–16 (Six Spectral Energy Inequalities) -/

/-- Parseval decomposition of `E[a²]`, `E[c a]`, `E[b²]`, `E[d b]` in terms of `β, v`. -/
lemma E_a_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    E (fun z => S.a r z ^ 2) ≤ r ^ 2 * (1 - r ^ 2) * S.v + r ^ 4 * (1 - S.β) := by
  have h1 : E (fun z => S.a r z ^ 2) = ∑ U : Finset ι, r ^ (2 * U.card) * fc S.c U ^ 2 := by
    rw [show (fun z => S.a r z ^ 2) = fun z => T r S.c z * T r S.c z from funext fun z => sq _, plancherel]
    refine Finset.sum_congr rfl fun U _ => by rw [fc_T]; ring
  have h2 : E (fun z => S.c z ^ 2) = ∑ U : Finset ι, fc S.c U ^ 2 := by
    rw [show (fun z => S.c z ^ 2) = fun z => S.c z * S.c z from funext fun z => sq _, plancherel]
    refine Finset.sum_congr rfl fun U _ => by ring
  have h0 : fc S.c ∅ = 0 := by rw [fc_empty]; exact S.hc_bal
  have hv_sum : S.v = ∑ U ∈ (Finset.univ : Finset ι).powersetCard 1, fc S.c U ^ 2 := by
    unfold SectionLaw.v pow_sum SectionLaw.ai
    simp [Finset.powersetCard_one]
  have hdiff : E (fun z => S.a r z ^ 2) - r ^ 4 * E (fun z => S.c z ^ 2) =
      ∑ U : Finset ι, (r ^ (2 * U.card) - r ^ 4) * fc S.c U ^ 2 := by
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => by ring
  have hle : ∑ U : Finset ι, (r ^ (2 * U.card) - r ^ 4) * fc S.c U ^ 2 ≤
      ∑ U ∈ (Finset.univ : Finset ι).powersetCard 1, (r ^ 2 - r ^ 4) * fc S.c U ^ 2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset ι))
      (fun U : Finset ι => U.card = 1) (fun U => (r ^ (2 * U.card) - r ^ 4) * fc S.c U ^ 2)
    have hpf : (Finset.univ : Finset ι).powersetCard 1 =
        (Finset.univ : Finset (Finset ι)).filter (fun U => U.card = 1) := by
      ext U; simp [Finset.mem_powersetCard]
    have hpart1 : ∑ U ∈ (Finset.univ : Finset (Finset ι)).filter (fun U => U.card = 1),
        (r ^ (2 * U.card) - r ^ 4) * fc S.c U ^ 2 =
        ∑ U ∈ (Finset.univ : Finset ι).powersetCard 1, (r ^ 2 - r ^ 4) * fc S.c U ^ 2 := by
      rw [hpf]
      refine Finset.sum_congr rfl fun U hU => by
        rw [(Finset.mem_filter.mp hU).2]
    have hpart2 : ∑ U ∈ (Finset.univ : Finset (Finset ι)).filter (fun U => ¬U.card = 1),
        (r ^ (2 * U.card) - r ^ 4) * fc S.c U ^ 2 ≤ 0 := by
      apply Finset.sum_nonpos; intro U hU
      have hne1 : U.card ≠ 1 := (Finset.mem_filter.mp hU).2
      rcases Nat.eq_zero_or_pos U.card with hc0 | hcp
      · rw [Finset.card_eq_zero.mp hc0, h0]; norm_num
      · have hge2 : 2 ≤ U.card := by omega
        have hpow : r ^ (2 * U.card) ≤ r ^ 4 := pow_le_pow_of_le_one hr0 hr1 (by omega)
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    linarith
  rw [← Finset.mul_sum, ← hv_sum] at hle
  rw [S.E_c_sq] at hdiff
  linarith

lemma E_b_sq_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    E (fun z => S.b r z ^ 2) ≤ S.β ^ 2 + r ^ 2 * S.β * (1 - S.β) := by
  have h1 : E (fun z => S.b r z ^ 2) = ∑ U : Finset ι, r ^ (2 * U.card) * fc S.d U ^ 2 := by
    rw [show (fun z => S.b r z ^ 2) = fun z => T r S.d z * T r S.d z from funext fun z => sq _, plancherel]
    refine Finset.sum_congr rfl fun U _ => by rw [fc_T]; ring
  have h2 : E (fun z => S.d z ^ 2) = ∑ U : Finset ι, fc S.d U ^ 2 := by
    rw [show (fun z => S.d z ^ 2) = fun z => S.d z * S.d z from funext fun z => sq _, plancherel]
    refine Finset.sum_congr rfl fun U _ => by ring
  have hEd2 : E (fun z => S.d z ^ 2) = S.β := by
    have : (fun z => S.d z ^ 2) = S.d := funext fun z => by rcases S.hd_vals z with h | h <;> simp [h]
    rw [this]; rfl
  have hdiff : E (fun z => S.b r z ^ 2) - r ^ 2 * E (fun z => S.d z ^ 2) =
      ∑ U : Finset ι, (r ^ (2 * U.card) - r ^ 2) * fc S.d U ^ 2 := by
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => by ring
  have hle : ∑ U : Finset ι, (r ^ (2 * U.card) - r ^ 2) * fc S.d U ^ 2 ≤ (1 - r ^ 2) * S.β ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
    have hrest : ∑ U ∈ Finset.univ.erase (∅ : Finset ι), (r ^ (2 * U.card) - r ^ 2) * fc S.d U ^ 2 ≤ 0 := by
      apply Finset.sum_nonpos; intro U hU
      have hne : U ≠ ∅ := Finset.ne_of_mem_erase hU
      have hge1 : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
      have hpow : r ^ (2 * U.card) ≤ r ^ 2 := pow_le_pow_of_le_one hr0 hr1 (by omega)
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    simp only [Finset.card_empty, mul_zero, pow_zero, fc_empty]
    change (1 - r ^ 2) * S.β ^ 2 + _ ≤ _
    linarith
  rw [hEd2] at hdiff
  linarith

lemma E_d_mul_b_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    E (fun z => S.d z * S.b r z) ≤ S.β ^ 2 + r * S.β * (1 - S.β) := by
  have h1 : E (fun z => S.d z * S.b r z) = ∑ U : Finset ι, r ^ U.card * fc S.d U ^ 2 := by
    unfold SectionLaw.b; rw [plancherel]
    refine Finset.sum_congr rfl fun U _ => by rw [fc_T]; ring
  have h2 : E (fun z => S.d z ^ 2) = ∑ U : Finset ι, fc S.d U ^ 2 := by
    rw [show (fun z => S.d z ^ 2) = fun z => S.d z * S.d z from funext fun z => sq _, plancherel]
    refine Finset.sum_congr rfl fun U _ => by ring
  have hEd2 : E (fun z => S.d z ^ 2) = S.β := by
    have : (fun z => S.d z ^ 2) = S.d := funext fun z => by rcases S.hd_vals z with h | h <;> simp [h]
    rw [this]; rfl
  have hdiff : E (fun z => S.d z * S.b r z) - r * E (fun z => S.d z ^ 2) =
      ∑ U : Finset ι, (r ^ U.card - r) * fc S.d U ^ 2 := by
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun U _ => by ring
  have hle : ∑ U : Finset ι, (r ^ U.card - r) * fc S.d U ^ 2 ≤ (1 - r) * S.β ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
    have hrest : ∑ U ∈ Finset.univ.erase (∅ : Finset ι), (r ^ U.card - r) * fc S.d U ^ 2 ≤ 0 := by
      apply Finset.sum_nonpos; intro U hU
      have hge1 : 1 ≤ U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.ne_of_mem_erase hU))
      have hpow : r ^ U.card ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1 hge1
      rw [pow_one] at hpow
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    simp only [Finset.card_empty, pow_zero, fc_empty]
    change (1 - r) * S.β ^ 2 + _ ≤ _
    linarith
  rw [hEd2] at hdiff; linarith

/-- Row 11: `E[a² - r²(1 - r²) Y² + r⁴ d] ≤ r⁴`. -/
theorem row11 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    E (fun z => S.a r z ^ 2 - r ^ 2 * (1 - r ^ 2) * S.Y z ^ 2 + r ^ 4 * S.d z) ≤ r ^ 4 := by
  rw [E_add, E_sub, E_smul, S.E_Y_sq, E_smul]
  have h := E_a_sq_le S hr0 hr1
  change E (fun z => S.a r z ^ 2) - r ^ 2 * (1 - r ^ 2) * S.v + r ^ 4 * S.β ≤ r ^ 4
  linarith

/-- Row 12: `E[a² - r² c a - r²(1 - r) Y²] ≤ 0`. -/
theorem row12 {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    E (fun z => S.a r z ^ 2 - r ^ 2 * (S.c z * S.a r z) - r ^ 2 * (1 - r) * S.Y z ^ 2) ≤ 0 := by
  let f : (ι → Bool) → ℝ := fun z => S.c z - S.Y z
  have hf0 : fc f ∅ = 0 := by
    rw [fc_empty]; dsimp [f]; rw [E_sub, S.hc_bal, SectionLaw.Y, E_radSum_eq_zero]; ring
  have hf1 : ∀ i : ι, fc f {i} = 0 := fun i => by
    unfold fc; dsimp [f]
    have hrew : (fun z => (S.c z - S.Y z) * chi {i} z) = fun z => S.c z * chi {i} z - S.Y z * chi {i} z :=
      funext fun z => by ring
    rw [hrew, E_sub]
    have hc1 : E (fun z => S.c z * chi {i} z) = S.ai i := rfl
    have hY1 : E (fun z => S.Y z * chi {i} z) = S.ai i := by
      have h1 : E (fun z => S.Y z * chi {i} z) = fc (radSum S.ai) {i} := rfl
      rw [h1, show radSum S.ai = multilinChaos S.ai 1 from (funext (multilinChaos_one S.ai)).symm,
        fc_multilinChaos]
      simp
    linarith
  have hf01 : ∀ U : Finset ι, U.card < 2 → fc f U = 0 := fun U hU => by
    have hcases : U.card = 0 ∨ U.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; exact hf0
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1; exact hf1 i
  have hTf : T r f = fun z => S.a r z - r * S.Y z := by
    funext z; dsimp [f]; rw [T_sub]; unfold SectionLaw.a SectionLaw.Y; rw [T_radSum]
  have hspec := E_T_sq_le_r2_mul_inner hr0 hr1 hf01
  rw [hTf] at hspec
  have hL : E (fun z => (S.a r z - r * S.Y z) ^ 2) = E (fun z => S.a r z ^ 2) - r ^ 2 * S.v := by
    have hrew : (fun z => (S.a r z - r * S.Y z) ^ 2) =
        fun z => S.a r z ^ 2 - (2 * r) * (S.a r z * S.Y z) + r ^ 2 * S.Y z ^ 2 := funext fun z => by ring
    have haY : E (fun z => S.a r z * S.Y z) = r * S.v := by
      have h3 := S.eq_h3 r; rw [E_sub, E_smul, S.E_Y_sq] at h3; linarith
    rw [hrew, E_add, E_sub, E_smul, E_smul, haY, S.E_Y_sq]; ring
  have hR : E (fun z => f z * (S.a r z - r * S.Y z)) = E (fun z => S.c z * S.a r z) - r * S.v := by
    have hrew : (fun z => f z * (S.a r z - r * S.Y z)) =
        fun z => S.c z * S.a r z - r * (S.c z * S.Y z) - S.a r z * S.Y z + r * S.Y z ^ 2 :=
      funext fun z => by dsimp [f]; ring
    have haY : E (fun z => S.a r z * S.Y z) = r * S.v := by
      have h3 := S.eq_h3 r; rw [E_sub, E_smul, S.E_Y_sq] at h3; linarith
    rw [hrew, E_add, E_sub, E_sub, E_smul, E_smul, S.E_c_mul_Y, haY, S.E_Y_sq]; ring
  rw [hL, hR] at hspec
  rw [E_sub, E_sub, E_smul, E_smul, S.E_Y_sq]
  linarith

/-- Spectral energy on `d - β`: `E[b² - r d b] ≤ (1 - r) β²`. -/
lemma E_b_sq_sub_r_db_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    E (fun z => S.b r z ^ 2 - r * (S.d z * S.b r z)) ≤ (1 - r) * S.β ^ 2 := by
  let f : (ι → Bool) → ℝ := fun z => S.d z - S.β
  have hf0 : fc f ∅ = 0 := by rw [fc_empty]; dsimp [f]; rw [E_sub, E_const]; unfold SectionLaw.β; ring
  have hTf : T r f = fun z => S.b r z - S.β := by funext z; dsimp [f]; rw [T_sub, T_const]; rfl
  have hspec := E_T_sq_le_r_mul_inner hr0 hr1 hf0
  rw [hTf] at hspec
  have hEb : E (S.b r) = S.β := by have h1 := S.eq_h1 r; rw [E_sub] at h1; unfold SectionLaw.β; linarith
  have hL : E (fun z => (S.b r z - S.β) ^ 2) = E (fun z => S.b r z ^ 2) - S.β ^ 2 := by
    have hrew : (fun z => (S.b r z - S.β) ^ 2) = fun z => S.b r z ^ 2 - (2 * S.β) * S.b r z + S.β ^ 2 :=
      funext fun z => by ring
    rw [hrew, E_add, E_sub, E_smul, E_const, hEb]; ring
  have hR : E (fun z => f z * (S.b r z - S.β)) = E (fun z => S.d z * S.b r z) - S.β ^ 2 := by
    have hrew : (fun z => f z * (S.b r z - S.β)) =
        fun z => S.d z * S.b r z - S.β * S.d z - S.β * S.b r z + S.β ^ 2 := funext fun z => by dsimp [f]; ring
    rw [hrew, E_add, E_sub, E_sub, E_smul, E_smul, E_const, hEb]; unfold SectionLaw.β; ring
  rw [hL, hR] at hspec
  rw [E_sub, E_smul]; linarith

/-- Row 13: `E[b² - r d b - (1 - r) C_B(d)] ≤ 0`. -/
theorem row13 {r B_lo B_hi : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlo : B_lo ≤ S.β) (hhi : S.β ≤ B_hi) :
    E (fun z => S.b r z ^ 2 - r * (S.d z * S.b r z) - (1 - r) * CB B_lo B_hi (S.d z)) ≤ 0 := by
  have h1 := E_b_sq_sub_r_db_le S hr0 hr1
  rw [E_sub, E_smul] at h1
  have hCB : E (fun z => CB B_lo B_hi (S.d z)) = CB B_lo B_hi S.β := by
    unfold CB; rw [E_sub, E_smul, E_const]; rfl
  rw [E_sub, E_sub, E_smul, E_smul, hCB]
  nlinarith [sq_le_CB hlo hhi]

/-- Row 14: `(1 / 4) E[(1 - b)² + a² - r((1 - d)(1 - b) + c a) - (1 - r)(1 - 2 d + C_B(d))] ≤ 0`. -/
theorem row14 {r B_lo B_hi : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlo : B_lo ≤ S.β) (hhi : S.β ≤ B_hi) :
    (1 / 4 : ℝ) * E (fun z => (1 - S.b r z) ^ 2 + S.a r z ^ 2 -
      r * ((1 - S.d z) * (1 - S.b r z) + S.c z * S.a r z) -
      (1 - r) * (1 - 2 * S.d z + CB B_lo B_hi (S.d z))) ≤ 0 := by
  have hca : E (fun z => S.a r z ^ 2) ≤ r * E (fun z => S.c z * S.a r z) :=
    E_T_sq_le_r_mul_inner hr0 hr1 (by rw [fc_empty]; exact S.hc_bal)
  have hdb := row13 S hr0 hr1 hlo hhi
  have hrew : (fun z => (1 - S.b r z) ^ 2 + S.a r z ^ 2 -
      r * ((1 - S.d z) * (1 - S.b r z) + S.c z * S.a r z) -
      (1 - r) * (1 - 2 * S.d z + CB B_lo B_hi (S.d z))) =
      fun z => (S.b r z ^ 2 - r * (S.d z * S.b r z) - (1 - r) * CB B_lo B_hi (S.d z)) +
        (S.a r z ^ 2 - r * (S.c z * S.a r z)) - (2 - r) * (S.b r z - S.d z) := funext fun z => by ring
  have hca' : E (fun z => S.a r z ^ 2 - r * (S.c z * S.a r z)) ≤ 0 := by
    rw [E_sub, E_smul]; linarith
  rw [hrew, E_sub, E_add, E_smul, S.eq_h1 r]
  linarith

/-- Row 15: `E[a² + r² b² - r²(c a + r d b) - r²(1 - r)(C_B(d) + Y²)] ≤ 0`. -/
theorem row15 {r B_lo B_hi : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlo : B_lo ≤ S.β) (hhi : S.β ≤ B_hi) :
    E (fun z => S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 - r ^ 2 * (S.c z * S.a r z + r * (S.d z * S.b r z)) -
      r ^ 2 * (1 - r) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) ≤ 0 := by
  have h12 := row12 S hr0 hr1
  have h13 := row13 S hr0 hr1 hlo hhi
  have hrew : (fun z => S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 - r ^ 2 * (S.c z * S.a r z + r * (S.d z * S.b r z)) -
      r ^ 2 * (1 - r) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) =
      fun z => (S.a r z ^ 2 - r ^ 2 * (S.c z * S.a r z) - r ^ 2 * (1 - r) * S.Y z ^ 2) +
        r ^ 2 * (S.b r z ^ 2 - r * (S.d z * S.b r z) - (1 - r) * CB B_lo B_hi (S.d z)) :=
    funext fun z => by ring
  rw [hrew, E_add, E_smul]
  nlinarith [sq_nonneg r]

/-- Row 16: `E[a² + r² b² - r²(1 - r²)(C_B(d) + Y²)] ≤ r⁴`. -/
theorem row16 {r B_lo B_hi : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlo : B_lo ≤ S.β) (hhi : S.β ≤ B_hi) :
    E (fun z => S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 -
      r ^ 2 * (1 - r ^ 2) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) ≤ r ^ 4 := by
  have ha := E_a_sq_le S hr0 hr1
  have hb := E_b_sq_le S hr0 hr1
  have hCB : E (fun z => CB B_lo B_hi (S.d z)) = CB B_lo B_hi S.β := by
    unfold CB; rw [E_sub, E_smul, E_const]; rfl
  have hrew : (fun z => S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 -
      r ^ 2 * (1 - r ^ 2) * (CB B_lo B_hi (S.d z) + S.Y z ^ 2)) =
      fun z => S.a r z ^ 2 + r ^ 2 * S.b r z ^ 2 -
        (r ^ 2 * (1 - r ^ 2)) * CB B_lo B_hi (S.d z) - (r ^ 2 * (1 - r ^ 2)) * S.Y z ^ 2 :=
    funext fun z => by ring
  rw [hrew, E_sub, E_sub, E_add, E_smul, E_smul, E_smul, hCB, S.E_Y_sq]
  have h1r : 0 ≤ r ^ 2 * (1 - r ^ 2) := mul_nonneg (sq_nonneg r) (by nlinarith)
  nlinarith [sq_le_CB hlo hhi, sq_nonneg r]

/-! ## Part 4: Rows 17–25 (Rademacher Even Moments & `Y⁴, Y⁶` Coefficient Caps) -/

/-- Rows 17–21 (`j ∈ {2, 3, 4, 5, 6}`):
`E[Y^{2j} / (2j - 1)!! - secSlope(j) * Y²] ≤ secInt(j)`. -/
theorem row17_21 {V_lo V_hi : ℝ} (h0 : 0 ≤ V_lo) (hlo : V_lo ≤ S.v) (hhi : S.v ≤ V_hi)
    {j : ℕ} (hj : 1 ≤ j) :
    E (fun z => S.Y z ^ (2 * j) / dfactOdd j - secSlope V_lo V_hi j * S.Y z ^ 2) ≤
      secInt V_lo V_hi j := by
  have hdf_pos : 0 < dfactOdd j := by
    unfold dfactOdd
    exact Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hmom : E (fun z => S.Y z ^ (2 * j)) ≤ dfactOdd j * S.v ^ j :=
    QStab.E_radSum_pow_le S.ai j
  have hrew : (fun z => S.Y z ^ (2 * j) / dfactOdd j - secSlope V_lo V_hi j * S.Y z ^ 2) =
      fun z => (1 / dfactOdd j) * S.Y z ^ (2 * j) - secSlope V_lo V_hi j * S.Y z ^ 2 :=
    funext fun z => by ring
  rw [hrew, E_sub, E_smul, E_smul, S.E_Y_sq]
  have h1 : (1 / dfactOdd j) * E (fun z => S.Y z ^ (2 * j)) ≤ S.v ^ j := by
    rw [one_div_mul_eq_div, div_le_iff₀ hdf_pos]; linarith
  have h2 := pow_le_secant h0 hlo hhi hj
  linarith

/-- Row 22: `E[-Y⁴ + (6 V_m - 2 B_hi²) Y²] ≤ 3 V_m²`. -/
theorem row22 {B_hi V_lo V_hi : ℝ} (hBhi : S.β ≤ B_hi) :
    let Vm := (V_lo + V_hi) / 2
    E (fun z => -S.Y z ^ 4 + (6 * Vm - 2 * B_hi ^ 2) * S.Y z ^ 2) ≤ 3 * Vm ^ 2 := by
  intro Vm
  rw [E_add, E_neg, S.E_Y_pow4, E_smul, S.E_Y_sq]
  have hs2 : S.s2 ≤ B_hi ^ 2 * S.v :=
    le_trans S.s2_le (mul_le_mul_of_nonneg_right (by nlinarith [S.β_nonneg]) S.v_nonneg)
  nlinarith [sq_nonneg (S.v - Vm)]

/-- Row 23: `E[-Y⁴ + 2 V_m Y²] ≤ V_m²`. -/
theorem row23 {V_lo V_hi : ℝ} :
    let Vm := (V_lo + V_hi) / 2
    E (fun z => -S.Y z ^ 4 + 2 * Vm * S.Y z ^ 2) ≤ Vm ^ 2 := by
  intro Vm
  rw [E_add, E_neg, E_smul, S.E_Y_sq]
  have hcs : S.v ^ 2 ≤ E (fun z => S.Y z ^ 4) := by
    have h := QStab.HC.E_mul_sq_le (fun _ : ι → Bool => (1 : ℝ)) (fun z => S.Y z ^ 2)
    have h1 : E (fun _ : ι → Bool => (1 : ℝ) ^ 2) = 1 := by simp [E_const]
    have h2 : E (fun z => (1 : ℝ) * S.Y z ^ 2) = S.v := by simpa using S.E_Y_sq
    have h3 : (fun z => (S.Y z ^ 2) ^ 2) = fun z => S.Y z ^ 4 := funext fun z => by ring
    rw [h1, h2, h3, one_mul] at h; exact h
  nlinarith [sq_nonneg (S.v - Vm)]

/-- Row 24: `(1/15) E[-Y⁶ + 15 V_lo Y⁴ - 30 secSlope(3) Y²] ≤ 2 * secInt(3)`. -/
theorem row24 {V_lo V_hi : ℝ} (h0 : 0 ≤ V_lo) (hlo : V_lo ≤ S.v) (hhi : S.v ≤ V_hi) :
    (1 / 15 : ℝ) * E (fun z => -S.Y z ^ 6 + 15 * V_lo * S.Y z ^ 4 -
      30 * secSlope V_lo V_hi 3 * S.Y z ^ 2) ≤ 2 * secInt V_lo V_hi 3 := by
  rw [E_sub, E_add, E_neg, E_smul, E_smul, S.E_Y_sq]
  have hY4_nn : 0 ≤ E (fun z => S.Y z ^ 4) := QStab.HC.E_nonneg_of fun z => by positivity
  have h1 : -E (fun z => S.Y z ^ 6) + 15 * V_lo * E (fun z => S.Y z ^ 4) ≤ 30 * S.v ^ 3 := by
    have hstep : 15 * V_lo * E (fun z => S.Y z ^ 4) ≤ 15 * S.v * E (fun z => S.Y z ^ 4) :=
      mul_le_mul_of_nonneg_right (by linarith) hY4_nn
    have hid : -E (fun z => S.Y z ^ 6) + 15 * S.v * E (fun z => S.Y z ^ 4) = 30 * S.v ^ 3 - 16 * S.s3 := by
      rw [S.E_Y_pow6, S.E_Y_pow4]; ring
    linarith [S.s3_nonneg]
  have hsec := pow_le_secant h0 hlo hhi (j := 3) (by omega)
  linarith

/-- Row 25: `(1/15) E[Y⁶ + (8 B_lo² - 15 V_hi) Y⁴ + (90 V_m² - 24 B_hi² secSlope(2)) Y²]
≤ 4 V_m³ + (8/5) B_hi² secInt(2)`. -/
theorem row25 {B_lo B_hi V_lo V_hi : ℝ}
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi) :
    let Vm := (V_lo + V_hi) / 2
    (1 / 15 : ℝ) * E (fun z => S.Y z ^ 6 + (8 * B_lo ^ 2 - 15 * V_hi) * S.Y z ^ 4 +
      (90 * Vm ^ 2 - 24 * B_hi ^ 2 * secSlope V_lo V_hi 2) * S.Y z ^ 2) ≤
      4 * Vm ^ 3 + (8 / 5 : ℝ) * B_hi ^ 2 * secInt V_lo V_hi 2 := by
  intro Vm
  rw [E_add, E_add, E_smul, E_smul, S.E_Y_sq]
  have hY4_nn : 0 ≤ E (fun z => S.Y z ^ 4) := QStab.HC.E_nonneg_of fun z => by positivity
  have hcoef_le : 8 * B_lo ^ 2 - 15 * V_hi ≤ 8 * S.β ^ 2 - 15 * S.v := by nlinarith
  have h1 : E (fun z => S.Y z ^ 6) + (8 * B_lo ^ 2 - 15 * V_hi) * E (fun z => S.Y z ^ 4) ≤
      -30 * S.v ^ 3 + 24 * S.β ^ 2 * S.v ^ 2 := by
    have hstep := mul_le_mul_of_nonneg_right hcoef_le hY4_nn
    have hid : E (fun z => S.Y z ^ 6) + (8 * S.β ^ 2 - 15 * S.v) * E (fun z => S.Y z ^ 4) =
        -30 * S.v ^ 3 + 24 * S.β ^ 2 * S.v ^ 2 + 16 * (S.s3 - S.β ^ 2 * S.s2) := by
      rw [S.E_Y_pow6, S.E_Y_pow4]; ring
    linarith [S.s3_le]
  have htan3 : 3 * Vm ^ 2 * S.v - 2 * Vm ^ 3 ≤ S.v ^ 3 := by
    have h := tangent_pow_le (Vm := Vm) (v := S.v) (by dsimp [Vm]; linarith) S.v_nonneg 3 (by omega)
    norm_num at h; linarith
  have hsec2 := pow_le_secant hV0 hVlo hVhi (j := 2) (by omega)
  have hβ2 : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
  have h24 : 24 * S.β ^ 2 * S.v ^ 2 ≤ 24 * B_hi ^ 2 * (secSlope V_lo V_hi 2 * S.v + secInt V_lo V_hi 2) := by
    have hsq_nn : 0 ≤ S.v ^ 2 := sq_nonneg _
    have hBhi2_nn : 0 ≤ B_hi ^ 2 := sq_nonneg _
    nlinarith
  linarith

/-! ## Part 5: Rows 26–37 (Coupled `(d, Y²)` and `(c, Y³)` Spectral Energies) -/

/-- Rows 26–33 (coupled `(d, Y²)` spectral energy):
for any `z : ℝ` and sign-appropriate corner `(B0, V0)` with `0 ≤ z * (β - B0) * (v - V0)`,
`E[b² - r d b - (1 - r) C_B(d) - r³(1 - r) (2 z (d Y² - B0 Y² - V0 d + B0 V0) + z² (Y⁴ - 2 V_m Y² + V_m²))] ≤ 0`. -/
theorem row26_33 {r B_lo B_hi V_lo V_hi z B0 V0 : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hlo : B_lo ≤ S.β) (hhi : S.β ≤ B_hi)
    (hmc : 0 ≤ z * (S.β - B0) * (S.v - V0)) :
    let Vm := (V_lo + V_hi) / 2
    let k := r ^ 3 * (1 - r)
    E (fun x => S.b r x ^ 2 - r * (S.d x * S.b r x) - (1 - r) * CB B_lo B_hi (S.d x) -
      k * (2 * z * (S.d x * S.Y x ^ 2 - B0 * S.Y x ^ 2 - V0 * S.d x + B0 * V0) +
        z ^ 2 * (S.Y x ^ 4 - 2 * Vm * S.Y x ^ 2 + Vm ^ 2))) ≤ 0 := by
  intro Vm k
  let P2 : (ι → Bool) → ℝ := pureDeg2 S.ai
  let h : (ι → Bool) → ℝ := fun x => (S.d x - S.β) + z * P2 x
  have hP2_mean : E P2 = 0 := by
    dsimp [P2]; unfold pureDeg2; rw [E_sub, E_const]
    have h1 : E (fun x => radSum S.ai x ^ 2) = pow_sum S.ai 2 := S.E_Y_sq
    rw [h1, sub_self]
  have hTP2 : T r P2 = fun x => r ^ 2 * P2 x := funext fun x => T_pureDeg2 r S.ai x
  have hh0 : fc h ∅ = 0 := by
    rw [fc_empty]; dsimp [h]; rw [E_add, E_sub, E_const, E_smul, hP2_mean]; unfold SectionLaw.β; ring
  have hTh : T r h = fun x => (S.b r x - S.β) + (r ^ 2 * z) * P2 x := by
    funext x; dsimp [h]; rw [T_add, T_sub, T_const, T_smul, hTP2]; unfold SectionLaw.b; ring
  have hspec := E_T_sq_le_r_mul_inner hr0 hr1 hh0
  rw [hTh] at hspec
  have hEb : E (S.b r) = S.β := by have h1 := S.eq_h1 r; rw [E_sub] at h1; unfold SectionLaw.β; linarith
  have hcross1 : E (fun x => (S.b r x - S.β) * P2 x) = r ^ 2 * E (fun x => (S.d x - S.β) * P2 x) := by
    have h1 : E (fun x => S.b r x * P2 x) = r ^ 2 * E (fun x => S.d x * P2 x) := by
      unfold SectionLaw.b; rw [← E_mul_T, hTP2]
      have : (fun x => S.d x * (r ^ 2 * P2 x)) = fun x => r ^ 2 * (S.d x * P2 x) := funext fun x => by ring
      rw [this, E_smul]
    have h2 : (fun x => (S.b r x - S.β) * P2 x) = fun x => S.b r x * P2 x - S.β * P2 x := funext fun x => by ring
    have h3 : (fun x => (S.d x - S.β) * P2 x) = fun x => S.d x * P2 x - S.β * P2 x := funext fun x => by ring
    rw [h2, h3, E_sub, E_sub, E_smul, hP2_mean, h1]; ring
  have hP2_sq : E (fun x => P2 x ^ 2) = E (fun x => S.Y x ^ 4) - S.v ^ 2 := by
    have hrew : (fun x => P2 x ^ 2) = fun x => S.Y x ^ 4 - (2 * S.v) * S.Y x ^ 2 + S.v ^ 2 := by
      funext x; dsimp [P2]; unfold pureDeg2 SectionLaw.Y SectionLaw.v; ring
    rw [hrew, E_add, E_sub, E_smul, E_const, S.E_Y_sq]; ring
  have hdP2 : E (fun x => (S.d x - S.β) * P2 x) = E (fun x => S.d x * S.Y x ^ 2) - S.β * S.v := by
    have hrew : (fun x => (S.d x - S.β) * P2 x) =
        fun x => S.d x * S.Y x ^ 2 - S.v * S.d x - S.β * S.Y x ^ 2 + S.β * S.v := by
      funext x; dsimp [P2]; unfold pureDeg2 SectionLaw.Y SectionLaw.v; ring
    rw [hrew, E_add, E_sub, E_sub, E_smul, E_smul, E_const, S.E_Y_sq]; unfold SectionLaw.β; ring
  have hL : E (fun x => ((S.b r x - S.β) + r ^ 2 * z * P2 x) ^ 2) =
      E (fun x => S.b r x ^ 2) - S.β ^ 2 +
        2 * r ^ 4 * z * (E (fun x => S.d x * S.Y x ^ 2) - S.β * S.v) +
        r ^ 4 * z ^ 2 * (E (fun x => S.Y x ^ 4) - S.v ^ 2) := by
    have hrew : (fun x => ((S.b r x - S.β) + r ^ 2 * z * P2 x) ^ 2) =
        fun x => (S.b r x ^ 2 - (2 * S.β) * S.b r x + S.β ^ 2) +
          (2 * r ^ 2 * z) * ((S.b r x - S.β) * P2 x) + (r ^ 4 * z ^ 2) * P2 x ^ 2 := funext fun x => by ring
    rw [hrew, E_add, E_add, E_add, E_sub, E_smul, E_const, E_smul, E_smul, hEb, hcross1, hdP2, hP2_sq]; ring
  have hR : E (fun x => h x * ((S.b r x - S.β) + r ^ 2 * z * P2 x)) =
      E (fun x => S.d x * S.b r x) - S.β ^ 2 +
        2 * r ^ 2 * z * (E (fun x => S.d x * S.Y x ^ 2) - S.β * S.v) +
        r ^ 2 * z ^ 2 * (E (fun x => S.Y x ^ 4) - S.v ^ 2) := by
    have hrew : (fun x => h x * ((S.b r x - S.β) + r ^ 2 * z * P2 x)) =
        fun x => (S.d x * S.b r x - S.β * S.d x - S.β * S.b r x + S.β ^ 2) +
          (r ^ 2 * z) * ((S.d x - S.β) * P2 x) + z * ((S.b r x - S.β) * P2 x) +
          (r ^ 2 * z ^ 2) * P2 x ^ 2 := funext fun x => by dsimp [h]; ring
    rw [hrew, E_add, E_add, E_add, E_add, E_sub, E_sub, E_smul, E_smul, E_const,
      E_smul, E_smul, E_smul, hEb, hcross1, hdP2, hP2_sq]
    unfold SectionLaw.β; ring
  rw [hL, hR] at hspec
  have hCB : E (fun x => CB B_lo B_hi (S.d x)) = CB B_lo B_hi S.β := by
    unfold CB; rw [E_sub, E_smul, E_const]; rfl
  have hrew_goal : (fun x => S.b r x ^ 2 - r * (S.d x * S.b r x) - (1 - r) * CB B_lo B_hi (S.d x) -
      k * (2 * z * (S.d x * S.Y x ^ 2 - B0 * S.Y x ^ 2 - V0 * S.d x + B0 * V0) +
        z ^ 2 * (S.Y x ^ 4 - 2 * Vm * S.Y x ^ 2 + Vm ^ 2))) =
      fun x => S.b r x ^ 2 - r * (S.d x * S.b r x) - (1 - r) * CB B_lo B_hi (S.d x) -
        (2 * z * k) * (S.d x * S.Y x ^ 2) + (2 * z * k * B0) * S.Y x ^ 2 +
        (2 * z * k * V0) * S.d x - (2 * z * k * B0 * V0) -
        (z ^ 2 * k) * S.Y x ^ 4 + (2 * z ^ 2 * k * Vm) * S.Y x ^ 2 - (z ^ 2 * k * Vm ^ 2) :=
    funext fun x => by ring
  rw [hrew_goal, E_sub, E_add, E_sub, E_sub, E_add, E_add, E_sub, E_sub, E_sub,
    E_smul, E_smul, E_smul, E_smul, E_smul, E_const, E_smul, E_smul, E_const, hCB, S.E_Y_sq]
  change E (fun x => S.b r x ^ 2) - r * E (fun x => S.d x * S.b r x) - (1 - r) * CB B_lo B_hi S.β -
      2 * z * k * E (fun x => S.d x * S.Y x ^ 2) + 2 * z * k * B0 * S.v + 2 * z * k * V0 * S.β -
      2 * z * k * B0 * V0 - z ^ 2 * k * E (fun x => S.Y x ^ 4) + 2 * z ^ 2 * k * Vm * S.v -
      z ^ 2 * k * Vm ^ 2 ≤ 0
  have hk_nn : 0 ≤ k := mul_nonneg (pow_nonneg hr0 3) (by linarith)
  have hmc' : 0 ≤ k * (2 * (z * (S.β - B0) * (S.v - V0))) := by nlinarith
  have hvm' : 0 ≤ k * z ^ 2 * (S.v - Vm) ^ 2 := by positivity
  have hcb' : 0 ≤ (1 - r) * (CB B_lo B_hi S.β - S.β ^ 2) := mul_nonneg (by linarith) (by linarith [sq_le_CB hlo hhi])
  dsimp [k] at hmc' hvm' ⊢
  linarith

/-- Unified degree-3 / degree-5 chaos spectral energy identity (covers BOTH Rows 34–37 when `z5 = 0`
and Rows 58–66 when `z5 ≤ 0`!):
for any `z3, z5 : ℝ` and `0 ≤ r ≤ 1`,
`E[a² - r² c a - r²(1 - r) Y²] ≤ k3 * (2 z3 E[c Y³ - Y⁴] + z3² E[P3²]) + k5 * (2 z5 E[c P5] + z5² E[P5²])`
where `k3 = r⁵(1 - r)`, `k5 = r⁷(1 - r³)`. -/
theorem chaos_spectral_energy {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (z3 z5 : ℝ) :
    let P3 := pureDeg3 S.ai
    let P5 := pureDeg5 S.ai
    let k3 := r ^ 5 * (1 - r)
    let k5 := r ^ 7 * (1 - r ^ 3)
    E (fun x => S.a r x ^ 2 - r ^ 2 * (S.c x * S.a r x) - r ^ 2 * (1 - r) * S.Y x ^ 2) ≤
      k3 * (2 * z3 * E (fun x => S.c x * S.Y x ^ 3 - S.Y x ^ 4) + z3 ^ 2 * E (fun x => P3 x ^ 2)) +
      k5 * (2 * z5 * E (fun x => S.c x * P5 x) + z5 ^ 2 * E (fun x => P5 x ^ 2)) := by
  intro P3 P5 k3 k5
  let u : (ι → Bool) → ℝ := fun x => S.c x - S.Y x
  let f : (ι → Bool) → ℝ := fun x => u x + z3 * P3 x + z5 * P5 x
  have hTP3 : T r P3 = fun x => r ^ 3 * P3 x := funext fun x => T_pureDeg3 r S.ai x
  have hTP5 : T r P5 = fun x => r ^ 5 * P5 x := funext fun x => T_pureDeg5 r S.ai x
  have hY_deg : ∀ S' : Finset ι, S'.card ≠ 1 → fc S.Y S' = 0 := fun S' hS' => by
    have : S.Y = multilinChaos S.ai 1 := (funext (multilinChaos_one S.ai)).symm
    rw [this, fc_multilinChaos, if_neg hS']
  have hP3_deg : ∀ S' : Finset ι, S'.card ≠ 3 → fc P3 S' = 0 := fun S' hS' => by
    have : P3 = multilinChaos S.ai 3 := (funext (multilinChaos_three S.ai)).symm
    rw [this, fc_multilinChaos, if_neg hS']
  have hP5_deg : ∀ S' : Finset ι, S'.card ≠ 5 → fc P5 S' = 0 := fun S' hS' => by
    have : P5 = multilinChaos S.ai 5 := (funext (multilinChaos_five S.ai)).symm
    rw [this, fc_multilinChaos, if_neg hS']
  have hu0 : fc u ∅ = 0 := by rw [fc_empty]; dsimp [u]; rw [E_sub, S.hc_bal, SectionLaw.Y, E_radSum_eq_zero]; ring
  have hu1 : ∀ i : ι, fc u {i} = 0 := fun i => by
    unfold fc; dsimp [u]
    have hrew : (fun z => (S.c z - S.Y z) * chi {i} z) = fun z => S.c z * chi {i} z - S.Y z * chi {i} z :=
      funext fun z => by ring
    rw [hrew, E_sub]
    have hY1 : E (fun z => S.Y z * chi {i} z) = S.ai i := by
      have h1 : E (fun z => S.Y z * chi {i} z) = fc (radSum S.ai) {i} := rfl
      rw [h1, show radSum S.ai = multilinChaos S.ai 1 from (funext (multilinChaos_one S.ai)).symm,
        fc_multilinChaos]; simp
    have hc1 : E (fun z => S.c z * chi {i} z) = S.ai i := rfl
    linarith
  have hf0 : fc f ∅ = 0 := by
    have : fc f ∅ = fc u ∅ + z3 * fc P3 ∅ + z5 * fc P5 ∅ := by
      simp only [fc_empty]; dsimp [f]; rw [E_add, E_add, E_smul, E_smul]
    rw [this, hu0, hP3_deg ∅ (by simp), hP5_deg ∅ (by simp)]; ring
  have hf1 : ∀ i : ι, fc f {i} = 0 := fun i => by
    have : fc f {i} = fc u {i} + z3 * fc P3 {i} + z5 * fc P5 {i} := by
      unfold fc; dsimp [f]
      have hrew : (fun z => (u z + z3 * P3 z + z5 * P5 z) * chi {i} z) =
          fun z => u z * chi {i} z + z3 * (P3 z * chi {i} z) + z5 * (P5 z * chi {i} z) := funext fun z => by ring
      rw [hrew, E_add, E_add, E_smul, E_smul]
    rw [this, hu1 i, hP3_deg {i} (by simp), hP5_deg {i} (by simp)]; ring
  have hf01 : ∀ U : Finset ι, U.card < 2 → fc f U = 0 := fun U hU => by
    have hcases : U.card = 0 ∨ U.card = 1 := by omega
    rcases hcases with h0 | h1
    · rw [Finset.card_eq_zero.mp h0]; exact hf0
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1; exact hf1 i
  have hY_P3 : E (fun x => S.Y x * P3 x) = 0 :=
    E_mul_eq_zero_of_pure_degree_ne (d₁ := 1) (d₂ := 3) (by omega) hY_deg hP3_deg
  have hY_P5 : E (fun x => S.Y x * P5 x) = 0 :=
    E_mul_eq_zero_of_pure_degree_ne (d₁ := 1) (d₂ := 5) (by omega) hY_deg hP5_deg
  have hP3_P5 : E (fun x => P3 x * P5 x) = 0 :=
    E_mul_eq_zero_of_pure_degree_ne (d₁ := 3) (d₂ := 5) (by omega) hP3_deg hP5_deg
  have hTu : T r u = fun x => S.a r x - r * S.Y x := by
    funext x; dsimp [u]; rw [T_sub]; unfold SectionLaw.a SectionLaw.Y; rw [T_radSum]
  have hTf : T r f = fun x => (S.a r x - r * S.Y x) + (r ^ 3 * z3) * P3 x + (r ^ 5 * z5) * P5 x := by
    funext x; dsimp [f]; rw [T_add, T_add, T_smul, T_smul, hTu, hTP3, hTP5]; ring
  have hspec := E_T_sq_le_r2_mul_inner hr0 hr1 hf01
  rw [hTf] at hspec
  have huP3 : E (fun x => u x * P3 x) = E (fun x => S.c x * S.Y x ^ 3 - S.Y x ^ 4) := by
    have h1 : E (fun x => u x * P3 x) = E (fun x => S.c x * P3 x) := by
      have : (fun x => u x * P3 x) = fun x => S.c x * P3 x - S.Y x * P3 x := funext fun x => by dsimp [u]; ring
      rw [this, E_sub, hY_P3, sub_zero]
    rw [h1]
    have hrew : (fun x => S.c x * P3 x) =
        fun x => S.c x * S.Y x ^ 3 - (3 * S.v) * (S.c x * S.Y x) + 2 * (S.c x * S.Z3 x) := by
      funext x; dsimp [P3]; unfold pureDeg3 SectionLaw.Y SectionLaw.Z3 SectionLaw.v; ring
    rw [hrew, E_add, E_sub, E_smul, E_smul, S.E_c_mul_Y, S.E_c_mul_Z3, E_sub, S.E_Y_pow4]; ring
  have huP5 : E (fun x => u x * P5 x) = E (fun x => S.c x * P5 x) := by
    have : (fun x => u x * P5 x) = fun x => S.c x * P5 x - S.Y x * P5 x := funext fun x => by dsimp [u]; ring
    rw [this, E_sub, hY_P5, sub_zero]
  have hTuP3 : E (fun x => (S.a r x - r * S.Y x) * P3 x) = r ^ 3 * E (fun x => S.c x * S.Y x ^ 3 - S.Y x ^ 4) := by
    have h1 : (fun x => (S.a r x - r * S.Y x) * P3 x) = fun x => T r u x * P3 x :=
      funext fun x => by rw [congrFun hTu x]
    rw [h1, ← E_mul_T, hTP3, ← huP3]
    have : (fun x => u x * (r ^ 3 * P3 x)) = fun x => r ^ 3 * (u x * P3 x) := funext fun x => by ring
    rw [this, E_smul]
  have hTuP5 : E (fun x => (S.a r x - r * S.Y x) * P5 x) = r ^ 5 * E (fun x => S.c x * P5 x) := by
    have h1 : (fun x => (S.a r x - r * S.Y x) * P5 x) = fun x => T r u x * P5 x :=
      funext fun x => by rw [congrFun hTu x]
    rw [h1, ← E_mul_T, hTP5, ← huP5]
    have : (fun x => u x * (r ^ 5 * P5 x)) = fun x => r ^ 5 * (u x * P5 x) := funext fun x => by ring
    rw [this, E_smul]
  have haY : E (fun x => S.a r x * S.Y x) = r * S.v := by
    have h3 := S.eq_h3 r; rw [E_sub, E_smul, S.E_Y_sq] at h3; linarith
  have hTu_sq : E (fun x => (S.a r x - r * S.Y x) ^ 2) = E (fun x => S.a r x ^ 2) - r ^ 2 * S.v := by
    have : (fun x => (S.a r x - r * S.Y x) ^ 2) =
        fun x => S.a r x ^ 2 - (2 * r) * (S.a r x * S.Y x) + r ^ 2 * S.Y x ^ 2 := funext fun x => by ring
    rw [this, E_add, E_sub, E_smul, E_smul, haY, S.E_Y_sq]; ring
  have huTu : E (fun x => u x * (S.a r x - r * S.Y x)) = E (fun x => S.c x * S.a r x) - r * S.v := by
    have : (fun x => u x * (S.a r x - r * S.Y x)) =
        fun x => S.c x * S.a r x - r * (S.c x * S.Y x) - S.a r x * S.Y x + r * S.Y x ^ 2 :=
      funext fun x => by dsimp [u]; ring
    rw [this, E_add, E_sub, E_sub, E_smul, E_smul, S.E_c_mul_Y, haY, S.E_Y_sq]; ring
  have hL : E (fun x => ((S.a r x - r * S.Y x) + r ^ 3 * z3 * P3 x + r ^ 5 * z5 * P5 x) ^ 2) =
      (E (fun x => S.a r x ^ 2) - r ^ 2 * S.v) +
        2 * r ^ 6 * z3 * E (fun x => S.c x * S.Y x ^ 3 - S.Y x ^ 4) +
        2 * r ^ 10 * z5 * E (fun x => S.c x * P5 x) +
        r ^ 6 * z3 ^ 2 * E (fun x => P3 x ^ 2) + r ^ 10 * z5 ^ 2 * E (fun x => P5 x ^ 2) := by
    have hrew : (fun x => ((S.a r x - r * S.Y x) + r ^ 3 * z3 * P3 x + r ^ 5 * z5 * P5 x) ^ 2) =
        fun x => (S.a r x - r * S.Y x) ^ 2 +
          (2 * r ^ 3 * z3) * ((S.a r x - r * S.Y x) * P3 x) +
          (2 * r ^ 5 * z5) * ((S.a r x - r * S.Y x) * P5 x) +
          (2 * r ^ 8 * z3 * z5) * (P3 x * P5 x) +
          (r ^ 6 * z3 ^ 2) * P3 x ^ 2 + (r ^ 10 * z5 ^ 2) * P5 x ^ 2 := funext fun x => by ring
    rw [hrew, E_add, E_add, E_add, E_add, E_add, E_smul, E_smul, E_smul, E_smul, E_smul,
      hTu_sq, hTuP3, hTuP5, hP3_P5]; ring
  have hR : E (fun x => f x * ((S.a r x - r * S.Y x) + r ^ 3 * z3 * P3 x + r ^ 5 * z5 * P5 x)) =
      (E (fun x => S.c x * S.a r x) - r * S.v) +
        2 * r ^ 3 * z3 * E (fun x => S.c x * S.Y x ^ 3 - S.Y x ^ 4) +
        2 * r ^ 5 * z5 * E (fun x => S.c x * P5 x) +
        r ^ 3 * z3 ^ 2 * E (fun x => P3 x ^ 2) + r ^ 5 * z5 ^ 2 * E (fun x => P5 x ^ 2) := by
    have hrew : (fun x => f x * ((S.a r x - r * S.Y x) + r ^ 3 * z3 * P3 x + r ^ 5 * z5 * P5 x)) =
        fun x => u x * (S.a r x - r * S.Y x) +
          (r ^ 3 * z3) * (u x * P3 x) + (r ^ 5 * z5) * (u x * P5 x) +
          z3 * ((S.a r x - r * S.Y x) * P3 x) + z5 * ((S.a r x - r * S.Y x) * P5 x) +
          ((r ^ 5 + r ^ 3) * z3 * z5) * (P3 x * P5 x) +
          (r ^ 3 * z3 ^ 2) * P3 x ^ 2 + (r ^ 5 * z5 ^ 2) * P5 x ^ 2 :=
      funext fun x => by dsimp [f]; ring
    rw [hrew, E_add, E_add, E_add, E_add, E_add, E_add, E_add,
      E_smul, E_smul, E_smul, E_smul, E_smul, E_smul, E_smul,
      huTu, huP3, huP5, hTuP3, hTuP5, hP3_P5]; ring
  rw [hL, hR] at hspec
  rw [E_sub, E_sub, E_smul, E_smul, S.E_Y_sq]
  dsimp [k3, k5]
  linarith

/-- Helper: `E[(pureDeg3 S.ai)²] ≤ E[V_{3,up}]`. -/
lemma E_pureDeg3_le_V3up {V_lo V_hi : ℝ} (h0 : 0 ≤ V_lo) (hlo : V_lo ≤ S.v) (hhi : S.v ≤ V_hi) :
    E (fun x => pureDeg3 S.ai x ^ 2) ≤
      E (fun x => (3 / 4 : ℝ) * (S.Y x ^ 6 - 3 * V_lo * S.Y x ^ 4 +
        2 * secSlope V_lo V_hi 3 * S.Y x ^ 2 + 2 * secInt V_lo V_hi 3)) := by
  rw [E_pureDeg3_sq S.ai]
  have hY4_nn : 0 ≤ E (fun x => S.Y x ^ 4) := QStab.HC.E_nonneg_of fun x => by positivity
  have hsec := pow_le_secant h0 hlo hhi (j := 3) (by omega)
  have hrew : (fun x => (3 / 4 : ℝ) * (S.Y x ^ 6 - 3 * V_lo * S.Y x ^ 4 +
      2 * secSlope V_lo V_hi 3 * S.Y x ^ 2 + 2 * secInt V_lo V_hi 3)) =
      fun x => (3 / 4 : ℝ) * (S.Y x ^ 6 - (3 * V_lo) * S.Y x ^ 4 +
        (2 * secSlope V_lo V_hi 3) * S.Y x ^ 2 + 2 * secInt V_lo V_hi 3) := funext fun x => by ring
  rw [hrew, E_smul, E_add, E_add, E_sub, E_smul, E_smul, E_const, S.E_Y_sq]
  change (3 / 4 : ℝ) * (E (fun x => S.Y x ^ 6) - 3 * S.v * E (fun x => S.Y x ^ 4) + 2 * S.v ^ 3) ≤ _
  nlinarith

/-- Rows 34–37 (coupled `(c, Y³)` spectral energy for `z ∈ {1/8, 1/4, 1/2, 1}`):
`E[a² - r² c a - r²(1 - r) Y² - r⁵(1 - r)(2 z (c Y³ - Y⁴) + z² V_{3,up})] ≤ 0`. -/
theorem row34_37 {r V_lo V_hi z : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (h0 : 0 ≤ V_lo) (hlo : V_lo ≤ S.v) (hhi : S.v ≤ V_hi) :
    let k := r ^ 5 * (1 - r)
    let V3up : (ι → Bool) → ℝ := fun x => (3 / 4 : ℝ) * (S.Y x ^ 6 - 3 * V_lo * S.Y x ^ 4 +
      2 * secSlope V_lo V_hi 3 * S.Y x ^ 2 + 2 * secInt V_lo V_hi 3)
    E (fun x => S.a r x ^ 2 - r ^ 2 * (S.c x * S.a r x) - r ^ 2 * (1 - r) * S.Y x ^ 2 -
      k * (2 * z * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) + z ^ 2 * V3up x)) ≤ 0 := by
  intro k V3up
  have hspec := chaos_spectral_energy S hr0 hr1 z 0
  simp only [mul_zero, zero_mul, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hspec
  have hV3 := E_pureDeg3_le_V3up S h0 hlo hhi
  have hk_nn : 0 ≤ k := mul_nonneg (pow_nonneg hr0 5) (by linarith)
  have hrew : (fun x => S.a r x ^ 2 - r ^ 2 * (S.c x * S.a r x) - r ^ 2 * (1 - r) * S.Y x ^ 2 -
      k * (2 * z * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) + z ^ 2 * V3up x)) =
      fun x => (S.a r x ^ 2 - r ^ 2 * (S.c x * S.a r x) - r ^ 2 * (1 - r) * S.Y x ^ 2) -
        (k * (2 * z)) * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) - (k * z ^ 2) * V3up x := funext fun x => by ring
  rw [hrew, E_sub, E_sub, E_smul, E_smul]
  have hV3_m : k * z ^ 2 * E (fun x => pureDeg3 S.ai x ^ 2) ≤ k * z ^ 2 * E V3up :=
    mul_le_mul_of_nonneg_left hV3 (mul_nonneg hk_nn (sq_nonneg _))
  dsimp [k] at hV3_m ⊢
  linarith

/-! ## Part 6: Rows 40–49 (Ten Forward Indicator Hypercontractive Rows) -/

/-- Rows 40, 42, 44, 46, 48 (`k ∈ {2, 3, 4, 6, 8}`): forward indicator HC on `(u₁^k + u₂^k)/2`
linearized against `β ∈ [B_lo, B_hi]` with any valid endpoint upper enclosures
`((1 - B_lo)/2)^e ≤ u_lo` and `((1 - B_hi)/2)^e ≤ u_hi` (`e = k / (1 + (k - 1) r₀²)`). -/
theorem row_hc_u {k : ℕ} (hk : 2 ≤ k) {r r₀ B_lo B_hi u_lo u_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB1 : B_hi ≤ 1)
    (hu_lo : ((1 - B_lo) / 2) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_lo)
    (hu_hi : ((1 - B_hi) / 2) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_hi) :
    let m := if B_lo = B_hi then (0 : ℝ) else (u_hi - u_lo) / (B_hi - B_lo)
    let z := if B_lo = B_hi then u_lo else u_lo - m * B_lo
    E (fun x => (S.u1 r x ^ k + S.u2 r x ^ k) / 2 - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := (k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hr₀_sq_le : r₀ ^ 2 ≤ 1 := by nlinarith
  have he1 : 1 ≤ e := by
    dsimp [e]; rw [one_le_div (by nlinarith [sq_nonneg r₀])]; nlinarith [sq_nonneg r₀]
  have h1 : E (fun x => S.u1 r x ^ k) ≤ ((1 - S.β) / 2) ^ e := by
    have heq : (fun x => S.u1 r x ^ k) = fun x => T r S.indU1 x ^ k := funext fun x => by rw [S.u1_eq_T]
    rw [heq, ← S.E_indU1]
    exact forward_hc_indicator hk hr0 hrr₀ hr₀1 S.indU1_vals
  have h2 : E (fun x => S.u2 r x ^ k) ≤ ((1 - S.β) / 2) ^ e := by
    have heq : (fun x => S.u2 r x ^ k) = fun x => T r S.indU2 x ^ k := funext fun x => by rw [S.u2_eq_T]
    rw [heq, ← S.E_indU2]
    exact forward_hc_indicator hk hr0 hrr₀ hr₀1 S.indU2_vals
  have havg : E (fun x => (S.u1 r x ^ k + S.u2 r x ^ k) / 2) ≤ ((1 - S.β) / 2) ^ e := by
    rw [← QStab.HC.E_half_add]; linarith
  have hsec := rpow_le_upper_secant (e := e) (μ_lo := (1 - B_hi) / 2) (μ_hi := (1 - B_lo) / 2)
    (μ := (1 - S.β) / 2) (u_lo := u_hi) (u_hi := u_lo)
    he1 (by linarith) (by linarith) (by linarith) hu_hi hu_lo
  rw [E_sub, E_smul]
  change E (fun x => (S.u1 r x ^ k + S.u2 r x ^ k) / 2) - m * S.β ≤ z
  by_cases heq : B_lo = B_hi
  · have hβeq : S.β = B_lo := by linarith
    have hle : ((1 - S.β) / 2) ^ e ≤ u_lo := by rw [hβeq]; exact hu_lo
    dsimp [m, z]; rw [if_pos heq, if_pos heq]; linarith
  · have hμne : (1 - B_hi) / 2 ≠ (1 - B_lo) / 2 := fun h => heq (by linarith)
    rw [if_neg hμne] at hsec
    dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : u_hi + (u_lo - u_hi) / ((1 - B_lo) / 2 - (1 - B_hi) / 2) * ((1 - S.β) / 2 - (1 - B_hi) / 2) =
        (u_hi - u_lo) / (B_hi - B_lo) * S.β + (u_lo - (u_hi - u_lo) / (B_hi - B_lo) * B_lo) := by
      have hne : B_hi - B_lo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have hne2 : (1 - B_lo) / 2 - (1 - B_hi) / 2 = (B_hi - B_lo) / 2 := by ring
      rw [hne2]; field_simp [hne]; ring
    linarith

/-- Rows 41, 43, 45, 47, 49 (`k ∈ {2, 3, 4, 6, 8}`): forward indicator HC on `b^k`
linearized against `β ∈ [B_lo, B_hi]`. -/
theorem row_hc_b {k : ℕ} (hk : 2 ≤ k) {r r₀ B_lo B_hi u_lo u_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hu_lo : B_lo ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_lo)
    (hu_hi : B_hi ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_hi) :
    let m := if B_lo = B_hi then (0 : ℝ) else (u_hi - u_lo) / (B_hi - B_lo)
    let z := if B_lo = B_hi then u_lo else u_lo - m * B_lo
    E (fun x => S.b r x ^ k - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := (k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hr₀_sq_le : r₀ ^ 2 ≤ 1 := by nlinarith
  have he1 : 1 ≤ e := by
    dsimp [e]; rw [one_le_div (by nlinarith [sq_nonneg r₀])]; nlinarith [sq_nonneg r₀]
  have hb : E (fun x => S.b r x ^ k) ≤ S.β ^ e := by
    unfold SectionLaw.b SectionLaw.β
    exact forward_hc_indicator hk hr0 hrr₀ hr₀1 S.hd_vals
  have hsec := rpow_le_upper_secant (e := e) he1 hB0 hBlo hBhi hu_lo hu_hi
  rw [E_sub, E_smul]
  change E (fun x => S.b r x ^ k) - m * S.β ≤ z
  by_cases heq : B_lo = B_hi
  · rw [if_pos heq] at hsec; dsimp [m, z]; rw [if_pos heq, if_pos heq]; linarith
  · rw [if_neg heq] at hsec; dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : u_lo + (u_hi - u_lo) / (B_hi - B_lo) * (S.β - B_lo) =
        (u_hi - u_lo) / (B_hi - B_lo) * S.β + (u_lo - (u_hi - u_lo) / (B_hi - B_lo) * B_lo) := by ring
    linarith

/-! ## Part 7: Rows 50–57 (Degree-5/4 Conditional Regressions & Lower Rademacher Moments) -/

/-- Helper Cauchy–Schwarz bounds used in Rows 50–53, 58–66, and the 12 moment enclosures. -/
lemma abs_E_c_Y_cube_le : |E (fun x => S.c x * S.Y x ^ 3)| ≤ Real.sqrt (3 * S.v ^ 3) := by
  have h1 : |E (fun x => S.c x * S.Y x ^ 3)| ≤ E (fun x => |S.Y x| * S.Y x ^ 2) := by
    calc |E (fun x => S.c x * S.Y x ^ 3)|
        ≤ E (fun x => |S.c x * S.Y x ^ 3|) := by
          rw [abs_le]; constructor
          · have h := E_mono (f := fun x => -|S.c x * S.Y x ^ 3|) (g := fun x => S.c x * S.Y x ^ 3)
              (fun x => neg_abs_le _)
            rw [E_neg] at h; linarith
          · exact E_mono fun x => le_abs_self _
      _ ≤ E (fun x => |S.Y x| * S.Y x ^ 2) := by
          apply E_mono; intro x
          have hc1 : |S.c x| ≤ 1 := by rcases S.hc_vals x with h | h | h <;> rw [h] <;> norm_num
          have hy3 : |S.Y x ^ 3| = |S.Y x| * S.Y x ^ 2 := by
            rw [abs_pow, show |S.Y x| ^ 3 = |S.Y x| * |S.Y x| ^ 2 by ring, sq_abs]
          rw [abs_mul, hy3]
          exact mul_le_of_le_one_left (by positivity) hc1
  have hcs := QStab.HC.E_mul_sq_le (fun x => |S.Y x|) (fun x => S.Y x ^ 2)
  have hsq1 : E (fun x => |S.Y x| ^ 2) = S.v := by simp_rw [sq_abs]; exact S.E_Y_sq
  have hsq2 : E (fun x => (S.Y x ^ 2) ^ 2) ≤ 3 * S.v ^ 2 := by
    have : (fun x => (S.Y x ^ 2) ^ 2) = fun x => S.Y x ^ 4 := funext fun x => by ring
    rw [this]; exact E_Y_pow4_le S
  have hsq : E (fun x => |S.Y x| * S.Y x ^ 2) ^ 2 ≤ (Real.sqrt (3 * S.v ^ 3)) ^ 2 := by
    rw [Real.sq_sqrt (by have := S.v_nonneg; positivity)]
    calc E (fun x => |S.Y x| * S.Y x ^ 2) ^ 2
        ≤ E (fun x => |S.Y x| ^ 2) * E (fun x => (S.Y x ^ 2) ^ 2) := hcs
      _ ≤ S.v * (3 * S.v ^ 2) := by rw [hsq1]; exact mul_le_mul_of_nonneg_left hsq2 S.v_nonneg
      _ = 3 * S.v ^ 3 := by ring
  have hle : E (fun x => |S.Y x| * S.Y x ^ 2) ≤ Real.sqrt (3 * S.v ^ 3) :=
    le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  exact le_trans h1 hle

lemma E_d_Y_sq_le : E (fun x => S.d x * S.Y x ^ 2) ≤ S.v * min 1 (Real.sqrt (3 * S.β)) := by
  have h1 : E (fun x => S.d x * S.Y x ^ 2) ≤ S.v := by
    rw [← S.E_Y_sq]; apply E_mono; intro x
    have hd1 : S.d x ≤ 1 := by rcases S.hd_vals x with h | h <;> linarith
    exact mul_le_of_le_one_left (sq_nonneg _) hd1
  have h2 : E (fun x => S.d x * S.Y x ^ 2) ≤ S.v * Real.sqrt (3 * S.β) := by
    have hcs := QStab.HC.E_mul_sq_le S.d (fun x => S.Y x ^ 2)
    have hd2 : E (fun x => S.d x ^ 2) = S.β := by
      have : (fun x => S.d x ^ 2) = S.d := funext fun x => by rcases S.hd_vals x with h | h <;> simp [h]
      rw [this]; rfl
    have hy4 : E (fun x => (S.Y x ^ 2) ^ 2) ≤ 3 * S.v ^ 2 := by
      have : (fun x => (S.Y x ^ 2) ^ 2) = fun x => S.Y x ^ 4 := funext fun x => by ring
      rw [this]; exact E_Y_pow4_le S
    have hsq : E (fun x => S.d x * S.Y x ^ 2) ^ 2 ≤ (S.v * Real.sqrt (3 * S.β)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [S.β_nonneg])]
      calc E (fun x => S.d x * S.Y x ^ 2) ^ 2
          ≤ E (fun x => S.d x ^ 2) * E (fun x => (S.Y x ^ 2) ^ 2) := hcs
        _ ≤ S.β * (3 * S.v ^ 2) := by rw [hd2]; exact mul_le_mul_of_nonneg_left hy4 S.β_nonneg
        _ = S.v ^ 2 * (3 * S.β) := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg S.v_nonneg (Real.sqrt_nonneg _))
  rw [mul_min_of_nonneg _ _ S.v_nonneg, mul_one]
  exact le_min h1 h2

/-- Box error bound for `q_a` and `C_5` (`e_a`). -/
lemma error_ea_bound {B_hi V_lo V_hi cap3 : ℝ}
    (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcap3 : Real.sqrt (3 * V_hi ^ 3) ≤ cap3) :
    let Vm := (V_lo + V_hi) / 2
    let dv := (V_hi - V_lo) / 2
    let ea := 20 * B_hi ^ 2 * cap3 + dv * (10 * cap3 + (15 / 2 : ℝ) * V_hi ^ 2)
    |10 * (S.v - Vm) * E (fun z => S.c z * S.Y z ^ 3) -
      (5 / 2 : ℝ) * (S.v - Vm) * E (fun z => S.Y z ^ 4) -
      20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z)| ≤ ea := by
  intro Vm dv ea
  have hdv : |S.v - Vm| ≤ dv := abs_le.mpr ⟨by dsimp [Vm, dv]; linarith, by dsimp [Vm, dv]; linarith⟩
  have hcap_s : Real.sqrt (3 * S.v ^ 3) ≤ cap3 :=
    le_trans (Real.sqrt_le_sqrt (by have := S.v_nonneg; nlinarith [pow_le_pow_left₀ S.v_nonneg hVhi 3])) hcap3
  have hcY3 : |E (fun z => S.c z * S.Y z ^ 3)| ≤ cap3 := le_trans (abs_E_c_Y_cube_le S) hcap_s
  have hY4 : |E (fun z => S.Y z ^ 4)| ≤ 3 * V_hi ^ 2 := by
    rw [abs_of_nonneg (QStab.HC.E_nonneg_of fun z => by positivity)]
    exact le_trans (E_Y_pow4_le S) (by nlinarith [S.v_nonneg])
  have hcYZ3 : |E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z)| ≤ B_hi ^ 2 * cap3 := by
    have h1 := S.abs_E_c_Y_sq_Z3_le
    have hβ2 : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
    exact le_trans h1 (mul_le_mul hβ2 hcap_s (Real.sqrt_nonneg _) (sq_nonneg _))
  have ht1 : |10 * (S.v - Vm) * E (fun z => S.c z * S.Y z ^ 3)| ≤ 10 * dv * cap3 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    have hdv_nn : 0 ≤ dv := by dsimp [dv]; linarith
    have hcap_nn : 0 ≤ cap3 := le_trans (Real.sqrt_nonneg _) hcap_s
    nlinarith [mul_le_mul hdv hcY3 (abs_nonneg _) hdv_nn]
  have ht2 : |(5 / 2 : ℝ) * (S.v - Vm) * E (fun z => S.Y z ^ 4)| ≤ (15 / 2 : ℝ) * dv * V_hi ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2)]
    have hdv_nn : 0 ≤ dv := by dsimp [dv]; linarith
    have hm := mul_le_mul hdv hY4 (abs_nonneg _) hdv_nn
    linarith
  have ht3 : |20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z)| ≤ 20 * B_hi ^ 2 * cap3 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 20)]; linarith
  have htri1 := abs_sub
    (10 * (S.v - Vm) * E (fun z => S.c z * S.Y z ^ 3) - (5 / 2 : ℝ) * (S.v - Vm) * E (fun z => S.Y z ^ 4))
    (20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z))
  have htri2 := abs_sub
    (10 * (S.v - Vm) * E (fun z => S.c z * S.Y z ^ 3))
    ((5 / 2 : ℝ) * (S.v - Vm) * E (fun z => S.Y z ^ 4))
  dsimp [ea]; linarith

/-- Rows 50–51 (degree-5 conditional regressions on `q_a`). -/
theorem row50_51 {r B_hi V_lo V_hi cap3 : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hBhi : S.β ≤ B_hi)
    (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcap3 : Real.sqrt (3 * V_hi ^ 3) ≤ cap3) :
    let Vm := (V_lo + V_hi) / 2
    let dv := (V_hi - V_lo) / 2
    let ea := 20 * B_hi ^ 2 * cap3 + dv * (10 * cap3 + (15 / 2 : ℝ) * V_hi ^ 2)
    let k := r ^ 3 * (1 - r ^ 2)
    let qa : (ι → Bool) → ℝ := fun z =>
      (S.a r z - r ^ 5 * S.c z) * S.Y z ^ 5 - 10 * k * Vm * S.c z * S.Y z ^ 3 +
        (5 / 2 : ℝ) * k * Vm * S.Y z ^ 4 - (1 / 2 : ℝ) * r * (1 - r ^ 2) * (2 - 3 * r ^ 2) * S.Y z ^ 6
    (1 / 15 : ℝ) * E (fun z => qa z - 15 * k * secSlope V_lo V_hi 3 * S.Y z ^ 2) ≤
      k * (secInt V_lo V_hi 3 + (1 / 15 : ℝ) * ea) ∧
    (1 / 15 : ℝ) * E (fun z => -qa z + 45 * k * Vm ^ 2 * S.Y z ^ 2) ≤
      k * (2 * Vm ^ 3 + (1 / 15 : ℝ) * ea) := by
  intro Vm dv ea k qa
  have hqa := S.E_qa r Vm
  have hea := error_ea_bound S hBhi hVlo hVhi hcap3
  have hk_nn : 0 ≤ k := mul_nonneg (pow_nonneg hr0 3) (by nlinarith)
  have hsec := pow_le_secant hV0 hVlo hVhi (j := 3) (by omega)
  have htan : 3 * Vm ^ 2 * S.v - 2 * Vm ^ 3 ≤ S.v ^ 3 := by
    have h := tangent_pow_le (Vm := Vm) (v := S.v) (by dsimp [Vm]; linarith) S.v_nonneg 3 (by omega)
    norm_num at h; linarith
  have habs := abs_le.mp hea
  constructor
  · rw [E_sub, E_smul, S.E_Y_sq, hqa]
    have h1 : 15 * k * S.v ^ 3 ≤ 15 * k * (secSlope V_lo V_hi 3 * S.v + secInt V_lo V_hi 3) :=
      mul_le_mul_of_nonneg_left hsec (by linarith)
    have h2 : k * (10 * (S.v - Vm) * E (fun z => S.c z * S.Y z ^ 3) -
        (5 / 2 : ℝ) * (S.v - Vm) * E (fun z => S.Y z ^ 4) -
        20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z)) ≤ k * ea :=
      mul_le_mul_of_nonneg_left habs.2 hk_nn
    linarith
  · rw [E_add, E_neg, E_smul, S.E_Y_sq, hqa]
    have h1 : 15 * k * (3 * Vm ^ 2 * S.v - 2 * Vm ^ 3) ≤ 15 * k * S.v ^ 3 :=
      mul_le_mul_of_nonneg_left htan (by linarith)
    have h2 : -(k * ea) ≤ k * (10 * (S.v - Vm) * E (fun z => S.c z * S.Y z ^ 3) -
        (5 / 2 : ℝ) * (S.v - Vm) * E (fun z => S.Y z ^ 4) -
        20 * E (fun z => S.c z * S.Y z ^ 2 * S.Z3 z)) := by
      have hmul := mul_le_mul_of_nonneg_left habs.1 hk_nn
      dsimp only [Vm, dv, ea] at hmul ⊢
      linarith
    linarith

/-- Rows 52–53 (degree-4 conditional regressions on `q_b`). -/
theorem row52_53 {r B_lo B_hi V_lo V_hi d2cap : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hd2cap : V_hi * min 1 (Real.sqrt (3 * B_hi)) ≤ d2cap) :
    let Bm := (B_lo + B_hi) / 2
    let Vm := (V_lo + V_hi) / 2
    let db := (B_hi - B_lo) / 2
    let dv := (V_hi - V_lo) / 2
    let eb := 8 * B_hi ^ 2 * d2cap + 6 * dv * d2cap
    let ebeta := 3 * db * V_hi ^ 2
    let k2 := r ^ 2 * (1 - r ^ 2)
    let hs := (1 - r ^ 2) * (1 - 3 * r ^ 2)
    let ha := (1 - r ^ 2) * (1 + 3 * r ^ 2)
    let qb : (ι → Bool) → ℝ := fun z =>
      (S.b r z - r ^ 4 * S.d z) * S.Y z ^ 4 - 6 * k2 * Vm * S.d z * S.Y z ^ 2 - Bm * hs * S.Y z ^ 4
    (1 / 3 : ℝ) * E (fun z => qb z - 6 * k2 * B_hi * secSlope V_lo V_hi 2 * S.Y z ^ 2) ≤
      (1 / 3 : ℝ) * (6 * k2 * B_hi * secInt V_lo V_hi 2 + k2 * eb + ha * ebeta) ∧
    (1 / 3 : ℝ) * E (fun z => -qb z + 12 * k2 * B_lo * Vm * S.Y z ^ 2) ≤
      (1 / 3 : ℝ) * (6 * k2 * B_lo * Vm ^ 2 + k2 * eb + ha * ebeta) := by
  intro Bm Vm db dv eb ebeta k2 hs ha qb
  have hqb := S.E_qb r Bm Vm
  have hk2_nn : 0 ≤ k2 := mul_nonneg (sq_nonneg r) (by nlinarith)
  have hhs_le : |hs| ≤ ha := abs_le.mpr ⟨by dsimp [hs, ha]; nlinarith [sq_nonneg r], by dsimp [hs, ha]; nlinarith [sq_nonneg r]⟩
  have hdb : |S.β - Bm| ≤ db := abs_le.mpr ⟨by dsimp [Bm, db]; linarith, by dsimp [Bm, db]; linarith⟩
  have hdv : |S.v - Vm| ≤ dv := abs_le.mpr ⟨by dsimp [Vm, dv]; linarith, by dsimp [Vm, dv]; linarith⟩
  have hd2_s : S.v * min 1 (Real.sqrt (3 * S.β)) ≤ d2cap := by
    have hmin : min (1 : ℝ) (Real.sqrt (3 * S.β)) ≤ min 1 (Real.sqrt (3 * B_hi)) :=
      min_le_min (le_refl 1) (Real.sqrt_le_sqrt (by linarith))
    have hmin_nn : 0 ≤ min (1 : ℝ) (Real.sqrt (3 * S.β)) := le_min (by norm_num) (Real.sqrt_nonneg _)
    exact le_trans (mul_le_mul hVhi hmin hmin_nn (by linarith)) hd2cap
  have hd2_nn : 0 ≤ d2cap := le_trans (mul_nonneg S.v_nonneg (le_min (by norm_num) (Real.sqrt_nonneg _))) hd2_s
  have hEdY2 : |E (fun z => S.d z * S.Y z ^ 2)| ≤ d2cap := by
    rw [abs_of_nonneg (QStab.HC.E_nonneg_of fun z => mul_nonneg (by rcases S.hd_vals z with h | h <;> linarith) (sq_nonneg _))]
    exact le_trans (E_d_Y_sq_le S) hd2_s
  have hEdYZ3 : |E (fun z => S.d z * S.Y z * S.Z3 z)| ≤ B_hi ^ 2 * d2cap :=
    le_trans S.abs_E_d_Y_Z3_le (mul_le_mul (by nlinarith [S.β_nonneg]) hd2_s
      (mul_nonneg S.v_nonneg (le_min (by norm_num) (Real.sqrt_nonneg _))) (sq_nonneg _))
  have hY4 : |E (fun z => S.Y z ^ 4)| ≤ 3 * V_hi ^ 2 := by
    rw [abs_of_nonneg (QStab.HC.E_nonneg_of fun z => by positivity)]
    exact le_trans (E_Y_pow4_le S) (by nlinarith [S.v_nonneg])
  have herr_b : |6 * (S.v - Vm) * E (fun z => S.d z * S.Y z ^ 2) - 8 * E (fun z => S.d z * S.Y z * S.Z3 z)| ≤ eb := by
    have ht1 : |6 * (S.v - Vm) * E (fun z => S.d z * S.Y z ^ 2)| ≤ 6 * dv * d2cap := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have hdv_nn : 0 ≤ dv := by dsimp [dv]; linarith
      nlinarith [mul_le_mul hdv hEdY2 (abs_nonneg _) hdv_nn]
    have ht2 : |8 * E (fun z => S.d z * S.Y z * S.Z3 z)| ≤ 8 * B_hi ^ 2 * d2cap := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
    have htri := abs_sub (6 * (S.v - Vm) * E (fun z => S.d z * S.Y z ^ 2)) (8 * E (fun z => S.d z * S.Y z * S.Z3 z))
    dsimp [eb]; linarith
  have herr_β : |hs * (S.β - Bm) * E (fun z => S.Y z ^ 4)| ≤ ha * ebeta := by
    rw [abs_mul, abs_mul]
    have hdb_nn : 0 ≤ db := by dsimp [db]; linarith
    have ha_nn : 0 ≤ ha := mul_nonneg (by nlinarith) (by positivity)
    have h1 := mul_le_mul hhs_le hdb (abs_nonneg _) ha_nn
    have h2 := mul_le_mul h1 hY4 (abs_nonneg _) (mul_nonneg ha_nn hdb_nn)
    dsimp [ebeta]; linarith
  have hsec2 := pow_le_secant hV0 hVlo hVhi (j := 2) (by omega)
  have htan2 : 2 * Vm * S.v - Vm ^ 2 ≤ S.v ^ 2 := by nlinarith [sq_nonneg (S.v - Vm)]
  have hb_abs := abs_le.mp herr_b
  have hβ_abs := abs_le.mp herr_β
  constructor
  · rw [E_sub, E_smul, S.E_Y_sq, hqb]
    have hBhi_nn : 0 ≤ B_hi := le_trans hB0 (le_trans hBlo hBhi)
    have hβv2 : S.β * S.v ^ 2 ≤ B_hi * (secSlope V_lo V_hi 2 * S.v + secInt V_lo V_hi 2) :=
      le_trans (mul_le_mul_of_nonneg_right hBhi (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hsec2 hBhi_nn)
    have hk_main : 6 * k2 * (S.β * S.v ^ 2) ≤
        6 * k2 * (B_hi * (secSlope V_lo V_hi 2 * S.v + secInt V_lo V_hi 2)) :=
      mul_le_mul_of_nonneg_left hβv2 (by linarith)
    have hk_err : k2 * (6 * (S.v - Vm) * E (fun z => S.d z * S.Y z ^ 2) -
        8 * E (fun z => S.d z * S.Y z * S.Z3 z)) ≤ k2 * eb :=
      mul_le_mul_of_nonneg_left hb_abs.2 hk2_nn
    linarith [hβ_abs.2]
  · rw [E_add, E_neg, E_smul, S.E_Y_sq, hqb]
    have hβv2 : B_lo * (2 * Vm * S.v - Vm ^ 2) ≤ S.β * S.v ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left htan2 hB0)
        (mul_le_mul_of_nonneg_right hBlo (sq_nonneg _))
    have hk_main : 6 * k2 * (B_lo * (2 * Vm * S.v - Vm ^ 2)) ≤ 6 * k2 * (S.β * S.v ^ 2) :=
      mul_le_mul_of_nonneg_left hβv2 (by linarith)
    have hk_err : -(k2 * eb) ≤ k2 * (6 * (S.v - Vm) * E (fun z => S.d z * S.Y z ^ 2) -
        8 * E (fun z => S.d z * S.Y z * S.Z3 z)) := by
      have := mul_le_mul_of_nonneg_left hb_abs.1 hk2_nn; linarith
    linarith [hβ_abs.1]

/-- Row 54 (`j = 3`, sharpened `c_3 = 2` via `E[Y⁶] = 15 v³ - 30 v s₂ + 16 s₃`). -/
theorem row54 {B_hi V_lo V_hi : ℝ}
    (hBhi : S.β ≤ B_hi) (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi) :
    let Vm := (V_lo + V_hi) / 2
    E (fun z => -S.Y z ^ 6 / dfactOdd 3 + (3 * Vm ^ 2 - 2 * B_hi ^ 2 * secSlope V_lo V_hi 2) * S.Y z ^ 2) ≤
      2 * Vm ^ 3 + 2 * B_hi ^ 2 * secInt V_lo V_hi 2 := by
  intro Vm
  have hdf : dfactOdd 3 = 15 := by unfold dfactOdd; norm_num [Nat.doubleFactorial]
  rw [hdf]
  have hrew : (fun z => -S.Y z ^ 6 / (15 : ℝ) + (3 * Vm ^ 2 - 2 * B_hi ^ 2 * secSlope V_lo V_hi 2) * S.Y z ^ 2) =
      fun z => (-(1 / 15 : ℝ)) * S.Y z ^ 6 + (3 * Vm ^ 2 - 2 * B_hi ^ 2 * secSlope V_lo V_hi 2) * S.Y z ^ 2 :=
    funext fun z => by ring
  rw [hrew, E_add, E_smul, E_smul, S.E_Y_pow6, S.E_Y_sq]
  have hs2 : S.s2 ≤ B_hi ^ 2 * S.v :=
    le_trans S.s2_le (mul_le_mul_of_nonneg_right (by nlinarith [S.β_nonneg]) S.v_nonneg)
  have htan3 : 3 * Vm ^ 2 * S.v - 2 * Vm ^ 3 ≤ S.v ^ 3 := by
    have h := tangent_pow_le (Vm := Vm) (v := S.v) (by dsimp [Vm]; linarith) S.v_nonneg 3 (by omega)
    norm_num at h; linarith
  have hsec2 := pow_le_secant hV0 hVlo hVhi (j := 2) (by omega)
  nlinarith [S.s3_nonneg, S.v_nonneg, sq_nonneg B_hi]

/-- Rows 55–57 (`j ∈ {4, 5, 6}`, general lower Rademacher moment with `c_j = C(j, 2)`):
`E[-Y^{2j} / (2j - 1)!! + (j V_m^{j-1} - C(j, 2) B_hi² secSlope(j - 1)) Y²]
  ≤ (j - 1) V_m^j + C(j, 2) B_hi² secInt(j - 1)`. -/
theorem row55_57 {B_hi V_lo V_hi : ℝ}
    (hBhi : S.β ≤ B_hi) (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    {j : ℕ} (hj : 2 ≤ j) :
    let Vm := (V_lo + V_hi) / 2
    let cj : ℝ := (j.choose 2 : ℝ)
    E (fun z => -S.Y z ^ (2 * j) / dfactOdd j +
      ((j : ℝ) * Vm ^ (j - 1) - cj * B_hi ^ 2 * secSlope V_lo V_hi (j - 1)) * S.Y z ^ 2) ≤
      ((j : ℝ) - 1) * Vm ^ j + cj * B_hi ^ 2 * secInt V_lo V_hi (j - 1) := by
  intro Vm cj
  have hdf_pos : 0 < dfactOdd j := by unfold dfactOdd; exact Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hlow := E_radSum_pow_ge_lower S.ai (B := B_hi)
    (fun i => le_trans (S.hc_fc_le i) hBhi) hj
  have hrew : (fun z => -S.Y z ^ (2 * j) / dfactOdd j +
      ((j : ℝ) * Vm ^ (j - 1) - cj * B_hi ^ 2 * secSlope V_lo V_hi (j - 1)) * S.Y z ^ 2) =
      fun z => (-(1 / dfactOdd j)) * S.Y z ^ (2 * j) +
        ((j : ℝ) * Vm ^ (j - 1) - cj * B_hi ^ 2 * secSlope V_lo V_hi (j - 1)) * S.Y z ^ 2 :=
    funext fun z => by ring
  rw [hrew, E_add, E_smul, E_smul, S.E_Y_sq]
  have hdiv : S.v ^ j - cj * B_hi ^ 2 * S.v ^ (j - 1) ≤ (1 / dfactOdd j) * E (fun z => S.Y z ^ (2 * j)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hdf_pos]
    unfold dfactOdd SectionLaw.v SectionLaw.Y; dsimp [cj]
    linarith
  have htan := tangent_pow_le (Vm := Vm) (v := S.v) (by dsimp [Vm]; linarith) S.v_nonneg j (by omega)
  have hsec := pow_le_secant hV0 hVlo hVhi (j := j - 1) (by omega)
  have hcj_nn : 0 ≤ cj * B_hi ^ 2 := by dsimp [cj]; positivity
  nlinarith

/-! ## Part 8: Rows 58–66 (Nine Combined Degree-3 / Degree-5 Chaos Calibrations) -/

/-- Rows 58–66 (`(z₃, z₅) ∈ {1/8, 1/4, 1/2} × {-1/32, -1/16, -1/8}`):
for any `z3 : ℝ` and any `z5 ≤ 0`,
`E[a² - r² c a - r²(1 - r) Y² - k₃ (2 z₃ (c Y³ - Y⁴) + z₃² V_{3,up}) - k₅ (2 z₅ C_{5,lo} + z₅² V_{5,up})] ≤ 0`. -/
theorem row58_66 {r B_hi V_lo V_hi cap3 z3 z5 : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hz5 : z5 ≤ 0)
    (hBhi : S.β ≤ B_hi) (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hcap3 : Real.sqrt (3 * V_hi ^ 3) ≤ cap3) :
    let Vm := (V_lo + V_hi) / 2
    let dv := (V_hi - V_lo) / 2
    let ea := 20 * B_hi ^ 2 * cap3 + dv * (10 * cap3 + (15 / 2 : ℝ) * V_hi ^ 2)
    let k3 := r ^ 5 * (1 - r)
    let k5 := r ^ 7 * (1 - r ^ 3)
    let V3up : (ι → Bool) → ℝ := fun x => (3 / 4 : ℝ) * (S.Y x ^ 6 - 3 * V_lo * S.Y x ^ 4 +
      2 * secSlope V_lo V_hi 3 * S.Y x ^ 2 + 2 * secInt V_lo V_hi 3)
    let V5up : (ι → Bool) → ℝ := fun x => 120 * (secSlope V_lo V_hi 5 * S.Y x ^ 2 + secInt V_lo V_hi 5)
    let C5lo : (ι → Bool) → ℝ := fun x =>
      S.c x * S.Y x ^ 5 - 10 * Vm * S.c x * S.Y x ^ 3 + (5 / 2 : ℝ) * Vm * S.Y x ^ 4 +
      (3 / 2 : ℝ) * S.Y x ^ 6 - 15 * (secSlope V_lo V_hi 3 * S.Y x ^ 2 + secInt V_lo V_hi 3) - ea
    E (fun x => (S.a r x ^ 2 - r ^ 2 * (S.c x * S.a r x) - r ^ 2 * (1 - r) * S.Y x ^ 2) -
      k3 * (2 * z3 * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) + z3 ^ 2 * V3up x) -
      k5 * (2 * z5 * C5lo x + z5 ^ 2 * V5up x)) ≤ 0 := by
  intro Vm dv ea k3 k5 V3up V5up C5lo
  have hspec := chaos_spectral_energy S hr0 hr1 z3 z5
  have hV3 := E_pureDeg3_le_V3up S hV0 hVlo hVhi
  have hV5 : E (fun x => pureDeg5 S.ai x ^ 2) ≤ E V5up := by
    have h1 := E_pureDeg5_sq_le S.ai
    have hsec5 := pow_le_secant hV0 hVlo hVhi (j := 5) (by omega)
    dsimp [V5up]
    rw [E_smul, E_add, E_smul, E_const, S.E_Y_sq]
    change E (fun x => pureDeg5 S.ai x ^ 2) ≤ _
    unfold SectionLaw.v at hsec5 ⊢
    linarith
  have hC5_le : E C5lo ≤ E (fun x => S.c x * pureDeg5 S.ai x) := by
    rw [S.E_C5]
    have hrew : C5lo = fun x =>
        S.c x * S.Y x ^ 5 - (10 * Vm) * (S.c x * S.Y x ^ 3) + (5 / 2 : ℝ) * Vm * S.Y x ^ 4 +
        (3 / 2 : ℝ) * S.Y x ^ 6 - (15 * secSlope V_lo V_hi 3) * S.Y x ^ 2 -
        (15 * secInt V_lo V_hi 3 + ea) := funext fun x => by dsimp [C5lo]; ring
    rw [hrew, E_sub, E_sub, E_add, E_add, E_sub, E_smul, E_smul, E_smul, E_smul, E_const, S.E_Y_sq]
    have hea := (abs_le.mp (error_ea_bound S hBhi hVlo hVhi hcap3)).2
    have hsec3 := pow_le_secant hV0 hVlo hVhi (j := 3) (by omega)
    dsimp only [Vm, dv, ea] at hea ⊢
    linarith
  have hk3_nn : 0 ≤ k3 := mul_nonneg (pow_nonneg hr0 5) (by linarith)
  have hk5_nn : 0 ≤ k5 := mul_nonneg (pow_nonneg hr0 7) (by nlinarith [pow_le_one₀ hr0 hr1 (n := 3)])
  have hrew : (fun x => (S.a r x ^ 2 - r ^ 2 * (S.c x * S.a r x) - r ^ 2 * (1 - r) * S.Y x ^ 2) -
      k3 * (2 * z3 * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) + z3 ^ 2 * V3up x) -
      k5 * (2 * z5 * C5lo x + z5 ^ 2 * V5up x)) =
      fun x => (S.a r x ^ 2 - r ^ 2 * (S.c x * S.a r x) - r ^ 2 * (1 - r) * S.Y x ^ 2) -
        (k3 * (2 * z3)) * (S.c x * S.Y x ^ 3 - S.Y x ^ 4) - (k3 * z3 ^ 2) * V3up x -
        (k5 * (2 * z5)) * C5lo x - (k5 * z5 ^ 2) * V5up x := funext fun x => by ring
  rw [hrew, E_sub, E_sub, E_sub, E_sub,
    E_smul (k3 * (2 * z3)), E_smul (k3 * z3 ^ 2), E_smul (k5 * (2 * z5)), E_smul (k5 * z5 ^ 2)]
  have hneg_c5 : k5 * (2 * z5) * E (fun x => S.c x * pureDeg5 S.ai x) ≤ k5 * (2 * z5) * E C5lo :=
    mul_le_mul_of_nonpos_left hC5_le (by nlinarith)
  have hV3_m : k3 * z3 ^ 2 * E (fun x => pureDeg3 S.ai x ^ 2) ≤ k3 * z3 ^ 2 * E V3up :=
    mul_le_mul_of_nonneg_left hV3 (mul_nonneg hk3_nn (sq_nonneg _))
  have hV5_m : k5 * z5 ^ 2 * E (fun x => pureDeg5 S.ai x ^ 2) ≤ k5 * z5 ^ 2 * E V5up :=
    mul_le_mul_of_nonneg_left hV5 (mul_nonneg hk5_nn (sq_nonneg _))
  dsimp only at hspec
  linarith

/-! ## Part 9: Rows 76–96 (21 Khintchine / Refined / Stein97 Coefficient-Cap Rows) -/

/-- Rows 76–82 (7 basic quadratic Khintchine rows for `s ∈ TS`, requiring `W₁ ≥ 2/5`). -/
theorem row76_82 {B_lo B_hi V_lo C0 s : ℝ}
    (hs : 0 ≤ s) (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hW1 : 2 / 5 ≤ S.β ^ 2 + S.v)
    (hdom : B_hi ^ 2 < max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo))
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo)) ≤ C0) :
    let A := (3 / 2 : ℝ) * s - kappa
    let D := A - C0
    let Bm := (B_lo + B_hi) / 2
    if D < 0 then
      E (fun x => A * S.Y x ^ 2 + D * (B_lo + B_hi) * S.d x) ≤ s ^ 3 / 2 + D * B_lo * B_hi
    else
      E (fun x => A * S.Y x ^ 2 + D * (2 * Bm) * S.d x) ≤ s ^ 3 / 2 + D * Bm ^ 2 := by
  have hw_min : max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo) ≤ S.β ^ 2 + S.v :=
    max_le hW1 (by nlinarith [S.β_nonneg])
  have hcap := section_w_pow32_basic S hBhi hw_min hdom hC0
  have hlin := khintchine_tangent_linear S.v_nonneg hs hBlo hBhi hcap
  dsimp only at hlin ⊢
  split_ifs at hlin ⊢ with hD
  · rw [E_add, E_smul, E_smul, S.E_Y_sq]; exact hlin
  · rw [E_add, E_smul, E_smul, S.E_Y_sq]; exact hlin

/-- Rows 83–89 (7 refined Peano–Stein–Fejér Khintchine rows for `s ∈ TS`, requiring `W₁ ≥ 2/5`). -/
theorem row83_89 {B_lo B_hi V_lo C0 s : ℝ}
    (hs : 0 ≤ s) (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hW1 : 2 / 5 ≤ S.β ^ 2 + S.v)
    (hdom : B_hi ^ 2 < max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo))
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo)) ≤ C0) :
    let cap := kappa * (C0 / 2 - 1 / 8)
    let A := (3 / 2 : ℝ) * s - kappa
    let D := A - cap
    let Bm := (B_lo + B_hi) / 2
    if D < 0 then
      E (fun x => A * S.Y x ^ 2 + D * (B_lo + B_hi) * S.d x) ≤ s ^ 3 / 2 + D * B_lo * B_hi
    else
      E (fun x => A * S.Y x ^ 2 + D * (2 * Bm) * S.d x) ≤ s ^ 3 / 2 + D * Bm ^ 2 := by
  have hw_min : max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo) ≤ S.β ^ 2 + S.v :=
    max_le hW1 (by nlinarith [S.β_nonneg])
  have hcap := section_w_pow32_refined S hBhi hw_min hdom hC0
  have hlin := khintchine_tangent_linear S.v_nonneg hs hBlo hBhi hcap
  dsimp only at hlin ⊢
  split_ifs at hlin ⊢ with hD
  · rw [E_add, E_smul, E_smul, S.E_Y_sq]; exact hlin
  · rw [E_add, E_smul, E_smul, S.E_Y_sq]; exact hlin

/-- Rows 90–96 (7 certified Stein-kernel bootstrap rows for `s ∈ TS`, requiring `W₁ ≥ 2/5`). -/
theorem row90_96 {B_lo B_hi V_lo C0 s : ℝ}
    (hs : 0 ≤ s) (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hW1 : 2 / 5 ≤ S.β ^ 2 + S.v)
    (hdom : B_hi ^ 2 < max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo))
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo)) ≤ C0) :
    let w_min := max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo)
    let δbar2 := B_hi ^ 2 / w_min
    let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar2))
    let I := steinBootI M δbar2
    let cap := kappa * (C0 / 2 - I / 3)
    let A := (3 / 2 : ℝ) * s - kappa
    let D := A - cap
    let Bm := (B_lo + B_hi) / 2
    if D < 0 then
      E (fun x => A * S.Y x ^ 2 + D * (B_lo + B_hi) * S.d x) ≤ s ^ 3 / 2 + D * B_lo * B_hi
    else
      E (fun x => A * S.Y x ^ 2 + D * (2 * Bm) * S.d x) ≤ s ^ 3 / 2 + D * Bm ^ 2 := by
  have hw_min : max (2 / 5 : ℝ) (B_lo ^ 2 + V_lo) ≤ S.β ^ 2 + S.v :=
    max_le hW1 (by nlinarith [S.β_nonneg])
  have hcap := section_w_pow32_stein97 S hBhi hw_min hdom hC0
  have hlin := khintchine_tangent_linear S.v_nonneg hs hBlo hBhi hcap
  dsimp only at hlin ⊢
  split_ifs at hlin ⊢ with hD
  · rw [E_add, E_smul, E_smul, S.E_Y_sq]; exact hlin
  · rw [E_add, E_smul, E_smul, S.E_Y_sq]; exact hlin

end BaseRows

end YuQ9.Base97.Rows


