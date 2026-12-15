-- Prove2me | Definitions.hex_5c.hex_94.Def_YuQ9_E801
-- name    : YuQ9_E801
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T10:41:40.470109+00:00
-- url     : https://prove2.me/theorems/5c942e5b-d3ba-5bfa-bed6-68a8eb29073e

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_4d.hex_fd.Def_YuQ9_E800
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
import Definitions.hex_7d.hex_f9.Def_YuQ9_E711
import Definitions.hex_d9.hex_84.Def_YuQ9_E702
import Definitions.hex_23.hex_fd.Def_YuHalf_C2009
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Base97 Bonus HC/RHC Rows (99–114), Twelve Source Moment Enclosures, and Five Box Exclusions

This module re-exports all 86 active Base97 inequality rows from `YuQ9.Base97.CoreRows`
(Rows 0–37, 40–66, 76–96) and adds:

10. **Bonus Rows 99–114**: Four Borell `√·`-RHC rows (`u₁/u₂, b, 1 - b, v₁/v₂`) and twelve
    complement / full-cube forward HC rows (`1 - b`, `v₁/v₂`, `f₁/f₂`).
11. **Twelve Source Moment Enclosures** (`moment_b_sq`, `moment_d_b`, `moment_c_a`, `moment_Y4`,
    `moment_Y6`, `moment_d_Y2`, `moment_d_Y4`, `moment_c_Y5`, `moment_c_Y3`, assembled into
    `source_moment_enclosures`).
12. **Five Non-Fourier Box Exclusions**: `excl_w1_range`, `excl_source_parseval`,
    `excl_island_khintchine`, `excl_khintchine_tangent`, `excl_refined`, `excl_stein97`.
-/

namespace YuQ9.Base97.Rows

open Finset QStab YuQ9.HC YuQ9.Base97 YuQ9.Base97.Stein

section BonusAndExcl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)

/-! ## Part 10: Bonus Rows 99–114 (Borell `√·`-RHC & Complement/Full-Cube Forward HC) -/

/-- Row 99: Borell `√·`-RHC on `(√u₁ + √u₂) / 2`. -/
theorem row99_rhc_u {r r₀ B_lo B_hi l_lo l_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB1 : B_hi ≤ 1)
    (hl_lo : l_lo ≤ ((1 - B_lo) / 2) ^ (1 / (2 - r₀ ^ 2)))
    (hl_hi : l_hi ≤ ((1 - B_hi) / 2) ^ (1 / (2 - r₀ ^ 2))) :
    let m := if B_lo = B_hi then (0 : ℝ) else (-l_hi - (-l_lo)) / (B_hi - B_lo)
    let z := if B_lo = B_hi then -l_lo else -l_lo - m * B_lo
    E (fun x => -(Real.sqrt (S.u1 r x) + Real.sqrt (S.u2 r x)) / 2 - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := 1 / (2 - r₀ ^ 2)
  have he0 : 0 < e := div_pos one_pos (by nlinarith)
  have he1 : e ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
  have h1 : ((1 - S.β) / 2) ^ e ≤ E (fun x => Real.sqrt (S.u1 r x)) := by
    have heq : (fun x => Real.sqrt (S.u1 r x)) = fun x => Real.sqrt (T r S.indU1 x) :=
      funext fun x => by rw [S.u1_eq_T]
    rw [heq, ← S.E_indU1]
    exact sqrt_reverse_hc_indicator hr0 hrr₀ hr₀1 S.indU1_vals
  have h2 : ((1 - S.β) / 2) ^ e ≤ E (fun x => Real.sqrt (S.u2 r x)) := by
    have heq : (fun x => Real.sqrt (S.u2 r x)) = fun x => Real.sqrt (T r S.indU2 x) :=
      funext fun x => by rw [S.u2_eq_T]
    rw [heq, ← S.E_indU2]
    exact sqrt_reverse_hc_indicator hr0 hrr₀ hr₀1 S.indU2_vals
  have hsec := neg_rpow_le_upper_secant (e := e) (μ_lo := (1 - B_hi) / 2) (μ_hi := (1 - B_lo) / 2)
    (μ := (1 - S.β) / 2) (l_lo := l_hi) (l_hi := l_lo)
    he0 he1 (by linarith) (by linarith) (by linarith) hl_hi hl_lo
  have hE : E (fun x => -(Real.sqrt (S.u1 r x) + Real.sqrt (S.u2 r x)) / 2 - m * S.d x) =
      -((E (fun x => Real.sqrt (S.u1 r x)) + E (fun x => Real.sqrt (S.u2 r x))) / 2) - m * S.β := by
    have hrew : (fun x => -(Real.sqrt (S.u1 r x) + Real.sqrt (S.u2 r x)) / 2 - m * S.d x) =
        fun x => -((Real.sqrt (S.u1 r x) + Real.sqrt (S.u2 r x)) / 2) - m * S.d x := funext fun x => by ring
    rw [hrew, E_sub, E_neg, ← QStab.HC.E_half_add, E_smul]; rfl
  rw [hE]
  by_cases heq : B_lo = B_hi
  · have hβeq : S.β = B_lo := by linarith
    dsimp [m, z]; rw [if_pos heq, if_pos heq]; rw [hβeq] at h1 h2; linarith
  · have hμne : (1 - B_hi) / 2 ≠ (1 - B_lo) / 2 := fun h => heq (by linarith)
    rw [if_neg hμne] at hsec
    dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : -l_hi + (-l_lo - -l_hi) / ((1 - B_lo) / 2 - (1 - B_hi) / 2) * ((1 - S.β) / 2 - (1 - B_hi) / 2) =
        (-l_hi - -l_lo) / (B_hi - B_lo) * S.β + (-l_lo - (-l_hi - -l_lo) / (B_hi - B_lo) * B_lo) := by
      have hne : B_hi - B_lo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have hne2 : (1 - B_lo) / 2 - (1 - B_hi) / 2 = (B_hi - B_lo) / 2 := by ring
      rw [hne2]; field_simp [hne]; ring
    linarith

/-- Row 100: Borell `√·`-RHC on `√b`. -/
theorem row100_rhc_b {r r₀ B_lo B_hi l_lo l_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hl_lo : l_lo ≤ B_lo ^ (1 / (2 - r₀ ^ 2)))
    (hl_hi : l_hi ≤ B_hi ^ (1 / (2 - r₀ ^ 2))) :
    let m := if B_lo = B_hi then (0 : ℝ) else (-l_hi - (-l_lo)) / (B_hi - B_lo)
    let z := if B_lo = B_hi then -l_lo else -l_lo - m * B_lo
    E (fun x => -Real.sqrt (S.b r x) - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := 1 / (2 - r₀ ^ 2)
  have he0 : 0 < e := div_pos one_pos (by nlinarith)
  have he1 : e ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
  have hb : S.β ^ e ≤ E (fun x => Real.sqrt (S.b r x)) := by
    unfold SectionLaw.b SectionLaw.β; exact sqrt_reverse_hc_indicator hr0 hrr₀ hr₀1 S.hd_vals
  have hsec := neg_rpow_le_upper_secant he0 he1 hB0 hBlo hBhi hl_lo hl_hi
  rw [E_sub, E_neg, E_smul]
  change -E (fun x => Real.sqrt (S.b r x)) - m * S.β ≤ z
  by_cases heq : B_lo = B_hi
  · rw [if_pos heq] at hsec; dsimp [m, z]; rw [if_pos heq, if_pos heq]; linarith
  · rw [if_neg heq] at hsec; dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : -l_lo + (-l_hi - -l_lo) / (B_hi - B_lo) * (S.β - B_lo) =
        (-l_hi - -l_lo) / (B_hi - B_lo) * S.β + (-l_lo - (-l_hi - -l_lo) / (B_hi - B_lo) * B_lo) := by ring
    linarith

/-- Row 101: Borell `√·`-RHC on `√(1 - b)`. -/
theorem row101_rhc_ob {r r₀ B_lo B_hi l_lo l_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB1 : B_hi ≤ 1)
    (hl_lo : l_lo ≤ (1 - B_lo) ^ (1 / (2 - r₀ ^ 2)))
    (hl_hi : l_hi ≤ (1 - B_hi) ^ (1 / (2 - r₀ ^ 2))) :
    let m := if B_lo = B_hi then (0 : ℝ) else (-l_hi - (-l_lo)) / (B_hi - B_lo)
    let z := if B_lo = B_hi then -l_lo else -l_lo - m * B_lo
    E (fun x => -Real.sqrt (1 - S.b r x) - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := 1 / (2 - r₀ ^ 2)
  have he0 : 0 < e := div_pos one_pos (by nlinarith)
  have he1 : e ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
  have hob : (1 - S.β) ^ e ≤ E (fun x => Real.sqrt (1 - S.b r x)) := by
    have hT : ∀ x, 1 - S.b r x = T r (fun y => 1 - S.d y) x := fun x => by
      rw [T_sub, T_const]; rfl
    have hE1 : E (fun y => 1 - S.d y) = 1 - S.β := by rw [E_sub, E_const]; rfl
    have hvals : ∀ y, 1 - S.d y = 0 ∨ 1 - S.d y = 1 := fun y => by
      rcases S.hd_vals y with h | h <;> rw [h] <;> norm_num
    have hsq : (fun x => Real.sqrt (1 - S.b r x)) = fun x => Real.sqrt (T r (fun y => 1 - S.d y) x) :=
      funext fun x => by rw [hT x]
    rw [hsq, ← hE1]
    exact sqrt_reverse_hc_indicator hr0 hrr₀ hr₀1 hvals
  have hsec := neg_rpow_le_upper_secant (e := e) (μ_lo := 1 - B_hi) (μ_hi := 1 - B_lo)
    (μ := 1 - S.β) (l_lo := l_hi) (l_hi := l_lo) he0 he1 (by linarith) (by linarith) (by linarith) hl_hi hl_lo
  rw [E_sub, E_neg, E_smul]
  change -E (fun x => Real.sqrt (1 - S.b r x)) - m * S.β ≤ z
  by_cases heq : B_lo = B_hi
  · have hβeq : S.β = B_lo := by linarith
    dsimp [m, z]; rw [if_pos heq, if_pos heq]; rw [hβeq] at hob; linarith
  · have hne : 1 - B_hi ≠ 1 - B_lo := fun h => heq (by linarith)
    rw [if_neg hne] at hsec; dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : -l_hi + (-l_lo - -l_hi) / ((1 - B_lo) - (1 - B_hi)) * ((1 - S.β) - (1 - B_hi)) =
        (-l_hi - -l_lo) / (B_hi - B_lo) * S.β + (-l_lo - (-l_hi - -l_lo) / (B_hi - B_lo) * B_lo) := by
      have hne' : B_hi - B_lo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have hsub : (1 - B_lo) - (1 - B_hi) = B_hi - B_lo := by ring
      rw [hsub]; field_simp [hne']; ring
    linarith

/-- Row 102: Borell `√·`-RHC on `(√v₁ + √v₂) / 2`. -/
theorem row102_rhc_v {r r₀ B_lo B_hi l_lo l_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hl_lo : l_lo ≤ ((1 + B_lo) / 2) ^ (1 / (2 - r₀ ^ 2)))
    (hl_hi : l_hi ≤ ((1 + B_hi) / 2) ^ (1 / (2 - r₀ ^ 2))) :
    let m := if B_lo = B_hi then (0 : ℝ) else (-l_hi - (-l_lo)) / (B_hi - B_lo)
    let z := if B_lo = B_hi then -l_lo else -l_lo - m * B_lo
    E (fun x => -(Real.sqrt (S.v1 r x) + Real.sqrt (S.v2 r x)) / 2 - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := 1 / (2 - r₀ ^ 2)
  have he0 : 0 < e := div_pos one_pos (by nlinarith)
  have he1 : e ≤ 1 := (div_le_one (by nlinarith)).mpr (by nlinarith)
  have h1 : ((1 + S.β) / 2) ^ e ≤ E (fun x => Real.sqrt (S.v1 r x)) := by
    have heq : (fun x => Real.sqrt (S.v1 r x)) = fun x => Real.sqrt (T r S.indV1 x) :=
      funext fun x => by rw [S.v1_eq_T]
    rw [heq, ← S.E_indV1]
    exact sqrt_reverse_hc_indicator hr0 hrr₀ hr₀1 S.indV1_vals
  have h2 : ((1 + S.β) / 2) ^ e ≤ E (fun x => Real.sqrt (S.v2 r x)) := by
    have heq : (fun x => Real.sqrt (S.v2 r x)) = fun x => Real.sqrt (T r S.indV2 x) :=
      funext fun x => by rw [S.v2_eq_T]
    rw [heq, ← S.E_indV2]
    exact sqrt_reverse_hc_indicator hr0 hrr₀ hr₀1 S.indV2_vals
  have hsec := neg_rpow_le_upper_secant (e := e) (μ_lo := (1 + B_lo) / 2) (μ_hi := (1 + B_hi) / 2)
    (μ := (1 + S.β) / 2) (l_lo := l_lo) (l_hi := l_hi) he0 he1 (by linarith) (by linarith) (by linarith) hl_lo hl_hi
  have hE : E (fun x => -(Real.sqrt (S.v1 r x) + Real.sqrt (S.v2 r x)) / 2 - m * S.d x) =
      -((E (fun x => Real.sqrt (S.v1 r x)) + E (fun x => Real.sqrt (S.v2 r x))) / 2) - m * S.β := by
    have hrew : (fun x => -(Real.sqrt (S.v1 r x) + Real.sqrt (S.v2 r x)) / 2 - m * S.d x) =
        fun x => -((Real.sqrt (S.v1 r x) + Real.sqrt (S.v2 r x)) / 2) - m * S.d x := funext fun x => by ring
    rw [hrew, E_sub, E_neg, ← QStab.HC.E_half_add, E_smul]; rfl
  rw [hE]
  by_cases heq : B_lo = B_hi
  · have hβeq : S.β = B_lo := by linarith
    dsimp [m, z]; rw [if_pos heq, if_pos heq]; rw [hβeq] at h1 h2; linarith
  · have hμne : (1 + B_lo) / 2 ≠ (1 + B_hi) / 2 := fun h => heq (by linarith)
    rw [if_neg hμne] at hsec; dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : -l_lo + (-l_hi - -l_lo) / ((1 + B_hi) / 2 - (1 + B_lo) / 2) * ((1 + S.β) / 2 - (1 + B_lo) / 2) =
        (-l_hi - -l_lo) / (B_hi - B_lo) * S.β + (-l_lo - (-l_hi - -l_lo) / (B_hi - B_lo) * B_lo) := by
      have hne : B_hi - B_lo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have hsub : (1 + B_hi) / 2 - (1 + B_lo) / 2 = (B_hi - B_lo) / 2 := by ring
      rw [hsub]; field_simp [hne]; ring
    linarith

/-- Rows 103–106 (`k ∈ {2, 3, 4, 6}`): complement forward HC on `(1 - b)^k`. -/
theorem row103_106_hc_ob {k : ℕ} (hk : 2 ≤ k) {r r₀ B_lo B_hi u_lo u_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hB1 : B_hi ≤ 1)
    (hu_lo : (1 - B_lo) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_lo)
    (hu_hi : (1 - B_hi) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_hi) :
    let m := if B_lo = B_hi then (0 : ℝ) else (u_hi - u_lo) / (B_hi - B_lo)
    let z := if B_lo = B_hi then u_lo else u_lo - m * B_lo
    E (fun x => (1 - S.b r x) ^ k - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := (k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hr₀_sq_le : r₀ ^ 2 ≤ 1 := by nlinarith
  have he1 : 1 ≤ e := by
    dsimp [e]; rw [one_le_div (by nlinarith [sq_nonneg r₀])]; nlinarith [sq_nonneg r₀]
  have hob : E (fun x => (1 - S.b r x) ^ k) ≤ (1 - S.β) ^ e := by
    have hT : ∀ x, 1 - S.b r x = T r (fun y => 1 - S.d y) x := fun x => by
      rw [T_sub, T_const]; rfl
    have hE1 : E (fun y => 1 - S.d y) = 1 - S.β := by rw [E_sub, E_const]; rfl
    have hvals : ∀ y, 1 - S.d y = 0 ∨ 1 - S.d y = 1 := fun y => by
      rcases S.hd_vals y with h | h <;> rw [h] <;> norm_num
    have hpow : (fun x => (1 - S.b r x) ^ k) = fun x => T r (fun y => 1 - S.d y) x ^ k :=
      funext fun x => by rw [hT x]
    rw [hpow, ← hE1]; exact forward_hc_indicator hk hr0 hrr₀ hr₀1 hvals
  have hsec := rpow_le_upper_secant (e := e) (μ_lo := 1 - B_hi) (μ_hi := 1 - B_lo)
    (μ := 1 - S.β) (u_lo := u_hi) (u_hi := u_lo) he1 (by linarith) (by linarith) (by linarith) hu_hi hu_lo
  rw [E_sub, E_smul]; change E (fun x => (1 - S.b r x) ^ k) - m * S.β ≤ z
  by_cases heq : B_lo = B_hi
  · have hβeq : S.β = B_lo := by linarith
    dsimp [m, z]; rw [if_pos heq, if_pos heq]; rw [hβeq] at hob; linarith
  · have hne : 1 - B_hi ≠ 1 - B_lo := fun h => heq (by linarith)
    rw [if_neg hne] at hsec; dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : u_hi + (u_lo - u_hi) / ((1 - B_lo) - (1 - B_hi)) * ((1 - S.β) - (1 - B_hi)) =
        (u_hi - u_lo) / (B_hi - B_lo) * S.β + (u_lo - (u_hi - u_lo) / (B_hi - B_lo) * B_lo) := by
      have hne' : B_hi - B_lo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have hsub : (1 - B_lo) - (1 - B_hi) = B_hi - B_lo := by ring
      rw [hsub]; field_simp [hne']; ring
    linarith

/-- Rows 107–110 (`k ∈ {2, 3, 4, 6}`): complement forward HC on `(v₁^k + v₂^k) / 2`. -/
theorem row107_110_hc_v {k : ℕ} (hk : 2 ≤ k) {r r₀ B_lo B_hi u_lo u_hi : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hu_lo : ((1 + B_lo) / 2) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_lo)
    (hu_hi : ((1 + B_hi) / 2) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) ≤ u_hi) :
    let m := if B_lo = B_hi then (0 : ℝ) else (u_hi - u_lo) / (B_hi - B_lo)
    let z := if B_lo = B_hi then u_lo else u_lo - m * B_lo
    E (fun x => (S.v1 r x ^ k + S.v2 r x ^ k) / 2 - m * S.d x) ≤ z := by
  intro m z
  set e : ℝ := (k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hr₀_sq_le : r₀ ^ 2 ≤ 1 := by nlinarith
  have he1 : 1 ≤ e := by
    dsimp [e]; rw [one_le_div (by nlinarith [sq_nonneg r₀])]; nlinarith [sq_nonneg r₀]
  have h1 : E (fun x => S.v1 r x ^ k) ≤ ((1 + S.β) / 2) ^ e := by
    have heq : (fun x => S.v1 r x ^ k) = fun x => T r S.indV1 x ^ k := funext fun x => by rw [S.v1_eq_T]
    rw [heq, ← S.E_indV1]; exact forward_hc_indicator hk hr0 hrr₀ hr₀1 S.indV1_vals
  have h2 : E (fun x => S.v2 r x ^ k) ≤ ((1 + S.β) / 2) ^ e := by
    have heq : (fun x => S.v2 r x ^ k) = fun x => T r S.indV2 x ^ k := funext fun x => by rw [S.v2_eq_T]
    rw [heq, ← S.E_indV2]; exact forward_hc_indicator hk hr0 hrr₀ hr₀1 S.indV2_vals
  have havg : E (fun x => (S.v1 r x ^ k + S.v2 r x ^ k) / 2) ≤ ((1 + S.β) / 2) ^ e := by
    rw [← QStab.HC.E_half_add]; linarith
  have hsec := rpow_le_upper_secant (e := e) (μ_lo := (1 + B_lo) / 2) (μ_hi := (1 + B_hi) / 2)
    (μ := (1 + S.β) / 2) (u_lo := u_lo) (u_hi := u_hi) he1 (by linarith) (by linarith) (by linarith) hu_lo hu_hi
  rw [E_sub, E_smul]; change E (fun x => (S.v1 r x ^ k + S.v2 r x ^ k) / 2) - m * S.β ≤ z
  by_cases heq : B_lo = B_hi
  · have hβeq : S.β = B_lo := by linarith
    dsimp [m, z]; rw [if_pos heq, if_pos heq]; rw [hβeq] at havg; linarith
  · have hne : (1 + B_lo) / 2 ≠ (1 + B_hi) / 2 := fun h => heq (by linarith)
    rw [if_neg hne] at hsec; dsimp [m, z]; rw [if_neg heq, if_neg heq]
    have hlin : u_lo + (u_hi - u_lo) / ((1 + B_hi) / 2 - (1 + B_lo) / 2) * ((1 + S.β) / 2 - (1 + B_lo) / 2) =
        (u_hi - u_lo) / (B_hi - B_lo) * S.β + (u_lo - (u_hi - u_lo) / (B_hi - B_lo) * B_lo) := by
      have hne' : B_hi - B_lo ≠ 0 := sub_ne_zero.mpr (Ne.symm heq)
      have hsub : (1 + B_hi) / 2 - (1 + B_lo) / 2 = (B_hi - B_lo) / 2 := by ring
      rw [hsub]; field_simp [hne']; ring
    linarith

/-- Rows 111–114 (`k ∈ {3, 4, 6, 8}`): full-cube forward HC on `(f₁^k + (1 - f₁)^k + f₂^k + (1 - f₂)^k) / 4`
where `f₁ = (1 + a_r + r₀ b_r) / 2`, `f₂ = (1 + a_r - r₀ b_r) / 2` (using partial-noise Jensen!). -/
theorem row111_114_hc_f {k : ℕ} (hk : 2 ≤ k) {r r₀ : ℝ}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀_pos : 0 < r₀) (hr₀1 : r₀ ≤ 1) :
    let f1 : (ι → Bool) → ℝ := fun x => (1 + S.a r x + r₀ * S.b r x) / 2
    let f2 : (ι → Bool) → ℝ := fun x => (1 + S.a r x - r₀ * S.b r x) / 2
    E (fun x => (f1 x ^ k + (1 - f1 x) ^ k + f2 x ^ k + (1 - f2 x) ^ k) / 4) ≤
      (1 / 2 : ℝ) ^ ((k : ℝ) / (1 + ((k : ℝ) - 1) * r₀ ^ 2)) := by
  intro f1 f2
  let φ : ℝ → ℝ := fun u => (((1 + u) / 2) ^ k + ((1 - u) / 2) ^ k) / 2
  have hconv_pos : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun u => ((1 + u) / 2) ^ k) := by
    refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := (convexOn_pow k).2 (Set.mem_Ici.mpr (by linarith [hx.1] : 0 ≤ (1 + x) / 2))
      (Set.mem_Ici.mpr (by linarith [hy.1] : 0 ≤ (1 + y) / 2)) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    have hlin : (1 + (a * x + b * y)) / 2 = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by
      calc (1 + (a * x + b * y)) / 2 = ((a + b) + (a * x + b * y)) / 2 := by rw [hab]
        _ = a * ((1 + x) / 2) + b * ((1 + y) / 2) := by ring
    rw [hlin]; exact h1
  have hconv_neg : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) (fun u => ((1 - u) / 2) ^ k) := by
    refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := (convexOn_pow k).2 (Set.mem_Ici.mpr (by linarith [hx.2] : 0 ≤ (1 - x) / 2))
      (Set.mem_Ici.mpr (by linarith [hy.2] : 0 ≤ (1 - y) / 2)) ha hb hab
    simp only [smul_eq_mul] at h1 ⊢
    have hlin : (1 - (a * x + b * y)) / 2 = a * ((1 - x) / 2) + b * ((1 - y) / 2) := by
      calc (1 - (a * x + b * y)) / 2 = ((a + b) - (a * x + b * y)) / 2 := by rw [hab]
        _ = a * ((1 - x) / 2) + b * ((1 - y) / 2) := by ring
    rw [hlin]; exact h1
  have hφ : ConvexOn ℝ (Set.Icc (-1 : ℝ) 1) φ := by
    refine ⟨convex_Icc (-1) 1, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := hconv_pos.2 hx hy ha hb hab
    have h2 := hconv_neg.2 hx hy ha hb hab
    simp only [smul_eq_mul] at h1 h2 ⊢
    dsimp [φ]; linarith
  have hjensen := S.partial_noise_jensen hr0 hrr₀ hr₀_pos hr₀1 hφ
  have hLHS : E (fun x => (f1 x ^ k + (1 - f1 x) ^ k + f2 x ^ k + (1 - f2 x) ^ k) / 4) =
      E (fun z => (φ (S.a r z + r₀ * S.b r z) + φ (S.a r z - r₀ * S.b r z)) / 2) := by
    congr 1; funext z; dsimp [f1, f2, φ]
    have h1 : 1 - (1 + S.a r z + r₀ * S.b r z) / 2 = (1 - (S.a r z + r₀ * S.b r z)) / 2 := by ring
    have h2 : 1 - (1 + S.a r z - r₀ * S.b r z) / 2 = (1 - (S.a r z - r₀ * S.b r z)) / 2 := by ring
    have h3 : (1 + S.a r z + r₀ * S.b r z) / 2 = (1 + (S.a r z + r₀ * S.b r z)) / 2 := by ring
    have h4 : (1 + S.a r z - r₀ * S.b r z) / 2 = (1 + (S.a r z - r₀ * S.b r z)) / 2 := by ring
    rw [h1, h2, h3, h4]; ring
  let g : (Option ι → Bool) → ℝ := fun x => S.c (fun i => x (some i)) + sgn (x none) * S.d (fun i => x (some i))
  let hp : (Option ι → Bool) → ℝ := fun x => (1 + g x) / 2
  let hm : (Option ι → Bool) → ℝ := fun x => (1 - g x) / 2
  have hg_bool : ∀ x, g x = 1 ∨ g x = -1 := fun x => by
    dsimp [g]
    have hcd := S.hcd (fun i => x (some i))
    rcases S.hd_vals (fun i => x (some i)) with hd | hd <;>
    rcases S.hc_vals (fun i => x (some i)) with hc | hc | hc <;>
    cases x none <;> simp [sgn, hd, hc] at hcd ⊢
  have hhp_vals : ∀ x, hp x = 0 ∨ hp x = 1 := fun x => by
    dsimp [hp]; rcases hg_bool x with h | h <;> rw [h] <;> norm_num
  have hhm_vals : ∀ x, hm x = 0 ∨ hm x = 1 := fun x => by
    dsimp [hm]; rcases hg_bool x with h | h <;> rw [h] <;> norm_num
  have hEg : E g = 0 := by
    rw [QStab.HC.E_option, QStab.HC.E_half_add]
    have : (fun z => (g (QStab.HC.ocons true z) + g (QStab.HC.ocons false z)) / 2) = S.c := by
      funext z; dsimp [g]; simp [sgn]; ring
    rw [this, S.hc_bal]
  have hEhp : E hp = 1 / 2 := by
    have : hp = fun x => (1 / 2 : ℝ) * (1 + g x) := funext fun x => by dsimp [hp]; ring
    rw [this, E_smul, E_add, E_const, hEg]; ring
  have hEhm : E hm = 1 / 2 := by
    have : hm = fun x => (1 / 2 : ℝ) * (1 - g x) := funext fun x => by dsimp [hm]; ring
    rw [this, E_smul, E_sub, E_const, hEg]; ring
  have hTg : ∀ c z, T r₀ g (QStab.HC.ocons c z) = S.a r₀ z + r₀ * sgn c * S.b r₀ z := fun c z =>
    T_option_lin r₀ S.c S.d c z
  have hThp : ∀ x, T r₀ hp x = (1 + T r₀ g x) / 2 := fun x => by
    have : hp = fun y => (1 / 2 : ℝ) * ((fun _ => (1 : ℝ)) y + g y) := funext fun y => by dsimp [hp]; ring
    rw [this, T_smul, T_add, T_const]; ring
  have hThm : ∀ x, T r₀ hm x = (1 - T r₀ g x) / 2 := fun x => by
    have : hm = fun y => (1 / 2 : ℝ) * ((fun _ => (1 : ℝ)) y - g y) := funext fun y => by dsimp [hm]; ring
    rw [this, T_smul, T_sub, T_const]; ring
  have hRHS_eq : E (fun z => (φ (S.a r₀ z + r₀ * S.b r₀ z) + φ (S.a r₀ z - r₀ * S.b r₀ z)) / 2) =
      (E (fun x => T r₀ hp x ^ k) + E (fun x => T r₀ hm x ^ k)) / 2 := by
    rw [QStab.HC.E_half_add, QStab.HC.E_option, QStab.HC.E_half_add]
    congr 1; funext z
    rw [hThp, hThp, hThm, hThm, hTg true z, hTg false z]
    simp only [sgn, if_true, Bool.false_eq_true, if_false, mul_one, mul_neg, neg_mul, ← sub_eq_add_neg]
    dsimp [φ]
  have hhc_p := forward_hc_indicator hk hr₀_pos.le (le_refl r₀) hr₀1 hhp_vals
  have hhc_m := forward_hc_indicator hk hr₀_pos.le (le_refl r₀) hr₀1 hhm_vals
  rw [hEhp] at hhc_p; rw [hEhm] at hhc_m
  rw [hLHS]; linarith

/-! ## Part 11: Twelve Source Moment Enclosures (Section 3.3) -/

/-- Moment 4: `B_lo² ≤ E[b²] ≤ B_hi² + r_hi² B_hi (1 - B_hi)`. -/
theorem moment_b_sq {r r_lo r_hi B_lo B_hi : ℝ}
    (hr0 : 0 ≤ r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hr1 : r_hi ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) :
    B_lo ^ 2 ≤ E (fun z => S.b r z ^ 2) ∧
    E (fun z => S.b r z ^ 2) ≤ B_hi ^ 2 + r_hi ^ 2 * B_hi * (1 - B_hi) := by
  have hr_nn : 0 ≤ r := le_trans hr0 hrlo
  have hr_le1 : r ≤ 1 := le_trans hrhi hr1
  constructor
  · have hcs := QStab.HC.E_mul_sq_le (fun _ : ι → Bool => (1 : ℝ)) (S.b r)
    have hEb : E (S.b r) = S.β := by have h := S.eq_h1 r; rw [E_sub] at h; unfold SectionLaw.β; linarith
    have h1 : E (fun _ : ι → Bool => (1 : ℝ) ^ 2) = 1 := by simp [E_const]
    have h2 : E (fun z => (1 : ℝ) * S.b r z) = S.β := by simpa using hEb
    rw [h1, h2, one_mul] at hcs; nlinarith
  · have h1 := E_b_sq_le S hr_nn hr_le1
    have hβ1 : 0 ≤ S.β * (1 - S.β) := mul_nonneg S.β_nonneg (by linarith [S.β_le_one])
    have h2 : S.β ^ 2 + r ^ 2 * S.β * (1 - S.β) ≤ S.β ^ 2 + r_hi ^ 2 * S.β * (1 - S.β) := by
      nlinarith [show r ^ 2 ≤ r_hi ^ 2 by nlinarith]
    have hsq : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
    have h1r : 0 ≤ 1 - r_hi ^ 2 := by nlinarith
    have h3a : (1 - r_hi ^ 2) * S.β ^ 2 ≤ (1 - r_hi ^ 2) * B_hi ^ 2 := mul_le_mul_of_nonneg_left hsq h1r
    have h3b : r_hi ^ 2 * S.β ≤ r_hi ^ 2 * B_hi := mul_le_mul_of_nonneg_left hBhi (sq_nonneg _)
    linarith

/-- Moment 5: `B_lo² ≤ E[d b] ≤ B_hi² + r_hi B_hi (1 - B_hi)`. -/
theorem moment_d_b {r r_lo r_hi B_lo B_hi : ℝ}
    (hr0 : 0 ≤ r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hr1 : r_hi ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) :
    B_lo ^ 2 ≤ E (fun z => S.d z * S.b r z) ∧
    E (fun z => S.d z * S.b r z) ≤ B_hi ^ 2 + r_hi * B_hi * (1 - B_hi) := by
  have hr_nn : 0 ≤ r := le_trans hr0 hrlo
  have hr_le1 : r ≤ 1 := le_trans hrhi hr1
  constructor
  · have h1 : E (fun z => S.d z * S.b r z) = ∑ U : Finset ι, r ^ U.card * fc S.d U ^ 2 := by
      unfold SectionLaw.b; rw [plancherel]
      refine Finset.sum_congr rfl fun U _ => by rw [fc_T]; ring
    rw [h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset ι))]
    have hrest : 0 ≤ ∑ U ∈ Finset.univ.erase (∅ : Finset ι), r ^ U.card * fc S.d U ^ 2 :=
      Finset.sum_nonneg fun U _ => mul_nonneg (pow_nonneg hr_nn _) (sq_nonneg _)
    simp only [Finset.card_empty, pow_zero, one_mul, fc_empty]
    change B_lo ^ 2 ≤ S.β ^ 2 + _; nlinarith
  · have h1 := E_d_mul_b_le S hr_nn hr_le1
    have hβ1 : 0 ≤ S.β * (1 - S.β) := mul_nonneg S.β_nonneg (by linarith [S.β_le_one])
    have h2 : S.β ^ 2 + r * S.β * (1 - S.β) ≤ S.β ^ 2 + r_hi * S.β * (1 - S.β) := by nlinarith
    have hsq : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
    have h3a : (1 - r_hi) * S.β ^ 2 ≤ (1 - r_hi) * B_hi ^ 2 := mul_le_mul_of_nonneg_left hsq (by linarith)
    have h3b : r_hi * S.β ≤ r_hi * B_hi := mul_le_mul_of_nonneg_left hBhi (le_trans hr_nn hrhi)
    linarith

/-- Moment 6: `r_lo V_lo ≤ E[c a] ≤ r_hi vt + r_hi² (1 - B_lo - vt)` where `vt = min(V_hi, 1 - B_lo)`. -/
theorem moment_c_a {r r_lo r_hi B_lo V_lo V_hi : ℝ}
    (hr0 : 0 ≤ r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hr1 : r_hi ≤ 1)
    (hBlo : B_lo ≤ S.β) (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi) :
    let vt := min V_hi (1 - B_lo)
    r_lo * V_lo ≤ E (fun z => S.c z * S.a r z) ∧
    E (fun z => S.c z * S.a r z) ≤ r_hi * vt + r_hi ^ 2 * (1 - B_lo - vt) := by
  intro vt
  have hr_nn : 0 ≤ r := le_trans hr0 hrlo
  have hr_le1 : r ≤ 1 := le_trans hrhi hr1
  have h1 : E (fun z => S.c z * S.a r z) = ∑ U : Finset ι, r ^ U.card * fc S.c U ^ 2 := by
    unfold SectionLaw.a; rw [plancherel]
    refine Finset.sum_congr rfl fun U _ => by rw [fc_T]; ring
  have h2 : E (fun z => S.c z ^ 2) = ∑ U : Finset ι, fc S.c U ^ 2 := by
    rw [show (fun z => S.c z ^ 2) = fun z => S.c z * S.c z from funext fun z => sq _, plancherel]
    refine Finset.sum_congr rfl fun U _ => by ring
  have hv_sum : S.v = ∑ U ∈ (Finset.univ : Finset ι).powersetCard 1, fc S.c U ^ 2 := by
    unfold SectionLaw.v pow_sum SectionLaw.ai; simp [Finset.powersetCard_one]
  have hpf : (Finset.univ : Finset ι).powersetCard 1 =
      (Finset.univ : Finset (Finset ι)).filter (fun U => U.card = 1) := by ext U; simp [Finset.mem_powersetCard]
  have h0 : fc S.c ∅ = 0 := by rw [fc_empty]; exact S.hc_bal
  constructor
  · rw [h1]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset ι))
      (fun U : Finset ι => U.card = 1) (fun U => r ^ U.card * fc S.c U ^ 2)
    have hp1 : ∑ U ∈ (Finset.univ : Finset (Finset ι)).filter (fun U => U.card = 1),
        r ^ U.card * fc S.c U ^ 2 = r * S.v := by
      rw [hv_sum, hpf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => by rw [(Finset.mem_filter.mp hU).2, pow_one]
    have hp2 : 0 ≤ ∑ U ∈ (Finset.univ : Finset (Finset ι)).filter (fun U => ¬U.card = 1),
        r ^ U.card * fc S.c U ^ 2 :=
      Finset.sum_nonneg fun U _ => mul_nonneg (pow_nonneg hr_nn _) (sq_nonneg _)
    nlinarith
  · have hdiff : E (fun z => S.c z * S.a r z) - r ^ 2 * E (fun z => S.c z ^ 2) =
        ∑ U : Finset ι, (r ^ U.card - r ^ 2) * fc S.c U ^ 2 := by
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun U _ => by ring
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset ι))
      (fun U : Finset ι => U.card = 1) (fun U => (r ^ U.card - r ^ 2) * fc S.c U ^ 2)
    have hp1 : ∑ U ∈ (Finset.univ : Finset (Finset ι)).filter (fun U => U.card = 1),
        (r ^ U.card - r ^ 2) * fc S.c U ^ 2 = (r - r ^ 2) * S.v := by
      rw [hv_sum, hpf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU => by rw [(Finset.mem_filter.mp hU).2, pow_one]
    have hp2 : ∑ U ∈ (Finset.univ : Finset (Finset ι)).filter (fun U => ¬U.card = 1),
        (r ^ U.card - r ^ 2) * fc S.c U ^ 2 ≤ 0 := by
      apply Finset.sum_nonpos; intro U hU
      have hne1 : U.card ≠ 1 := (Finset.mem_filter.mp hU).2
      rcases Nat.eq_zero_or_pos U.card with hc0 | hcp
      · rw [Finset.card_eq_zero.mp hc0, h0]; norm_num
      · have hge2 : 2 ≤ U.card := by omega
        have hpow := pow_le_pow_of_le_one hr_nn hr_le1 hge2
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    have hub : E (fun z => S.c z * S.a r z) ≤ r * (1 - r) * S.v + r ^ 2 * (1 - S.β) := by
      rw [S.E_c_sq] at hdiff; linarith
    have hv_le_vt : S.v ≤ vt := le_min hVhi (by linarith [S.β_add_v_le_one])
    have hvt_nn : 0 ≤ vt := le_trans S.v_nonneg hv_le_vt
    have hrem_nn : 0 ≤ 1 - B_lo - vt := by dsimp [vt]; linarith [min_le_right V_hi (1 - B_lo)]
    have hstep1 : r * (1 - r) * S.v + r ^ 2 * (1 - S.β) ≤ r * vt + r ^ 2 * (1 - B_lo - vt) := by
      have : r * (1 - r) * S.v ≤ r * (1 - r) * vt := mul_le_mul_of_nonneg_left hv_le_vt (mul_nonneg hr_nn (by linarith))
      have : r ^ 2 * (1 - S.β) ≤ r ^ 2 * (1 - B_lo) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg r)
      linarith
    have hstep2 : r * vt + r ^ 2 * (1 - B_lo - vt) ≤ r_hi * vt + r_hi ^ 2 * (1 - B_lo - vt) := by
      have hr2 : r ^ 2 ≤ r_hi ^ 2 := by nlinarith
      nlinarith
    linarith

/-- Moment 7: `max(V_lo², 3 V_lo² - 2 B_hi² V_hi) ≤ E[Y⁴] ≤ 3 V_hi²`. -/
theorem moment_Y4 {B_hi V_lo V_hi : ℝ}
    (hBhi : S.β ≤ B_hi) (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi) :
    max (V_lo ^ 2) (3 * V_lo ^ 2 - 2 * B_hi ^ 2 * V_hi) ≤ E (fun z => S.Y z ^ 4) ∧
    E (fun z => S.Y z ^ 4) ≤ 3 * V_hi ^ 2 := by
  have hcs : S.v ^ 2 ≤ E (fun z => S.Y z ^ 4) := by
    have h := QStab.HC.E_mul_sq_le (fun _ : ι → Bool => (1 : ℝ)) (fun z => S.Y z ^ 2)
    have h1 : E (fun _ : ι → Bool => (1 : ℝ) ^ 2) = 1 := by simp [E_const]
    have h2 : E (fun z => (1 : ℝ) * S.Y z ^ 2) = S.v := by simpa using S.E_Y_sq
    have h3 : (fun z => (S.Y z ^ 2) ^ 2) = fun z => S.Y z ^ 4 := funext fun z => by ring
    rw [h1, h2, h3, one_mul] at h; exact h
  constructor
  · apply max_le
    · nlinarith
    · rw [S.E_Y_pow4]
      have hs2 : S.s2 ≤ B_hi ^ 2 * V_hi := by
        have : S.s2 ≤ B_hi ^ 2 * S.v :=
          le_trans S.s2_le (mul_le_mul_of_nonneg_right (by nlinarith [S.β_nonneg]) S.v_nonneg)
        nlinarith [sq_nonneg B_hi]
      nlinarith
  · exact le_trans (E_Y_pow4_le S) (by nlinarith [S.v_nonneg])

/-- Moment 8: `max(V_lo³, 15 V_lo³ - 30 B_hi² V_hi²) ≤ E[Y⁶] ≤ 15 V_hi³`. -/
theorem moment_Y6 {B_hi V_lo V_hi : ℝ}
    (hBhi : S.β ≤ B_hi) (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi) :
    max (V_lo ^ 3) (15 * V_lo ^ 3 - 30 * B_hi ^ 2 * V_hi ^ 2) ≤ E (fun z => S.Y z ^ 6) ∧
    E (fun z => S.Y z ^ 6) ≤ 15 * V_hi ^ 3 := by
  constructor
  · apply max_le
    · have htan : ∀ z, 3 * S.v ^ 2 * S.Y z ^ 2 - 2 * S.v ^ 3 ≤ S.Y z ^ 6 := fun z => by
        have h := tangent_pow_le (Vm := S.v) (v := S.Y z ^ 2) S.v_nonneg (sq_nonneg _) 3 (by omega)
        norm_num at h
        have : (S.Y z ^ 2) ^ 3 = S.Y z ^ 6 := by ring
        linarith
      have hE := E_mono htan
      rw [E_sub, E_smul, E_const, S.E_Y_sq] at hE
      have : V_lo ^ 3 ≤ S.v ^ 3 := pow_le_pow_left₀ hV0 hVlo 3
      linarith
    · rw [S.E_Y_pow6]
      have hs2 : S.s2 ≤ B_hi ^ 2 * V_hi := by
        have : S.s2 ≤ B_hi ^ 2 * S.v :=
          le_trans S.s2_le (mul_le_mul_of_nonneg_right (by nlinarith [S.β_nonneg]) S.v_nonneg)
        nlinarith [sq_nonneg B_hi]
      have hvs2 : S.v * S.s2 ≤ B_hi ^ 2 * V_hi ^ 2 := by
        have h1 : S.v * S.s2 ≤ V_hi * (B_hi ^ 2 * V_hi) :=
          mul_le_mul hVhi hs2 (Finset.sum_nonneg fun i _ => by positivity) (by linarith)
        linarith
      have hv3 : V_lo ^ 3 ≤ S.v ^ 3 := pow_le_pow_left₀ hV0 hVlo 3
      linarith [S.s3_nonneg]
  · exact le_trans (E_Y_pow6_le S) (by have := pow_le_pow_left₀ S.v_nonneg hVhi 3; linarith)

/-- Moment 9: `0 ≤ E[d Y²] ≤ V_hi min(1, √(3 B_hi))`. -/
theorem moment_d_Y2 {B_hi V_hi : ℝ} (hBhi : S.β ≤ B_hi) (hVhi : S.v ≤ V_hi) :
    0 ≤ E (fun z => S.d z * S.Y z ^ 2) ∧
    E (fun z => S.d z * S.Y z ^ 2) ≤ V_hi * min 1 (Real.sqrt (3 * B_hi)) := by
  refine ⟨QStab.HC.E_nonneg_of fun z => mul_nonneg (by rcases S.hd_vals z with h | h <;> linarith) (sq_nonneg _), ?_⟩
  have hmin : min (1 : ℝ) (Real.sqrt (3 * S.β)) ≤ min 1 (Real.sqrt (3 * B_hi)) :=
    min_le_min (le_refl 1) (Real.sqrt_le_sqrt (by linarith))
  exact le_trans (E_d_Y_sq_le S)
    (mul_le_mul hVhi hmin (le_min (by norm_num) (Real.sqrt_nonneg _)) (le_trans S.v_nonneg hVhi))

/-- Moment 10: `0 ≤ E[d Y⁴] ≤ V_hi² min(3, √(105 B_hi))`. -/
theorem moment_d_Y4 {B_hi V_hi : ℝ} (hBhi : S.β ≤ B_hi) (hVhi : S.v ≤ V_hi) :
    0 ≤ E (fun z => S.d z * S.Y z ^ 4) ∧
    E (fun z => S.d z * S.Y z ^ 4) ≤ V_hi ^ 2 * min 3 (Real.sqrt (105 * B_hi)) := by
  refine ⟨QStab.HC.E_nonneg_of fun z => mul_nonneg (by rcases S.hd_vals z with h | h <;> linarith) (by positivity), ?_⟩
  rw [mul_min_of_nonneg _ _ (sq_nonneg V_hi)]
  apply le_min
  · have hle : E (fun z => S.d z * S.Y z ^ 4) ≤ E (fun z => S.Y z ^ 4) := E_mono fun z => by
      have hd1 : S.d z ≤ 1 := by rcases S.hd_vals z with h | h <;> linarith
      exact mul_le_of_le_one_left (by positivity) hd1
    have hY4 : E (fun z => S.Y z ^ 4) ≤ 3 * V_hi ^ 2 :=
      le_trans (E_Y_pow4_le S) (by nlinarith [S.v_nonneg])
    linarith
  · have hcs := QStab.HC.E_mul_sq_le S.d (fun z => S.Y z ^ 4)
    have hd2 : E (fun z => S.d z ^ 2) = S.β := by
      have : (fun z => S.d z ^ 2) = S.d := funext fun z => by rcases S.hd_vals z with h | h <;> simp [h]
      rw [this]; rfl
    have hy8 : E (fun z => (S.Y z ^ 4) ^ 2) ≤ 105 * V_hi ^ 4 := by
      have : (fun z => (S.Y z ^ 4) ^ 2) = fun z => S.Y z ^ 8 := funext fun z => by ring
      rw [this]
      exact le_trans (E_Y_pow8_le S) (by have := pow_le_pow_left₀ S.v_nonneg hVhi 4; linarith)
    have hsq : E (fun z => S.d z * S.Y z ^ 4) ^ 2 ≤ (V_hi ^ 2 * Real.sqrt (105 * B_hi)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by linarith [S.β_nonneg])]
      calc E (fun z => S.d z * S.Y z ^ 4) ^ 2
          ≤ E (fun z => S.d z ^ 2) * E (fun z => (S.Y z ^ 4) ^ 2) := hcs
        _ ≤ B_hi * (105 * V_hi ^ 4) := by
            rw [hd2]; exact mul_le_mul hBhi hy8 (QStab.HC.E_nonneg_of fun _ => sq_nonneg _) (by linarith [S.β_nonneg])
        _ = (V_hi ^ 2) ^ 2 * (105 * B_hi) := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))

/-- Moment 11: `|E[c Y⁵]| ≤ √(45 V_hi⁵)`. -/
theorem moment_c_Y5 {V_hi : ℝ} (hVhi : S.v ≤ V_hi) :
    |E (fun z => S.c z * S.Y z ^ 5)| ≤ Real.sqrt (45 * V_hi ^ 5) := by
  have h1 : |E (fun z => S.c z * S.Y z ^ 5)| ≤ E (fun z => S.Y z ^ 2 * |S.Y z ^ 3|) := by
    calc |E (fun z => S.c z * S.Y z ^ 5)|
        ≤ E (fun z => |S.c z * S.Y z ^ 5|) := by
          rw [abs_le]; constructor
          · have h := E_mono (f := fun z => -|S.c z * S.Y z ^ 5|) (g := fun z => S.c z * S.Y z ^ 5)
              (fun z => neg_abs_le _)
            rw [E_neg] at h; linarith
          · exact E_mono fun z => le_abs_self _
      _ ≤ E (fun z => S.Y z ^ 2 * |S.Y z ^ 3|) := by
          apply E_mono; intro z
          have hc1 : |S.c z| ≤ 1 := by rcases S.hc_vals z with h | h | h <;> rw [h] <;> norm_num
          have hy5 : |S.Y z ^ 5| = S.Y z ^ 2 * |S.Y z ^ 3| := by
            rw [show S.Y z ^ 5 = S.Y z ^ 2 * S.Y z ^ 3 by ring, abs_mul, abs_of_nonneg (sq_nonneg _)]
          rw [abs_mul, hy5]; exact mul_le_of_le_one_left (by positivity) hc1
  have hcs := QStab.HC.E_mul_sq_le (fun z => S.Y z ^ 2) (fun z => |S.Y z ^ 3|)
  have hy4 : E (fun z => (S.Y z ^ 2) ^ 2) ≤ 3 * V_hi ^ 2 := by
    have : (fun z => (S.Y z ^ 2) ^ 2) = fun z => S.Y z ^ 4 := funext fun z => by ring
    rw [this]; exact le_trans (E_Y_pow4_le S) (by nlinarith [S.v_nonneg])
  have hy6 : E (fun z => |S.Y z ^ 3| ^ 2) ≤ 15 * V_hi ^ 3 := by
    have : (fun z => |S.Y z ^ 3| ^ 2) = fun z => S.Y z ^ 6 := funext fun z => by rw [sq_abs]; ring
    rw [this]; exact le_trans (E_Y_pow6_le S) (by have := pow_le_pow_left₀ S.v_nonneg hVhi 3; linarith)
  have hsq : E (fun z => S.Y z ^ 2 * |S.Y z ^ 3|) ^ 2 ≤ (Real.sqrt (45 * V_hi ^ 5)) ^ 2 := by
    rw [Real.sq_sqrt (by have := le_trans S.v_nonneg hVhi; positivity)]
    calc E (fun z => S.Y z ^ 2 * |S.Y z ^ 3|) ^ 2
        ≤ E (fun z => (S.Y z ^ 2) ^ 2) * E (fun z => |S.Y z ^ 3| ^ 2) := hcs
      _ ≤ (3 * V_hi ^ 2) * (15 * V_hi ^ 3) :=
          mul_le_mul hy4 hy6 (QStab.HC.E_nonneg_of fun _ => sq_nonneg _) (by positivity)
      _ = 45 * V_hi ^ 5 := by ring
  exact le_trans h1 (le_of_sq_le_sq hsq (Real.sqrt_nonneg _))

/-- Moment 12: `max(-√(3 V_hi³), m4lo - √(6 et V_hi³)) ≤ E[c Y³] ≤ min(√(3 V_hi³), 3 V_hi² + √(6 et V_hi³))`. -/
theorem moment_c_Y3 {B_lo B_hi V_lo V_hi : ℝ}
    (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi) :
    let et := max 0 (1 - B_lo - V_lo)
    let m4lo := max (V_lo ^ 2) (3 * V_lo ^ 2 - 2 * B_hi ^ 2 * V_hi)
    max (-Real.sqrt (3 * V_hi ^ 3)) (m4lo - Real.sqrt (6 * et * V_hi ^ 3)) ≤ E (fun z => S.c z * S.Y z ^ 3) ∧
    E (fun z => S.c z * S.Y z ^ 3) ≤ min (Real.sqrt (3 * V_hi ^ 3)) (3 * V_hi ^ 2 + Real.sqrt (6 * et * V_hi ^ 3)) := by
  intro et m4lo
  have hEY4 := moment_Y4 S hBhi hV0 hVlo hVhi
  have hb1 : |E (fun z => S.c z * S.Y z ^ 3)| ≤ Real.sqrt (3 * V_hi ^ 3) :=
    le_trans (abs_E_c_Y_cube_le S) (Real.sqrt_le_sqrt (by
      have := pow_le_pow_left₀ S.v_nonneg hVhi 3; linarith))
  have hb2 : |E (fun z => S.c z * S.Y z ^ 3) - E (fun z => S.Y z ^ 4)| ≤ Real.sqrt (6 * et * V_hi ^ 3) := by
    have hY_deg : ∀ S' : Finset ι, S'.card ≠ 1 → fc S.Y S' = 0 := fun S' hS' => by
      have : S.Y = multilinChaos S.ai 1 := (funext (multilinChaos_one S.ai)).symm
      rw [this, fc_multilinChaos, if_neg hS']
    have hP3_deg : ∀ S' : Finset ι, S'.card ≠ 3 → fc (pureDeg3 S.ai) S' = 0 := fun S' hS' => by
      have : pureDeg3 S.ai = multilinChaos S.ai 3 := (funext (multilinChaos_three S.ai)).symm
      rw [this, fc_multilinChaos, if_neg hS']
    have hY_P3 : E (fun x => S.Y x * pureDeg3 S.ai x) = 0 :=
      E_mul_eq_zero_of_pure_degree_ne (d₁ := 1) (d₂ := 3) (by omega) hY_deg hP3_deg
    have heq : E (fun z => (S.c z - S.Y z) * pureDeg3 S.ai z) =
        E (fun z => S.c z * S.Y z ^ 3) - E (fun z => S.Y z ^ 4) := by
      have h1 : (fun z => (S.c z - S.Y z) * pureDeg3 S.ai z) =
          fun z => S.c z * S.Y z ^ 3 - (3 * S.v) * (S.c z * S.Y z) + 2 * (S.c z * S.Z3 z) - S.Y z * pureDeg3 S.ai z := by
        funext z; unfold pureDeg3 SectionLaw.Y SectionLaw.Z3 SectionLaw.v; ring
      rw [h1, E_sub, E_add, E_sub, E_smul, E_smul, S.E_c_mul_Y, S.E_c_mul_Z3, hY_P3, S.E_Y_pow4]; ring
    rw [← heq]
    have hcs := QStab.HC.E_mul_sq_le (fun z => S.c z - S.Y z) (pureDeg3 S.ai)
    have hcu : E (fun z => (S.c z - S.Y z) ^ 2) ≤ et := by
      have hrew : (fun z => (S.c z - S.Y z) ^ 2) = fun z => S.c z ^ 2 - 2 * (S.c z * S.Y z) + S.Y z ^ 2 :=
        funext fun z => by ring
      rw [hrew, E_add, E_sub, E_smul, S.E_c_sq, S.E_c_mul_Y, S.E_Y_sq]
      exact le_trans (by linarith) (le_max_right 0 (1 - B_lo - V_lo))
    have hp3 : E (fun z => pureDeg3 S.ai z ^ 2) ≤ 6 * V_hi ^ 3 := by
      have h1 := E_pureDeg3_sq_le S.ai
      have hv3 := pow_le_pow_left₀ S.v_nonneg hVhi 3
      unfold SectionLaw.v at hv3; linarith
    have het_nn : 0 ≤ et := le_max_left 0 _
    have hsq : E (fun z => (S.c z - S.Y z) * pureDeg3 S.ai z) ^ 2 ≤ (Real.sqrt (6 * et * V_hi ^ 3)) ^ 2 := by
      rw [Real.sq_sqrt (by have := le_trans S.v_nonneg hVhi; positivity)]
      calc E (fun z => (S.c z - S.Y z) * pureDeg3 S.ai z) ^ 2
          ≤ E (fun z => (S.c z - S.Y z) ^ 2) * E (fun z => pureDeg3 S.ai z ^ 2) := hcs
        _ ≤ et * (6 * V_hi ^ 3) := mul_le_mul hcu hp3 (QStab.HC.E_nonneg_of fun _ => sq_nonneg _) het_nn
        _ = 6 * et * V_hi ^ 3 := by ring
    exact abs_le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have h1 := abs_le.mp hb1
  have h2 := abs_le.mp hb2
  exact ⟨max_le h1.1 (by linarith [hEY4.1]), le_min h1.2 (by linarith [hEY4.2])⟩

/-- All 12 source & noise moment enclosures combined on `[r_lo, r_hi] × [B_lo, B_hi] × [V_lo, V_hi]`. -/
theorem source_moment_enclosures {r r_lo r_hi B_lo B_hi V_lo V_hi : ℝ}
    (hr0 : 0 ≤ r_lo) (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi) (hr1 : r_hi ≤ 1)
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi)
    (hV0 : 0 ≤ V_lo) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi) :
    let vt := min V_hi (1 - B_lo)
    let et := max 0 (1 - B_lo - V_lo)
    let m4lo := max (V_lo ^ 2) (3 * V_lo ^ 2 - 2 * B_hi ^ 2 * V_hi)
    (E (fun _ : ι → Bool => (1 : ℝ)) = 1) ∧
    (B_lo ≤ S.β ∧ S.β ≤ B_hi) ∧
    (V_lo ≤ S.v ∧ S.v ≤ V_hi) ∧
    (B_lo ^ 2 ≤ E (fun z => S.b r z ^ 2) ∧ E (fun z => S.b r z ^ 2) ≤ B_hi ^ 2 + r_hi ^ 2 * B_hi * (1 - B_hi)) ∧
    (B_lo ^ 2 ≤ E (fun z => S.d z * S.b r z) ∧ E (fun z => S.d z * S.b r z) ≤ B_hi ^ 2 + r_hi * B_hi * (1 - B_hi)) ∧
    (r_lo * V_lo ≤ E (fun z => S.c z * S.a r z) ∧ E (fun z => S.c z * S.a r z) ≤ r_hi * vt + r_hi ^ 2 * (1 - B_lo - vt)) ∧
    (m4lo ≤ E (fun z => S.Y z ^ 4) ∧ E (fun z => S.Y z ^ 4) ≤ 3 * V_hi ^ 2) ∧
    (max (V_lo ^ 3) (15 * V_lo ^ 3 - 30 * B_hi ^ 2 * V_hi ^ 2) ≤ E (fun z => S.Y z ^ 6) ∧
      E (fun z => S.Y z ^ 6) ≤ 15 * V_hi ^ 3) ∧
    (0 ≤ E (fun z => S.d z * S.Y z ^ 2) ∧ E (fun z => S.d z * S.Y z ^ 2) ≤ V_hi * min 1 (Real.sqrt (3 * B_hi))) ∧
    (0 ≤ E (fun z => S.d z * S.Y z ^ 4) ∧ E (fun z => S.d z * S.Y z ^ 4) ≤ V_hi ^ 2 * min 3 (Real.sqrt (105 * B_hi))) ∧
    (|E (fun z => S.c z * S.Y z ^ 5)| ≤ Real.sqrt (45 * V_hi ^ 5)) ∧
    (max (-Real.sqrt (3 * V_hi ^ 3)) (m4lo - Real.sqrt (6 * et * V_hi ^ 3)) ≤ E (fun z => S.c z * S.Y z ^ 3) ∧
      E (fun z => S.c z * S.Y z ^ 3) ≤ min (Real.sqrt (3 * V_hi ^ 3)) (3 * V_hi ^ 2 + Real.sqrt (6 * et * V_hi ^ 3))) :=
  ⟨E_const 1, ⟨hBlo, hBhi⟩, ⟨hVlo, hVhi⟩,
    moment_b_sq S hr0 hrlo hrhi hr1 hB0 hBlo hBhi,
    moment_d_b S hr0 hrlo hrhi hr1 hB0 hBlo hBhi,
    moment_c_a S hr0 hrlo hrhi hr1 hBlo hV0 hVlo hVhi,
    moment_Y4 S hBhi hV0 hVlo hVhi,
    moment_Y6 S hBhi hV0 hVlo hVhi,
    moment_d_Y2 S hBhi hVhi,
    moment_d_Y4 S hBhi hVhi,
    moment_c_Y5 S hVhi,
    moment_c_Y3 S hBlo hBhi hV0 hVlo hVhi⟩

/-! ## Part 12: Five Non-Fourier Exact Box Exclusions (Section 3.3) -/

/-- Exclusion (1) `w1_range`: if `B_hi² + V_hi < 2/5` or `29/32 < B_lo² + V_lo`, no `SectionLaw`
with `W₁ ∈ [2/5, 29/32]` exists in the box. -/
theorem excl_w1_range {B_lo B_hi V_lo V_hi : ℝ}
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v) (hVhi : S.v ≤ V_hi)
    (hW1_lo : 2 / 5 ≤ S.β ^ 2 + S.v) (hW1_hi : S.β ^ 2 + S.v ≤ 29 / 32)
    (hexcl : B_hi ^ 2 + V_hi < 2 / 5 ∨ 29 / 32 < B_lo ^ 2 + V_lo) : False := by
  rcases hexcl with h1 | h2 <;> nlinarith [S.β_nonneg]

/-- Exclusion (2) `source_parseval`: if `1 < B_lo + V_lo`, no `SectionLaw` exists in the box. -/
theorem excl_source_parseval {B_lo V_lo : ℝ}
    (hBlo : B_lo ≤ S.β) (hVlo : V_lo ≤ S.v) (hexcl : 1 < B_lo + V_lo) : False := by
  linarith [S.β_add_v_le_one]

/-- Exclusion (3) `island_khintchine`: unconditional exclusion via `section_khintchine_island`.
If `w_lo = B_lo² + V_lo > B_hi²` and `s ≤ √w_lo`, `0 < den ≤ √(w_lo (w_lo - B_hi²))`,
`s > κ (1 + B_hi² / den)`, then no `SectionLaw` exists in the box! -/
theorem excl_island_khintchine {B_lo B_hi V_lo s den : ℝ}
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hdom : B_hi ^ 2 < B_lo ^ 2 + V_lo)
    (hs : s ≤ Real.sqrt (B_lo ^ 2 + V_lo))
    (hden_pos : 0 < den)
    (hden : den ≤ Real.sqrt ((B_lo ^ 2 + V_lo) * (B_lo ^ 2 + V_lo - B_hi ^ 2)))
    (hgap : kappa * (1 + B_hi ^ 2 / den) < s) : False := by
  set w := S.β ^ 2 + S.v
  set w_lo := B_lo ^ 2 + V_lo
  have hw_ge : w_lo ≤ w := by dsimp [w, w_lo]; nlinarith [S.β_nonneg]
  have hβw : S.β ^ 2 < w := by
    have : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
    linarith
  have hisl := section_khintchine_island S (w := w) rfl hβw
  have hsqrt_le : s ≤ Real.sqrt w := le_trans hs (Real.sqrt_le_sqrt hw_ge)
  have hrad_le : w_lo * (w_lo - B_hi ^ 2) ≤ w * (w - S.β ^ 2) := by
    have hβ2 : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
    have hwl_nn : 0 ≤ w_lo := le_trans (sq_nonneg _) hdom.le
    nlinarith
  have hden_le : den ≤ Real.sqrt (w * (w - S.β ^ 2)) :=
    le_trans hden (Real.sqrt_le_sqrt hrad_le)
  have hfrac : S.β ^ 2 / Real.sqrt (w * (w - S.β ^ 2)) ≤ B_hi ^ 2 / den := by
    have hβ2 : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
    calc S.β ^ 2 / Real.sqrt (w * (w - S.β ^ 2))
        ≤ B_hi ^ 2 / Real.sqrt (w * (w - S.β ^ 2)) :=
          div_le_div_of_nonneg_right hβ2 (Real.sqrt_nonneg _)
      _ ≤ B_hi ^ 2 / den := div_le_div_of_nonneg_left (sq_nonneg _) hden_pos hden_le
  have hκ_nn : 0 ≤ kappa := by unfold kappa; positivity
  nlinarith

/-- Exclusion (4) `refined` & Exclusion (5) `stein97`:
unified exclusion from `w √w ≤ κ w + C β²` whenever `∃ s ≥ 0` with
`A V_lo + D (if 0 ≤ D then B_lo² else B_hi²) > s³ / 2` (`A = 3/2 s - κ > 0`, `D = A - C`). -/
theorem excl_khintchine_tangent {B_lo B_hi V_lo C s : ℝ}
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hs : 0 ≤ s) (hA : 0 ≤ (3 / 2 : ℝ) * s - kappa)
    (hcap : (S.β ^ 2 + S.v) * Real.sqrt (S.β ^ 2 + S.v) ≤ kappa * (S.β ^ 2 + S.v) + C * S.β ^ 2)
    (hgap : s ^ 3 / 2 < ((3 / 2 : ℝ) * s - kappa) * V_lo +
      ((3 / 2 : ℝ) * s - kappa - C) * (if 0 ≤ (3 / 2 : ℝ) * s - kappa - C then B_lo ^ 2 else B_hi ^ 2)) :
    False := by
  have hq := khintchine_tangent_quad S.v_nonneg hs hcap
  set A := (3 / 2 : ℝ) * s - kappa
  set D := A - C
  have hAv : A * V_lo ≤ A * S.v := mul_le_mul_of_nonneg_left hVlo hA
  split_ifs at hgap with hD
  · have hβ2 : B_lo ^ 2 ≤ S.β ^ 2 := by nlinarith [S.β_nonneg]
    nlinarith
  · push Not at hD
    have hβ2 : S.β ^ 2 ≤ B_hi ^ 2 := by nlinarith [S.β_nonneg]
    nlinarith

/-- Concrete Exclusion (4) `refined` (unconditional on `W₁ ≥ 2/5` when `w_min = B_lo² + V_lo`, or
with `w_min = max(2/5, B_lo² + V_lo)` under `W₁ ≥ 2/5`). -/
theorem excl_refined {B_lo B_hi V_lo w_min C0 s : ℝ}
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hw_min : w_min ≤ S.β ^ 2 + S.v) (hdom : B_hi ^ 2 < w_min)
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / w_min) ≤ C0)
    (hs : 0 ≤ s) (hA : 0 ≤ (3 / 2 : ℝ) * s - kappa)
    (hgap : let cap := kappa * (C0 / 2 - 1 / 8)
      let A := (3 / 2 : ℝ) * s - kappa
      let D := A - cap
      s ^ 3 / 2 < A * V_lo + D * (if 0 ≤ D then B_lo ^ 2 else B_hi ^ 2)) : False :=
  excl_khintchine_tangent S hB0 hBlo hBhi hVlo hs hA
    (section_w_pow32_refined S hBhi hw_min hdom hC0) hgap

/-- Concrete Exclusion (5) `stein97`. -/
theorem excl_stein97 {B_lo B_hi V_lo w_min C0 s : ℝ}
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hw_min : w_min ≤ S.β ^ 2 + S.v) (hdom : B_hi ^ 2 < w_min)
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / w_min) ≤ C0)
    (hs : 0 ≤ s) (hA : 0 ≤ (3 / 2 : ℝ) * s - kappa)
    (hgap : let δbar2 := B_hi ^ 2 / w_min
      let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar2))
      let I := steinBootI M δbar2
      let cap := kappa * (C0 / 2 - I / 3)
      let A := (3 / 2 : ℝ) * s - kappa
      let D := A - cap
      s ^ 3 / 2 < A * V_lo + D * (if 0 ≤ D then B_lo ^ 2 else B_hi ^ 2)) : False :=
  excl_khintchine_tangent S hB0 hBlo hBhi hVlo hs hA
    (section_w_pow32_stein97 S hBhi hw_min hdom hC0) hgap

end BonusAndExcl

end YuQ9.Base97.Rows
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Exterior.Claim1`: Structural Level-1 Cap & Low-`β` Envelope (Proposition 2.1)

Proves **Proposition 2.1 (Claim 1)** of `refs/yu_q9_end_to_end_proof.tex`:
For every balanced monotone Boolean function `g : (Fin N → Bool) → ℝ`:
1. Whenever `d(g) ≥ 1/32`, one has `β := max_i ĝ({i}) ≤ 15/16` and `W_1(g) ≤ 29/32`
   (and hence `v := W_1(g) - β² ≤ 29/32`).
2. On `β ∈ [0, 1/2]`, `W_1(g) ≤ W_{1,max}(β)` across all 10 rational intervals of Table 2:
   `[k/20, (k+1)/20]` → `table2CapNum k / 200` (`k = 0..9`).

To stay modular and unblocked on `YuQ9/Base97/Stein.lean` (Lemma 3.2(2)), the refined
Peano–Stein–Fejér Khintchine inequality is stated as the clean interface `Prop`
`PeanoSteinKhintchine`, which plugs in directly in one line once `Stein.lean` lands.
All numerical endpoint and Khintchine cap inequalities are certified via `decide +kernel`
in `YuQ9/Exterior/Claim1Eval.lean` over `YuQ9/Cert/Ball96Ext`.
-/

namespace YuQ9.Exterior

open Finset
open YuHalf.Cert
open YuQ9.Exterior.Claim1Eval

/-! ## 1. Definitions: Monotonicity, Dictator Distance, and `PeanoSteinKhintchine` -/

/-- A function on `{-1, 1}^N` is monotone if `x ≤ y` coordinatewise (`false ≤ true`) implies `g x ≤ g y`. -/
def IsMonotone {N : ℕ} (g : (Fin N → Bool) → ℝ) : Prop :=
  ∀ x y : Fin N → Bool, (∀ i, x i ≤ y i) → g x ≤ g y

/-- Hamming distance `P(g ≠ σ x_i)` to the signed dictator `σ x_i` (`σ ∈ {-1, 1}`). -/
noncomputable def distToSignedDictator {N : ℕ} (g : (Fin N → Bool) → ℝ) (i : Fin N) (σ : ℝ) : ℝ :=
  QStab.E (fun x => if g x = σ * QStab.sgn (x i) then 0 else 1)

/-- `d(g) ≥ c`: `g` is at distance at least `c` from every signed dictator `± x_i`. -/
def DistToDictatorsGe {N : ℕ} (g : (Fin N → Bool) → ℝ) (c : ℝ) : Prop :=
  ∀ (i : Fin N) (σ : ℝ), (σ = 1 ∨ σ = -1) → c ≤ distToSignedDictator g i σ

/-- **Refined Peano–Stein–Fejér Khintchine bound (Lemma 3.2(2))**:
For any normalized Rademacher sum `W(x) = ∑ i, u i * x_i` with `∑ i, u i ^ 2 = 1` and
`∀ i, |u i| ≤ δ < 1`,
`E|W| ≤ √(2 / π) · (1 + (1 / (2 √(1 - δ²)) - 1 / 8) · δ²)`. -/
def PeanoSteinKhintchine : Prop :=
  ∀ (N : ℕ) (u : Fin N → ℝ) (δ : ℝ),
    (∑ i, u i ^ 2) = 1 →
    (∀ i, |u i| ≤ δ) →
    δ < 1 →
    QStab.E (fun x => |QStab.radSum u x|) ≤
      Real.sqrt (2 / Real.pi) * (1 + (1 / (2 * Real.sqrt (1 - δ ^ 2)) - 1 / 8) * δ ^ 2)

/-! ## 2. Coordinate-Fiber Averaging & Monotone Section Decomposition -/

/-- Averaging any function `F` on `Fin N → Bool` along coordinate `i₀` via reflection in `{i₀}`. -/
theorem E_eq_avg_update {N : ℕ} (i₀ : Fin N) (F : (Fin N → Bool) → ℝ) :
    QStab.E F =
      QStab.E (fun x => (F (Function.update x i₀ true) + F (Function.update x i₀ false)) / 2) := by
  let m : Fin N → Bool := fun j => decide (j = i₀)
  have hflip : QStab.E (fun x => F (QStab.reflectMask m x)) = QStab.E F :=
    QStab.E_comp_reflectMask m F
  have havg : QStab.E F = QStab.E (fun x => (F x + F (QStab.reflectMask m x)) / 2) := by
    rw [← QStab.HC.E_half_add, hflip]; ring
  rw [havg]
  congr 1
  funext x
  have hrm : QStab.reflectMask m x = Function.update x i₀ (!(x i₀)) := by
    funext j
    by_cases hj : j = i₀
    · subst hj; simp [QStab.reflectMask, m]
    · simp [QStab.reflectMask, m, hj]
  rw [hrm]
  cases hx : x i₀
  · have h1 : Function.update x i₀ false = x := by
      funext j; by_cases hj : j = i₀ <;> simp [hj, hx]
    simp [h1, add_comm]
  · have h1 : Function.update x i₀ true = x := by
      funext j; by_cases hj : j = i₀ <;> simp [hj, hx]
    simp [h1]

/-- For every `i₀`, `ĝ({i₀}) = E[secD i₀ g]`. -/
theorem fc_singleton_eq_E_secD {N : ℕ} (g : (Fin N → Bool) → ℝ) (i₀ : Fin N) :
    QStab.fc g {i₀} = QStab.E (QStab.secD i₀ g) := by
  unfold QStab.fc
  rw [E_eq_avg_update i₀]
  congr 1; funext x
  simp [QStab.chi_singleton, QStab.secD, QStab.sgn]
  ring

/-- For monotone `g`, every level-1 Fourier coefficient is nonnegative: `0 ≤ ĝ({i})`. -/
theorem fc_singleton_nonneg_of_isMonotone {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hmono : IsMonotone g) (i : Fin N) : 0 ≤ QStab.fc g {i} := by
  rw [fc_singleton_eq_E_secD]
  refine QStab.HC.E_nonneg_of fun x => ?_
  unfold QStab.secD
  have hle : g (Function.update x i false) ≤ g (Function.update x i true) := by
    refine hmono _ _ fun j => ?_
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  linarith

/-- For Boolean `g` and `σ ∈ {-1, 1}`, `P(g ≠ σ x_i) = (1 - σ ĝ({i})) / 2`. -/
theorem distToSignedDictator_eq {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (i : Fin N) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    distToSignedDictator g i σ = (1 - σ * QStab.fc g {i}) / 2 := by
  unfold distToSignedDictator QStab.fc
  have hpt : (fun x : Fin N → Bool => if g x = σ * QStab.sgn (x i) then (0 : ℝ) else 1) =
      fun x => (1 : ℝ) / 2 + (-(σ / 2)) * (g x * QStab.chi {i} x) := by
    funext x
    rw [QStab.chi_singleton]
    rcases hB x with hg | hg <;> rcases QStab.sgn_eq_or (x i) with hs | hs <;>
      rcases hσ with rfl | rfl <;> rw [hg, hs] <;> norm_num
  rw [hpt, QStab.E_add, QStab.E_const, QStab.E_smul]
  ring

/-- For monotone Boolean `g`, `d(g) ≥ 1/32 ↔ ∀ i, ĝ({i}) ≤ 15/16`. -/
theorem distToDictatorsGe_iff_fc_le {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g) :
    DistToDictatorsGe g (1 / 32) ↔ ∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16 := by
  constructor
  · intro hd i
    have h1 := hd i 1 (Or.inl rfl)
    rw [distToSignedDictator_eq hB i (Or.inl rfl)] at h1
    linarith
  · intro hle i σ hσ
    rw [distToSignedDictator_eq hB i hσ]
    have hnn := fc_singleton_nonneg_of_isMonotone hmono i
    have hfi := hle i
    rcases hσ with rfl | rfl <;> linarith

/-- Section decomposition properties for monotone Boolean `g` along any coordinate `i₀ : Fin N`. -/
theorem monotone_section_props {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g) (i₀ : Fin N) :
    let c := QStab.secS i₀ g
    let d := QStab.secD i₀ g
    let β := QStab.fc g {i₀}
    let a : Fin N → ℝ := fun j => if j = i₀ then 0 else QStab.fc g {j}
    let Y := QStab.radSum a
    let v := QStab.W1 g - β ^ 2
    (∀ x, c x = -1 ∨ c x = 0 ∨ c x = 1) ∧
    (∀ x, d x = 0 ∨ d x = 1) ∧
    (∀ x, c x ^ 2 + d x = 1) ∧
    QStab.E (fun x => c x ^ 2) = 1 - β ∧
    QStab.pow_sum a 2 = v ∧
    QStab.E (fun x => Y x ^ 2) = v ∧
    QStab.E (fun x => c x * Y x) = v ∧
    β + v ≤ 1 ∧
    v ≤ Real.sqrt (3 * (1 - β) ^ 3) := by
  intro c d β a Y v
  have hle_pt : ∀ x, g (Function.update x i₀ false) ≤ g (Function.update x i₀ true) := fun x =>
    hmono _ _ fun j => by
      by_cases hj : j = i₀
      · subst hj; simp
      · simp [hj]
  have hc_vals : ∀ x, c x = -1 ∨ c x = 0 ∨ c x = 1 := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      unfold c QStab.secS <;> rw [ht, hf] at hl ⊢ <;> first | linarith | norm_num
  have hd_vals : ∀ x, d x = 0 ∨ d x = 1 := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      unfold d QStab.secD <;> rw [ht, hf] at hl ⊢ <;> first | linarith | norm_num
  have hcd : ∀ x, c x ^ 2 + d x = 1 := by
    intro x
    have hl := hle_pt x
    rcases hB (Function.update x i₀ true) with ht | ht <;>
      rcases hB (Function.update x i₀ false) with hf | hf <;>
      unfold c d QStab.secS QStab.secD <;> rw [ht, hf] at hl ⊢ <;> linarith
  have hEd : QStab.E d = β := (fc_singleton_eq_E_secD g i₀).symm
  have hEc2 : QStab.E (fun x => c x ^ 2) = 1 - β := by
    have h1 : (fun x => c x ^ 2) = fun x => (1 : ℝ) + (-1) * d x := by
      funext x; linarith [hcd x]
    rw [h1, QStab.E_add, QStab.E_const, QStab.E_smul, hEd]; ring
  have hpow : QStab.pow_sum a 2 = v := by
    unfold QStab.pow_sum v QStab.W1 β
    have hsum := Finset.add_sum_erase Finset.univ (fun j : Fin N => QStab.fc g {j} ^ 2) (Finset.mem_univ i₀)
    have ha_sum : ∑ j : Fin N, a j ^ 2 = ∑ j ∈ Finset.univ.erase i₀, QStab.fc g {j} ^ 2 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j : Fin N => a j ^ 2) (Finset.mem_univ i₀)]
      simp only [a, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      refine Finset.sum_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
    rw [ha_sum]; linarith
  have hEY2 : QStab.E (fun x => Y x ^ 2) = v := by
    rw [QStab.E_radSum_pow_two, hpow]
  have hEcY : QStab.E (fun x => c x * Y x) = v := by
    have h1 : (fun x => c x * Y x) = fun x => ∑ j : Fin N, a j * (c x * QStab.sgn (x j)) := by
      funext x; unfold Y QStab.radSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h1, QStab.E_sum]
    have hterm : ∀ j : Fin N, QStab.E (fun x => a j * (c x * QStab.sgn (x j))) = a j ^ 2 := by
      intro j
      rw [QStab.E_smul]
      by_cases hj : j = i₀
      · subst hj; simp [a]
      · have hcj : QStab.E (fun x => c x * QStab.sgn (x j)) = QStab.fc g {j} := by
          unfold QStab.fc
          rw [E_eq_avg_update i₀ (fun x => g x * QStab.chi {j} x)]
          congr 1; funext x
          simp only [QStab.chi_singleton, Function.update_of_ne hj, c, QStab.secS]
          ring
        rw [hcj]; simp [a, hj, sq]
    simp_rw [hterm]
    exact hpow
  have hbudget : β + v ≤ 1 := by
    have hnn : 0 ≤ QStab.E (fun x => (c x - Y x) ^ 2) := QStab.HC.E_nonneg_of fun _ => sq_nonneg _
    have hexp : QStab.E (fun x => (c x - Y x) ^ 2) =
        QStab.E (fun x => c x ^ 2) + (-2) * QStab.E (fun x => c x * Y x) + QStab.E (fun x => Y x ^ 2) := by
      rw [show (fun x => (c x - Y x) ^ 2) =
        fun x => c x ^ 2 + (-2) * (c x * Y x) + Y x ^ 2 from funext fun x => by ring,
        QStab.E_add, QStab.E_add, QStab.E_smul]
    rw [hexp, hEc2, hEcY, hEY2] at hnn
    linarith
  have hholder : v ≤ Real.sqrt (3 * (1 - β) ^ 3) := by
    have hv_nn : 0 ≤ v := by rw [← hEY2]; exact QStab.HC.E_nonneg_of fun _ => sq_nonneg _
    -- Double Cauchy–Schwarz using `c x ^ 3 = c x` and `c x ^ 4 = c x ^ 2` (since `c x ∈ {-1, 0, 1}`):
    have hc3 : ∀ x, c x * (c x ^ 2 * Y x) = c x * Y x := fun x => by
      rcases hc_vals x with h | h | h <;> rw [h] <;> ring
    have hc4 : ∀ x, (c x ^ 2 * Y x) ^ 2 = c x ^ 2 * Y x ^ 2 := fun x => by
      rcases hc_vals x with h | h | h <;> rw [h] <;> ring
    have hc4' : ∀ x, (c x ^ 2) ^ 2 = c x ^ 2 := fun x => by
      rcases hc_vals x with h | h | h <;> rw [h] <;> ring
    have hcs1 : v ^ 2 ≤ (1 - β) * QStab.E (fun x => c x ^ 2 * Y x ^ 2) := by
      have h := QStab.HC.E_mul_sq_le c (fun x => c x ^ 2 * Y x)
      simp_rw [hc3, hc4] at h
      rwa [hEcY, hEc2] at h
    have hcs2 : QStab.E (fun x => c x ^ 2 * Y x ^ 2) ^ 2 ≤ (1 - β) * QStab.E (fun x => Y x ^ 4) := by
      have h := QStab.HC.E_mul_sq_le (fun x => c x ^ 2) (fun x => Y x ^ 2)
      simp_rw [hc4'] at h
      have hY4 : (fun x => (Y x ^ 2) ^ 2) = fun x => Y x ^ 4 := funext fun x => by ring
      rw [hEc2, hY4] at h
      exact h
    have hY4_le : QStab.E (fun x => Y x ^ 4) ≤ 3 * v ^ 2 := by
      rw [QStab.E_radSum_pow_four, hpow]
      have hps4 : 0 ≤ QStab.pow_sum a 4 :=
        Finset.sum_nonneg fun j _ => by positivity
      linarith
    have h1mb : 0 ≤ 1 - β := by linarith [hbudget, hv_nn]
    have hEc2Y2 : 0 ≤ QStab.E (fun x => c x ^ 2 * Y x ^ 2) :=
      QStab.HC.E_nonneg_of fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hv4 : v ^ 4 ≤ 3 * (1 - β) ^ 3 * v ^ 2 := by
      calc v ^ 4 = (v ^ 2) ^ 2 := by ring
        _ ≤ ((1 - β) * QStab.E (fun x => c x ^ 2 * Y x ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (sq_nonneg v) hcs1 2
        _ = (1 - β) ^ 2 * QStab.E (fun x => c x ^ 2 * Y x ^ 2) ^ 2 := by ring
        _ ≤ (1 - β) ^ 2 * ((1 - β) * QStab.E (fun x => Y x ^ 4)) :=
            mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
        _ ≤ (1 - β) ^ 2 * ((1 - β) * (3 * v ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY4_le h1mb) (sq_nonneg _)
        _ = 3 * (1 - β) ^ 3 * v ^ 2 := by ring
    have hv2 : v ^ 2 ≤ 3 * (1 - β) ^ 3 := by
      rcases hv_nn.eq_or_lt with hv0 | hv_pos
      · rw [← hv0, zero_pow (by norm_num)]; positivity
      · nlinarith [sq_pos_of_pos hv_pos]
    exact Real.le_sqrt_of_sq_le hv2
  exact ⟨hc_vals, hd_vals, hcd, hEc2, hpow, hEY2, hEcY, hbudget, hholder⟩

/-! ## 3. High-`β` Regime (`β ∈ [1/2, 15/16]`): Convexity + Kernel Endpoint Certification -/

private theorem Bmem_psiBall {bB : B} {b : ℝ} (hb : Bmem bB b) :
    Bmem (psiBall bB) (b ^ 2 + Real.sqrt (3 * (1 - b) ^ 3)) := by
  unfold psiBall
  exact Bmem_add (Bmem_sq hb) (Bmem_sqrt (Bmem_mul Bmem_three (Bmem_powNat (Bmem_sub Bmem_one hb) 3)))

theorem psi_endpoints_lt :
    (1 / 2 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 1 / 2) ^ 3) < 29 / 32 ∧
    (15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3) < 29 / 32 := by
  have hok := checkHighBeta_ok
  unfold checkHighBeta at hok
  obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hok
  have ht : Bmem (B.ofRat 29 32) ((29 : ℝ) / 32) := by simpa using Bmem_ofRat 29 32
  have hb2 : Bmem (B.ofRat 15 16) ((15 : ℝ) / 16) := by simpa using Bmem_ofRat 15 16
  exact ⟨B.lt_sound h1 (Bmem_psiBall Bmem_half) ht, B.lt_sound h2 (Bmem_psiBall hb2) ht⟩

theorem psi_lt_2932_on_Icc {β : ℝ} (hlo : 1 / 2 ≤ β) (hhi : β ≤ 15 / 16) :
    β ^ 2 + Real.sqrt (3 * (1 - β) ^ 3) < 29 / 32 := by
  have heq : ∀ x ∈ Set.Icc (1 / 2 : ℝ) (15 / 16),
      x ^ 2 + Real.sqrt (3 * (1 - x) ^ 3) = x ^ 2 + Real.sqrt 3 * (1 - x) ^ ((3 : ℝ) / 2) := by
    intro x hx
    have h1mx : 0 ≤ 1 - x := by linarith [hx.2]
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 2
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (1 - x) 3, ← Real.rpow_mul h1mx]
    norm_num
  have hconv_sq : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (15 / 16)) (fun x : ℝ => x ^ 2) :=
    (convexOn_pow 2).subset (fun x hx => show (0 : ℝ) ≤ x by linarith [hx.1]) (convex_Icc _ _)
  have hconv_rpow : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (15 / 16))
      (fun x : ℝ => (1 - x) ^ ((3 : ℝ) / 2)) := by
    refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab => ?_⟩
    have h1x : 0 ≤ 1 - x := by linarith [hx.2]
    have h1y : 0 ≤ 1 - y := by linarith [hy.2]
    have haff : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by
      linear_combination -(hab)
    simpa only [smul_eq_mul, haff] using
      (convexOn_rpow (by norm_num : (1 : ℝ) ≤ 3 / 2)).2 h1x h1y ha hb hab
  have hconv : ConvexOn ℝ (Set.Icc (1 / 2 : ℝ) (15 / 16))
      (fun x : ℝ => x ^ 2 + Real.sqrt 3 * (1 - x) ^ ((3 : ℝ) / 2)) :=
    hconv_sq.add (hconv_rpow.smul (Real.sqrt_nonneg 3))
  set t : ℝ := (β - 1 / 2) / (15 / 16 - 1 / 2)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
  have ht1 : t ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
  have hcomb : (1 - t) * (1 / 2 : ℝ) + t * (15 / 16 : ℝ) = β := by
    simp only [t]; field_simp; ring
  have hcv := hconv.2 (⟨le_rfl, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Icc _ _)
    (⟨by norm_num, le_rfl⟩ : (15 / 16 : ℝ) ∈ Set.Icc _ _) (by linarith : 0 ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, hcomb] at hcv
  rw [heq β ⟨hlo, hhi⟩]
  rw [← heq (1 / 2) ⟨le_rfl, by norm_num⟩, ← heq (15 / 16) ⟨by norm_num, le_rfl⟩] at hcv
  obtain ⟨hp1, hp2⟩ := psi_endpoints_lt
  have hcomb_lt : (1 - t) * ((1 / 2 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 1 / 2) ^ 3)) +
      t * ((15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3)) < 29 / 32 := by
    have h1 : (1 - t) * ((1 / 2 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 1 / 2) ^ 3)) ≤ (1 - t) * (29 / 32) :=
      mul_le_mul_of_nonneg_left hp1.le (by linarith)
    have h2 : t * ((15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3)) ≤ t * (29 / 32) :=
      mul_le_mul_of_nonneg_left hp2.le ht0
    rcases lt_or_eq_of_le ht0 with ht_pos | ht_zero
    · have h2' : t * ((15 / 16 : ℝ) ^ 2 + Real.sqrt (3 * (1 - 15 / 16) ^ 3)) < t * (29 / 32) :=
        mul_lt_mul_of_pos_left hp2 ht_pos
      linarith
    · rw [← ht_zero]; linarith
  linarith

/-- High-`β` structural cap: if `g` is monotone Boolean and `max_i ĝ({i}) ∈ [1/2, 15/16]`,
then `W_1(g) < 29/32`. -/
theorem claim1_high_beta {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g)
    {i₀ : Fin N} (hlo : 1 / 2 ≤ QStab.fc g {i₀}) (hhi : QStab.fc g {i₀} ≤ 15 / 16) :
    QStab.W1 g < 29 / 32 := by
  have hsec := monotone_section_props hB hmono i₀
  have hv_le : QStab.W1 g - QStab.fc g {i₀} ^ 2 ≤ Real.sqrt (3 * (1 - QStab.fc g {i₀}) ^ 3) :=
    hsec.2.2.2.2.2.2.2.2
  have hpsi := psi_lt_2932_on_Icc hlo hhi
  linarith

/-! ## 4. Low-`β` Regime (`β ∈ [0, 1/2]`): Peano–Stein–Fejér + Kernel Certification -/

theorem checkW1Cap_sound {bNum bDen wNum wDen : ℕ}
    (hok : checkW1Cap bNum bDen wNum wDen = true) :
    let bHi : ℝ := (bNum : ℝ) / (bDen : ℝ)
    let wCap : ℝ := (wNum : ℝ) / (wDen : ℝ)
    let d2 : ℝ := bHi ^ 2 / wCap
    0 < 1 - d2 ∧
    Real.sqrt (2 / Real.pi) * (1 + (1 / (2 * Real.sqrt (1 - d2)) - 1 / 8) * d2) < Real.sqrt wCap := by
  intro bHi wCap d2
  unfold checkW1Cap at hok
  obtain ⟨hpos, hlt⟩ := band_eq_true_iff.mp hok
  have hbh : Bmem (B.ofRat (Int.ofNat bNum) bDen) bHi := by
    simpa [bHi] using Bmem_ofRat (Int.ofNat bNum) bDen
  have hwc : Bmem (B.ofRat (Int.ofNat wNum) wDen) wCap := by
    simpa [wCap] using Bmem_ofRat (Int.ofNat wNum) wDen
  have hd2 : Bmem (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen)) (B.ofRat (Int.ofNat wNum) wDen)) d2 :=
    Bmem_div (Bmem_sq hbh) hwc
  have h1md2 : Bmem (B.sub B.one (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen)) (B.ofRat (Int.ofNat wNum) wDen)))
      (1 - d2) := Bmem_sub Bmem_one hd2
  have h2sqrt : Bmem (B.scalePow2 (B.sqrt (B.sub B.one (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen))
      (B.ofRat (Int.ofNat wNum) wDen)))) 1) (2 * Real.sqrt (1 - d2)) := by
    have := Bmem_scalePow2 (Bmem_sqrt h1md2) 1
    have he : Real.sqrt (1 - d2) * (2 : ℝ) ^ (1 : Int) = 2 * Real.sqrt (1 - d2) := by norm_num; ring
    rwa [he] at this
  have hcoeff : Bmem (B.sub (B.inv (B.scalePow2 (B.sqrt (B.sub B.one (B.div (B.sq (B.ofRat (Int.ofNat bNum) bDen))
      (B.ofRat (Int.ofNat wNum) wDen)))) 1)) (B.ofRat 1 8)) (1 / (2 * Real.sqrt (1 - d2)) - 1 / 8) := by
    rw [one_div]
    exact Bmem_sub (Bmem_inv h2sqrt) (by simpa using Bmem_ofRat 1 8)
  have hrhs := Bmem_mul Bmem_sqrt2DivPiBall (Bmem_add Bmem_one (Bmem_mul hcoeff hd2))
  have hlhs := Bmem_sqrt hwc
  exact ⟨B.pos_sound hpos h1md2, B.lt_sound hlt hrhs hlhs⟩

/-- General low-`β` cap: if `checkW1Cap bNum bDen wNum wDen = true`, then every Boolean `g`
with `∀ i, |ĝ({i})| ≤ bNum / bDen` satisfies `W_1(g) < wNum / wDen`. -/
theorem claim1_w1_lt_of_checkW1Cap (hPSK : PeanoSteinKhintchine)
    {bNum bDen wNum wDen : ℕ} (hbDen : 0 < bDen) (hwNum : 0 < wNum) (hwDen : 0 < wDen)
    (hok : checkW1Cap bNum bDen wNum wDen = true)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ (bNum : ℝ) / (bDen : ℝ)) :
    QStab.W1 g < (wNum : ℝ) / (wDen : ℝ) := by
  by_contra hge
  push Not at hge
  set bHi : ℝ := (bNum : ℝ) / (bDen : ℝ)
  set wCap : ℝ := (wNum : ℝ) / (wDen : ℝ)
  have hwCap_pos : 0 < wCap := by positivity
  have hW1_pos : 0 < QStab.W1 g := lt_of_lt_of_le hwCap_pos hge
  have hsqW1_pos : 0 < Real.sqrt (QStab.W1 g) := Real.sqrt_pos.mpr hW1_pos
  have hsqCap_pos : 0 < Real.sqrt wCap := Real.sqrt_pos.mpr hwCap_pos
  obtain ⟨h1md2, hcap_lt⟩ := checkW1Cap_sound hok
  change 0 < 1 - bHi ^ 2 / wCap at h1md2
  change Real.sqrt (2 / Real.pi) *
      (1 + (1 / (2 * Real.sqrt (1 - bHi ^ 2 / wCap)) - 1 / 8) * (bHi ^ 2 / wCap)) <
      Real.sqrt wCap at hcap_lt
  set δ : ℝ := bHi / Real.sqrt wCap
  have hδ_nn : 0 ≤ δ := by positivity
  have hδ2_eq : δ ^ 2 = bHi ^ 2 / wCap := by
    simp only [δ, div_pow, Real.sq_sqrt hwCap_pos.le]
  have hδ_lt1 : δ < 1 := by
    have hδ2_lt1 : δ ^ 2 < 1 := by rw [hδ2_eq]; linarith
    by_contra h
    push Not at h
    have : (1 : ℝ) ≤ δ ^ 2 := by nlinarith only [h]
    linarith
  let u : Fin N → ℝ := fun i => QStab.fc g {i} / Real.sqrt (QStab.W1 g)
  have hu_norm : ∑ i : Fin N, u i ^ 2 = 1 := by
    have : ∑ i : Fin N, u i ^ 2 = (∑ i : Fin N, QStab.fc g {i} ^ 2) / Real.sqrt (QStab.W1 g) ^ 2 := by
      simp only [u, div_pow, ← Finset.sum_div]
    rw [this, Real.sq_sqrt hW1_pos.le]
    exact div_self hW1_pos.ne'
  have hu_le : ∀ i : Fin N, |u i| ≤ δ := by
    intro i
    simp only [u, abs_div, abs_of_pos hsqW1_pos, δ]
    calc |QStab.fc g {i}| / Real.sqrt (QStab.W1 g)
        ≤ bHi / Real.sqrt (QStab.W1 g) := div_le_div_of_nonneg_right (hfc i) hsqW1_pos.le
      _ ≤ bHi / Real.sqrt wCap := div_le_div_of_nonneg_left (by positivity) hsqCap_pos (Real.sqrt_le_sqrt hge)
  -- `W_1(g) = E[g · L] ≤ E[|L|] = √W_1(g) · E[|W|]`, hence `√W_1(g) ≤ E[|W|]`:
  have hEL : QStab.W1 g = QStab.E (fun x => g x * QStab.radSum (fun i => QStab.fc g {i}) x) := by
    have h1 : (fun x => g x * QStab.radSum (fun i => QStab.fc g {i}) x) =
        fun x => ∑ i : Fin N, QStab.fc g {i} * (g x * QStab.chi {i} x) := by
      funext x; unfold QStab.radSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by rw [QStab.chi_singleton]; ring
    rw [h1, QStab.E_sum]
    unfold QStab.W1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [QStab.E_smul]; unfold QStab.fc; ring
  have hEL_le : QStab.W1 g ≤ Real.sqrt (QStab.W1 g) * QStab.E (fun x => |QStab.radSum u x|) := by
    conv_lhs => rw [hEL]
    rw [← QStab.E_smul]
    refine QStab.E_mono fun x => ?_
    have hrad : QStab.radSum (fun i => QStab.fc g {i}) x =
        Real.sqrt (QStab.W1 g) * QStab.radSum u x := by
      unfold QStab.radSum; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [u]; field_simp [hsqW1_pos.ne']
    have habs_g : |g x| = 1 := by rcases hB x with h | h <;> rw [h] <;> norm_num
    calc g x * QStab.radSum (fun i => QStab.fc g {i}) x
        ≤ |g x * QStab.radSum (fun i => QStab.fc g {i}) x| := le_abs_self _
      _ = |g x| * |Real.sqrt (QStab.W1 g) * QStab.radSum u x| := by rw [abs_mul, hrad]
      _ = Real.sqrt (QStab.W1 g) * |QStab.radSum u x| := by
          rw [habs_g, one_mul, abs_mul, abs_of_pos hsqW1_pos]
  have hsq_le_EW : Real.sqrt (QStab.W1 g) ≤ QStab.E (fun x => |QStab.radSum u x|) := by
    have hmul : Real.sqrt (QStab.W1 g) * Real.sqrt (QStab.W1 g) ≤
        Real.sqrt (QStab.W1 g) * QStab.E (fun x => |QStab.radSum u x|) := by
      rwa [Real.mul_self_sqrt hW1_pos.le]
    exact le_of_mul_le_mul_left hmul hsqW1_pos
  have hpsk := hPSK N u δ hu_norm hu_le hδ_lt1
  rw [hδ2_eq] at hpsk
  have hsq_cap : Real.sqrt wCap ≤ Real.sqrt (QStab.W1 g) := Real.sqrt_le_sqrt hge
  linarith

/-- Overall low-`β` cap: if `∀ i, |ĝ({i})| ≤ 1/2`, then `W_1(g) < 29/32`. -/
theorem claim1_low_beta (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ 1 / 2) :
    QStab.W1 g < 29 / 32 := by
  have h := claim1_w1_lt_of_checkW1Cap hPSK (by decide : 0 < 2) (by decide : 0 < 29)
    (by decide : 0 < 32) checkLowBeta2932_ok hB (by simpa using hfc)
  simpa using h

/-- **Proposition 2.1(2) (Table 2, 10-piece rational low-`β` upper envelope)**:
For every `k : Fin 10`, if `∀ i, |ĝ({i})| ≤ (k + 1) / 20`, then `W_1(g) < table2CapNum k / 200`. -/
theorem claim1_table2_envelope (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ} (hB : QStab.IsBoolean g)
    (k : Fin 10) (hfc : ∀ i : Fin N, |QStab.fc g {i}| ≤ ((k.val + 1 : ℕ) : ℝ) / 20) :
    QStab.W1 g < (table2CapNum k : ℝ) / 200 := by
  have hwpos : 0 < table2CapNum k := by fin_cases k <;> decide
  have h := claim1_w1_lt_of_checkW1Cap hPSK (by decide : 0 < 20) hwpos (by decide : 0 < 200)
    (checkTable2_ok k) hB (by simpa using hfc)
  simpa using h

/-! ## 5. Main Proposition 2.1 (Claim 1) -/

/-- **Proposition 2.1(1) (Structural Cap)**:
For every monotone Boolean `g : (Fin N → Bool) → ℝ` with `d(g) ≥ 1/32`:
`∀ i, ĝ({i}) ≤ 15/16` AND `W_1(g) ≤ 29/32` (in fact `< 29/32`). -/
theorem claim1_structural_cap (hPSK : PeanoSteinKhintchine)
    {N : ℕ} {g : (Fin N → Bool) → ℝ}
    (hB : QStab.IsBoolean g) (hmono : IsMonotone g)
    (hd : DistToDictatorsGe g (1 / 32)) :
    (∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16) ∧ QStab.W1 g ≤ 29 / 32 := by
  have hle15 : ∀ i : Fin N, QStab.fc g {i} ≤ 15 / 16 :=
    (distToDictatorsGe_iff_fc_le hB hmono).mp hd
  refine ⟨hle15, ?_⟩
  by_cases hhigh : ∃ i₀ : Fin N, (1 / 2 : ℝ) ≤ QStab.fc g {i₀}
  · obtain ⟨i₀, hi₀⟩ := hhigh
    exact (claim1_high_beta hB hmono hi₀ (hle15 i₀)).le
  · push Not at hhigh
    have hlow : ∀ i : Fin N, |QStab.fc g {i}| ≤ 1 / 2 := fun i => by
      rw [abs_of_nonneg (fc_singleton_nonneg_of_isMonotone hmono i)]
      exact (hhigh i).le
    exact (claim1_low_beta hPSK hB hlow).le

end YuQ9.Exterior


