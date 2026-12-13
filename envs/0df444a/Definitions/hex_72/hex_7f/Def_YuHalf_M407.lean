-- Prove2me | Definitions.hex_72.hex_7f.Def_YuHalf_M407
-- name    : YuHalf_M407
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-13T06:56:29.013638+00:00
-- url     : https://prove2.me/theorems/727f30c8-62bc-55ff-865b-f37c33d1a3c9

import Mathlib.Data.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Basic
import Definitions.hex_28.hex_9e.Def_YuHalf_M400
import Definitions.hex_46.hex_e3.Def_YuHalf_M406
import Definitions.hex_32.hex_98.Def_YuHalf_M401
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Certificate for rational conditions (S5) and (S6) ((M) Section 9.7.4, Lemma 9.13, Remark 9.14)

Proves parameter sanity (`CellSane`), root monotonicity (S5) (`RootMono`), `δ`-range linkage (S6)
(`LinkageCell`), contiguity of the ten cells, and coverage of `13/25 ≤ ρ ≤ R_old` (`cells_cover`) by exact
rational comparisons, following (M) Lemma 9.13 (l. 3152-3160), (C) Proposition `induction` (l. 444-450, 484-485),
and `refs/check/programs/induction.py` (`linkage`, l. 381-395).

This file contains no `sorry`.
-/

namespace QStab.Sec9

/-! ## Exact rational checks on `ROWS` (`induction.py` l. 381-395) -/

/-- Parameter sanity (`CellSane`) holds for all ten cells (`induction.py` l. 384, 388). -/
theorem cellSane_cell (k : Fin 10) : CellSane (cell k) := by
  fin_cases k <;>
    norm_num [CellSane, cell, cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- Exact rational inequality for (S5) ((M) Lemma 9.13, l. 3153-3154; `induction.py` l. 385-387):
with `a = 1 - max(α, 1 - α)/Λ` and `s₁ = r₁² - 1`, `a > 0` and `s₁² μ < a² L_G² Λ`. -/
theorem rootMono_rat_cell (k : Fin 10) :
    let c := cell k
    let a := 1 - max c.alpha (1 - c.alpha) / c.Lam
    let s1 := c.r1 ^ 2 - 1
    0 < a ∧ s1 ^ 2 * c.mu < a ^ 2 * LG ^ 2 * c.Lam := by
  fin_cases k <;>
    norm_num [LG, cell, cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- Exact rational inequality for (S6) ((M) Lemma 9.13, l. 3155-3156; `induction.py` l. 389-390):
`4 d₀ (1 - d₀) ≤ (r₀² - 1)²` and `(r₁² - 1)² ≤ 4 d₁ (1 - d₁)`. -/
theorem linkage_rat_cell (k : Fin 10) :
    let c := cell k
    4 * c.d0 * (1 - c.d0) ≤ (c.r0 ^ 2 - 1) ^ 2 ∧
      (c.r1 ^ 2 - 1) ^ 2 ≤ 4 * c.d1 * (1 - c.d1) := by
  fin_cases k <;>
    norm_num [cell, cell0, cell1, cell2, cell3, cell4, cell5, cell6, cell7, cell8, cell9]

/-- Contiguity of the ten cells (`induction.py` l. 391-392): `(cell k).r1 = (cell (k+1)).r0`. -/
theorem cells_contiguous (k : Fin 9) : (cell k.castSucc).r1 = (cell k.succ).r0 := by
  fin_cases k <;> rfl

/-! ## Proof of (S5) (`RootMono`) for all ten cells ((M) Lemma 9.13, l. 3152-3154) -/

/-- **(S5) Root monotonicity** holds for all ten cells ((M) Lemma 9.5 (S5), l. 2409-2413; Lemma 9.13,
l. 3152-3154). -/
theorem rootMono_cell (k : Fin 10) : RootMono (cell k) := by
  intro s hs0 hs1
  have hsane := cellSane_cell k
  obtain ⟨hr0, hr01, _, _, _, hLam, hmu, _, _, _⟩ := hsane
  have hrat := rootMono_rat_cell k
  dsimp only at hrat
  set c := cell k
  set a : ℚ := 1 - max c.alpha (1 - c.alpha) / c.Lam
  set s1 : ℚ := c.r1 ^ 2 - 1
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast hrat.1
  have hineq : ((s1 : ℝ) ^ 2 * (c.mu : ℝ)) < (a : ℝ) ^ 2 * (LG : ℝ) ^ 2 * (c.Lam : ℝ) := by
    exact_mod_cast hrat.2
  have hLamR : (0 : ℝ) < (c.Lam : ℝ) := by exact_mod_cast hLam
  have hmuR : (0 : ℝ) < (c.mu : ℝ) := by exact_mod_cast hmu
  have hLGR : (0 : ℝ) < (LG : ℝ) := by unfold LG; norm_num
  have ha_eq : (a : ℝ) = 1 - max (c.alpha : ℝ) (1 - (c.alpha : ℝ)) / (c.Lam : ℝ) := by
    dsimp [a]
    push_cast
    rfl
  have hs1_eq : (s1 : ℝ) = (c.r1 : ℝ) ^ 2 - 1 := by
    dsimp [s1]
    push_cast
    rfl
  rw [← ha_eq]
  have hle : (s / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) ≤
      ((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (hs1.trans_eq hs1_eq.symm) hLGR.le
  have hlt : ((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ)) < (a : ℝ) := by
    have hsq_eq : (((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) ^ 2 =
        ((s1 : ℝ) ^ 2 * (c.mu : ℝ)) / ((LG : ℝ) ^ 2 * (c.Lam : ℝ)) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), div_mul_div_comm]
    have hsq_lt : (((s1 : ℝ) / (LG : ℝ)) * Real.sqrt ((c.mu : ℝ) / (c.Lam : ℝ))) ^ 2 < (a : ℝ) ^ 2 := by
      rw [hsq_eq, div_lt_iff₀ (by positivity)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 ha_pos.le hsq_lt
  linarith

/-! ## Proof of (S6) (`LinkageCell` and `cells_cover`) ((M) Lemma 9.13, l. 3155-3160) -/

/-- Monotonicity of `t ↦ 4 t (1 - t)` on `[0, 1/2]`: if `a, b ≤ 1/2` and `4 a (1 - a) ≤ 4 b (1 - b)`,
then `a ≤ b`. -/
private lemma le_of_four_mul_one_sub_le {a b : ℝ} (ha : a ≤ 1 / 2) (hb : b ≤ 1 / 2)
    (h : 4 * a * (1 - a) ≤ 4 * b * (1 - b)) : a ≤ b := by
  have hdiff : 0 ≤ 4 * (b - a) * (1 - a - b) := by
    calc 0 ≤ 4 * b * (1 - b) - 4 * a * (1 - a) := sub_nonneg.mpr h
      _ = 4 * (b - a) * (1 - a - b) := by ring
  have hsum : 0 < 1 - a - b ∨ a = b := by
    rcases ( show a + b ≤ 1 by linarith ).lt_or_eq with hlt | heq
    · left; linarith
    · right; linarith
  rcases hsum with hpos | rfl
  · nlinarith
  · exact le_refl a

/-- **(S6) Cell linkage** holds for all ten cells ((M) Lemma 9.5 (S6), l. 2415-2416; Lemma 9.13, l. 3155-3156). -/
theorem linkageCell_cell (k : Fin 10) : LinkageCell (cell k) := by
  intro ρ ⟨hρ0, hρ1, hr0, hr1⟩
  have hsane := cellSane_cell k
  obtain ⟨hc_r0, _, _, _, _, _, _, hd0, hd01, hd1⟩ := hsane
  have hrat := linkage_rat_cell k
  dsimp only at hrat
  set c := cell k
  have h1r0 : (1 : ℝ) < (c.r0 : ℝ) := by exact_mod_cast hc_r0
  have hd01R : (c.d0 : ℝ) < (c.d1 : ℝ) := by exact_mod_cast hd01
  have hd1_le : (c.d1 : ℝ) ≤ 1 / 2 := by
    have : (c.d1 : ℝ) < ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hd1
    push_cast at this
    exact this.le
  have hd0_le : (c.d0 : ℝ) ≤ 1 / 2 := hd01R.le.trans hd1_le
  have hδ_le : (1 - ρ) / 2 ≤ 1 / 2 := by linarith
  have hs_eq : (Spec.D ρ ^ 2 - 1) ^ 2 = 1 - ρ ^ 2 := by
    rw [sq_D_sub_one, Real.sq_sqrt (by nlinarith)]
  have hs_lo : ((c.r0 : ℝ) ^ 2 - 1) ^ 2 ≤ (Spec.D ρ ^ 2 - 1) ^ 2 := by
    apply pow_le_pow_left₀ (by nlinarith)
    nlinarith
  have hs_hi : (Spec.D ρ ^ 2 - 1) ^ 2 ≤ ((c.r1 : ℝ) ^ 2 - 1) ^ 2 := by
    have : 0 ≤ Spec.D ρ ^ 2 - 1 := by nlinarith
    apply pow_le_pow_left₀ this
    nlinarith [D_nonneg ρ]
  have hrat1 : 4 * (c.d0 : ℝ) * (1 - (c.d0 : ℝ)) ≤ ((c.r0 : ℝ) ^ 2 - 1) ^ 2 := by
    exact_mod_cast hrat.1
  have hrat2 : ((c.r1 : ℝ) ^ 2 - 1) ^ 2 ≤ 4 * (c.d1 : ℝ) * (1 - (c.d1 : ℝ)) := by
    exact_mod_cast hrat.2
  have hδ4 : 4 * ((1 - ρ) / 2) * (1 - (1 - ρ) / 2) = 1 - ρ ^ 2 := four_delta_mul_one_sub ρ
  constructor
  · apply le_of_four_mul_one_sub_le hd0_le hδ_le
    linarith
  · apply le_of_four_mul_one_sub_le hδ_le hd1_le
    linarith

/-- `D(R_old) = 11139 / 10000 = (cell 0).r0` ((C) Prop. `induction`, l. 444; `Spec.R_old`). -/
theorem D_R_old : Spec.D Spec.R_old = (cell0.r0 : ℝ) := by
  unfold Spec.D Spec.R_old cell0
  push_cast
  have h1 : 0 ≤ 1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 := by norm_num
  have h2 : 0 ≤ (11139 / 10000 : ℝ) ^ 2 - 1 := by norm_num
  rw [Real.sq_sqrt h1, show 1 - (1 - ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2) =
    ((11139 / 10000 : ℝ) ^ 2 - 1) ^ 2 by ring, Real.sqrt_sq h2,
    show 1 + ((11139 / 10000 : ℝ) ^ 2 - 1) = (11139 / 10000 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

/-- `D(13 / 25) ≤ 13635 / 10000 = (cell 9).r1` ((M) Table 2, l. 2376; Lemma 9.13, l. 3157-3160). -/
theorem D_13_25_le : Spec.D (13 / 25) ≤ (cell9.r1 : ℝ) := by
  unfold Spec.D cell9
  push_cast
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have : Real.sqrt (1 - (13 / 25 : ℝ) ^ 2) ≤ (13635 / 10000 : ℝ) ^ 2 - 1 := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  linarith

/-- Any `r ∈ [(cell 0).r0, (cell 9).r1]` belongs to `[(cell k).r0, (cell k).r1]` for some `k : Fin 10`. -/
private lemma exists_cell_of_r_mem {r : ℝ} (hlo : (cell0.r0 : ℝ) ≤ r) (hhi : r ≤ (cell9.r1 : ℝ)) :
    ∃ k : Fin 10, ((cell k).r0 : ℝ) ≤ r ∧ r ≤ ((cell k).r1 : ℝ) := by
  by_cases h0 : r ≤ (cell0.r1 : ℝ)
  · exact ⟨0, hlo, h0⟩
  by_cases h1 : r ≤ (cell1.r1 : ℝ)
  · exact ⟨1, le_of_not_ge h0, h1⟩
  by_cases h2 : r ≤ (cell2.r1 : ℝ)
  · exact ⟨2, le_of_not_ge h1, h2⟩
  by_cases h3 : r ≤ (cell3.r1 : ℝ)
  · exact ⟨3, le_of_not_ge h2, h3⟩
  by_cases h4 : r ≤ (cell4.r1 : ℝ)
  · exact ⟨4, le_of_not_ge h3, h4⟩
  by_cases h5 : r ≤ (cell5.r1 : ℝ)
  · exact ⟨5, le_of_not_ge h4, h5⟩
  by_cases h6 : r ≤ (cell6.r1 : ℝ)
  · exact ⟨6, le_of_not_ge h5, h6⟩
  by_cases h7 : r ≤ (cell7.r1 : ℝ)
  · exact ⟨7, le_of_not_ge h6, h7⟩
  by_cases h8 : r ≤ (cell8.r1 : ℝ)
  · exact ⟨8, le_of_not_ge h7, h8⟩
  exact ⟨9, le_of_not_ge h8, hhi⟩

/-- **(S6) Coverage** ((M) Lemma 9.5 (S6), l. 2416-2419; Lemma 9.13, l. 3156-3160; (C) Prop. `induction`,
l. 444-450): every `ρ ∈ [13/25, R_old]` belongs to one of the ten cells. -/
theorem cells_cover {ρ : ℝ} (hlo : 13 / 25 ≤ ρ) (hhi : ρ ≤ Spec.R_old) :
    ∃ k : Fin 10, InCell (cell k) ρ := by
  have hR_lt_one : Spec.R_old < 1 := by
    unfold Spec.R_old
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hρ0 : 0 < ρ := by linarith
  have hρ1 : ρ < 1 := hhi.trans_lt hR_lt_one
  have hDr_lo : (cell0.r0 : ℝ) ≤ Spec.D ρ := by
    rw [← D_R_old]
    exact D_antitoneOn ⟨hρ0.le, hρ1.le⟩ ⟨by linarith, hR_lt_one.le⟩ hhi
  have hDr_hi : Spec.D ρ ≤ (cell9.r1 : ℝ) := by
    refine (D_antitoneOn ⟨by norm_num, by norm_num⟩ ⟨hρ0.le, hρ1.le⟩ hlo).trans D_13_25_le
  obtain ⟨k, hk0, hk1⟩ := exists_cell_of_r_mem hDr_lo hDr_hi
  exact ⟨k, hρ0, hρ1, hk0, hk1⟩

end QStab.Sec9
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# Certificate interface for the three-coordinate base case (S4) ((M) Section 9.7.3, Lemma 9.11, Remark 9.12)

For each of the ten cells `cell k`, the interval certificate (target of task C-B3; `induction.py`, `base`,
l. 352-379) certifies `baseReduced_cell`: for every `r ∈ [r₀, r₁]` and each of the seven representative
functions on `{-1, 1}³` (the six biased up-sets and `Maj₃`), `E G((1 + T_ρ f)/2) > (r - 1) B̂(E f)`.
Combined with (M) Lemma 9.11 (`baseCase_of_reduced`), this yields `baseCase_cell : BaseCase (cell k)` ((S4)).

Proof of `baseReduced_cell` (task C-B3): the gap `E G((1 + T_ρ f)/2) - (r - 1) B̂(E f)` is the generic formula
`QStab.Sec9.CB3.baseGap` (`QStab/Cert/BaseExpr.lean`) at the real arithmetic (`QStab/Cert/BaseBridge.lean`,
`baseGap_real_eq`), and it is positive on every cell by kernel-checked interval certificates
(`QStab/Cert/BaseIv.lean`, `BaseData0..9.lean`, soundness `BaseSound.lean`, assembly `BaseCells.lean`, `gapPos`).

Paper references:
* `refs/M/qstability_below_one_v6.txt` lines 3050-3148.
* `refs/check/corrections_and_improvements.tex` lines 477-482.
* `refs/check/programs/induction.py` lines 346-379.
-/

namespace QStab.Sec9

universe u

/-- **Reduced base-case certificate** (target of task C-B3; (M) Lemma 9.11 (9.29) and Remark 9.12,
l. 3051-3148; (C) Prop. `induction`, l. 477-482; `induction.py`, `base`, l. 352-379):
`BaseReduced (cell k)` holds for all ten cells. -/
theorem baseReduced_cell (k : Fin 10) : BaseReduced (cell k) := by
  intro r hr0 hr1 idx
  have h := CB3.gapPos k idx r hr0 hr1
  rw [CB3.baseGap_real_eq] at h
  exact sub_pos.mp h

/-- **(S4) Base case** holds for all ten cells, by Lemma 9.11 (`baseCase_of_reduced`) and `baseReduced_cell`
((M) l. 3051-3078). -/
theorem baseCase_cell (k : Fin 10) : BaseCase.{u} (cell k) :=
  baseCase_of_reduced (cellSane_cell k) (baseReduced_cell k)

end QStab.Sec9
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# Kernel-checkable Bernstein certificate engine for (S2) and (S3) — computational part (task C-B2)

Core-only (no Mathlib) definitions evaluated by `decide +kernel` in the certificate files
`QStab/Cert/ClosureCertK.lean`; their real-number semantics are proved in `QStab/Cert/ClosureSound.lean`.

Pipeline for a bivariate integer polynomial `P(m', x')` (power basis, `P : List (List Int)`, outer index = power of
`x'`, inner index = power of `m'`) and a trapezoid `(a, h, c₀, e)` (scaled coordinates `m' = 16 m`, `x' = 16 x`):

1. `substRows`: power-basis coefficients of `Q(u, v) = P(a + h u, v (c₀ + e u))`;
2. `toB2`: homogeneous (unnormalised) Bernstein coefficients of `Q` of bidegree `(N, K)` on `[0, 1]²`;
3. `checkT`: positivity of all coefficients after the de Casteljau-type halvings prescribed by a split tree.

The hot loops are written with the recursors `List.rec` / `Nat.rec` directly (rather than structural recursion
compiled through `brecOn`) because this is several times cheaper for the kernel; all definitions are therefore
`noncomputable` (they are only ever evaluated by the kernel). Only integer additions and multiplications occur; the
power-to-Bernstein conversion and the halvings use additions only (Horner-type elevation passes).

Paper references: `refs/M/qstability_below_one_v6.txt` l. 2949-3048 (Lemma 9.9, Remark 9.10);
`refs/check/programs/induction.py` l. 266-344 (`bernstein`, `subdivide`, `positive`, `closure`).
-/

namespace QStab.Sec9.CB2

/-! ## Generic list combinators -/

/-- Pointwise sum of two lists with zero padding (the shorter list is padded). -/
noncomputable def ladd {α : Type} (add : α → α → α) : List α → List α → List α :=
  @List.rec α (fun _ => List α → List α) (fun q => q)
    (fun a p ih q => @List.casesOn α (fun _ => List α) q (a :: p) (fun b q' => add a b :: ih q'))

/-- `List.map` via the recursor. -/
noncomputable def lmap {α β : Type} (f : α → β) : List α → List β :=
  @List.rec α (fun _ => List β) [] (fun a _ ih => f a :: ih)

/-- Left fold via the recursor: `lfoldl f l b = f (… (f b l₀) …) lₙ`. -/
noncomputable def lfoldl {α β : Type} (f : β → α → β) : List α → β → β :=
  @List.rec α (fun _ => β → β) (fun b => b) (fun a _ ih b => ih (f b a))

/-- Right fold via the recursor: `lfoldr f b l = f l₀ (f l₁ (… (f lₙ b)))`. -/
noncomputable def lfoldr {α β : Type} (f : α → β → β) (b : β) : List α → β :=
  @List.rec α (fun _ => β) b (fun a _ ih => f a ih)

/-- `n`-fold iteration via the recursor. -/
noncomputable def iterN {β : Type} (f : β → β) (n : Nat) : β → β :=
  @Nat.rec (fun _ => β → β) (fun b => b) (fun _ ih b => ih (f b)) n

/-! ## Homogeneous elevation passes (generic coefficients) -/

/-- Elevation-and-push pass: for `R = [r₀, …, r_{k-1}]`,
`epGo add c R p = [r₀ + p, r₁ + r₀, …, r_{k-1} + r_{k-2}, c + r_{k-1}]`,
i.e. (with `p = 0`) the homogeneous coefficients of `(s + t) R + c sᵏ`. -/
noncomputable def epGo {α : Type} (add : α → α → α) (c : α) : List α → α → List α :=
  @List.rec α (fun _ => α → List α) (fun p => [add c p]) (fun r _ ih p => add r p :: ih r)

/-- Power basis to homogeneous Bernstein basis of degree `length - 1`
(`Σ cᵢ uⁱ = Σ dᵢ uⁱ (1 - u)^{n-i}`), by Horner-type elevation (additions only). -/
noncomputable def toBL {α : Type} (add : α → α → α) (z : α) (p : List α) : List α :=
  lfoldl (fun R c => epGo add c R z) p []

/-- Left-halving pass: `slGo add dbl d H p = [2h₀ + p, 2h₁ + h₀, …, 2h_{k-1} + h_{k-2}, d + h_{k-1}]`,
i.e. (with `p = 0`) the coefficients of `(s + 2t) H + d sᵏ`. -/
noncomputable def slGo {α : Type} (add : α → α → α) (dbl : α → α) (d : α) : List α → α → List α :=
  @List.rec α (fun _ => α → List α) (fun p => [add d p]) (fun h _ ih p => add (dbl h) p :: ih h)

/-- Left half: the homogeneous coefficients of `D(s, s + 2t)` (degree preserved). -/
noncomputable def subL {α : Type} (add : α → α → α) (dbl : α → α) (z : α) (l : List α) : List α :=
  lfoldl (fun H d => slGo add dbl d H z) l []

/-- Right-halving inner pass: `srGo add dbl G p = [g₀ + 2p, g₁ + 2g₀, …, g_{k-1} + 2g_{k-2}, 2g_{k-1}]`. -/
noncomputable def srGo {α : Type} (add : α → α → α) (dbl : α → α) : List α → α → List α :=
  @List.rec α (fun _ => α → List α) (fun p => [dbl p]) (fun g _ ih p => add g (dbl p) :: ih g)

/-- Right-halving step: the coefficients of `(2s + t) G + d t^{k}` for `G` of length `k`. -/
noncomputable def srStart {α : Type} (add : α → α → α) (dbl : α → α) (d : α) (G : List α) : List α :=
  @List.casesOn α (fun _ => List α) G [d] (fun g rest => add g d :: srGo add dbl rest g)

/-- Right half: the homogeneous coefficients of `D(2s + t, t)` (degree preserved). -/
noncomputable def subR {α : Type} (add : α → α → α) (dbl : α → α) (l : List α) : List α :=
  lfoldr (fun d G => srStart add dbl d G) [] l

/-! ## Integer polynomials in the power basis -/

/-- 1D sum. -/
noncomputable def padd : List Int → List Int → List Int := ladd Int.add

/-- 1D scalar multiple. -/
noncomputable def psmul (c : Int) : List Int → List Int := lmap (Int.mul c)

/-- 1D product (convolution); `pmul p [] = []`. -/
noncomputable def pmul (p q : List Int) : List Int :=
  @List.casesOn Int (fun _ => List Int) q []
    (fun _ _ => @List.rec Int (fun _ => List Int) [] (fun a _ ih => padd (psmul a q) (0 :: ih)) p)

/-- 2D sum. -/
noncomputable def qadd : List (List Int) → List (List Int) → List (List Int) := ladd padd

/-- 2D scalar multiple. -/
noncomputable def qsmul (c : Int) : List (List Int) → List (List Int) := lmap (psmul c)

/-- 2D product; `qmul P [] = []`. -/
noncomputable def qmul (P Q : List (List Int)) : List (List Int) :=
  @List.casesOn (List Int) (fun _ => List (List Int)) Q []
    (fun _ _ => @List.rec (List Int) (fun _ => List (List Int)) []
      (fun r _ ih => qadd (lmap (pmul r) Q) ([] :: ih)) P)

/-- `Σ_{i < n} f i` for a sum operation `add` with zero `z` (mirrors `Finset.sum_range_succ`). -/
def sumN {β : Type} (add : β → β → β) (z : β) : Nat → (Nat → β) → β
  | 0, _ => z
  | n + 1, f => add (sumN add z n f) (f n)

/-- The monomial `m'^p x'^q` as a 2D power-basis polynomial. -/
def mono2 (p q : Nat) : List (List Int) := List.replicate q [] ++ [List.replicate p 0 ++ [1]]

/-- Binomial coefficients (same recursion as Mathlib's `Nat.choose`). -/
def chooseI : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseI n k + chooseI n (k + 1)

/-! ## Cell polynomials in scaled coordinates `m' = S m`, `x' = S x` -/

/-- Integer cell data: `r₀ = R0/10⁴`, `r₁ = R1/10⁴`, `α = Al/10³`, `Λ = La/10³`, `μ = Mu/10⁵`,
`coef = [10⁹ c₁, …, 10⁹ c₁₂]`. -/
structure CI where
  R0 : Int
  R1 : Int
  Al : Int
  La : Int
  Mu : Int
  coef : List Int

/-- `10⁹ c_j` (`c₀ = 1`). -/
def pcoefI (ci : CI) (j : Nat) : Int :=
  if j = 0 then 1000000000 else if j ≤ 12 then ci.coef.getD (j - 1) 0 else 0

/-- `10⁹ b_k`, `b_k = c_k - c_{k-2}` (coefficients of `B̂ = (1 - m²) P̂`). -/
def bcoefI (ci : CI) (k : Nat) : Int :=
  pcoefI ci k - if 2 ≤ k then pcoefI ci (k - 2) else 0

/-- `10⁹ S^{14-k} b_k`. -/
def bS (ci : CI) (S : Int) (k : Nat) : Int := bcoefI ci k * S ^ (14 - k)

/-- `10⁹ S¹³ C(m'/S, x'/S)` ((M) (9.11); `Cc`). -/
noncomputable def Cpoly (ci : CI) (S : Int) : List (List Int) :=
  sumN qadd [] 15 fun k => qsmul (bS ci S k) (sumN qadd [] (k + 1) fun j =>
    if j % 2 = 1 then qsmul (chooseI k j) (mono2 (k - j) (j - 1)) else [])

/-- `10⁹ S¹² A(m'/S, x'/S)` ((M) (9.11); `Ac`). -/
noncomputable def Apoly (ci : CI) (S : Int) : List (List Int) :=
  qsmul (-1) (sumN qadd [] 15 fun k => qsmul (bS ci S k) (sumN qadd [] (k + 1) fun j =>
    if 2 ≤ j ∧ j % 2 = 0 then qsmul (chooseI k j) (mono2 (k - j) (j - 2)) else []))

/-- `10⁹ S¹⁴ B̂(m'/S)`. -/
noncomputable def Bpoly (ci : CI) (S : Int) : List (List Int) :=
  sumN qadd [] 15 fun k => qsmul (bS ci S k) (mono2 k 0)

/-- `10⁹ S¹² P̂(m'/S)` (profile, (M) (9.9)). -/
noncomputable def Ppoly (ci : CI) (S : Int) : List (List Int) :=
  sumN qadd [] 13 fun j => qsmul (pcoefI ci j * S ^ (12 - j)) (mono2 j 0)

/-- `6540 · 10⁹ S¹³ (1 - ((r - 1)/L_G) C)` for `r = R/10⁴` (`J₁` for `R = R1`). -/
noncomputable def Jpoly (S R : Int) (C : List (List Int)) : List (List Int) :=
  qadd [[6540 * 1000000000 * S ^ 13]] (qsmul (-(R - 10000)) C)

/-- `6540² · 10³¹ S²⁶ V(r)` for `r = R/10⁴` (`Vend`, (M) Lemma 9.9). -/
noncomputable def Vpoly (ci : CI) (S R : Int) (B C A : List (List Int)) : List (List Int) :=
  qadd (qsmul (ci.Mu * (10000 + R) ^ 2) (qmul (Jpoly S R C) (Jpoly S R C)))
    (qsmul (-(10000000000 * 6540 ^ 2)) (qmul A
      (qadd (qadd (qsmul 1000 B) (qsmul (2 * ci.Al - 1000) (qmul [[], [1]] C)))
        (qsmul (ci.La - 1000) (qmul [[], [], [1]] A)))))

/-! ## Trapezoid substitution `m' = a + h u`, `x' = v (c₀ + e u)` -/

/-- `mlGo a h R p`: coefficients of `(a + h u) R + h p` (power basis). -/
noncomputable def mlGo (a h : Int) : List Int → Int → List Int :=
  @List.rec Int (fun _ => Int → List Int) (fun p => [Int.mul h p])
    (fun r _ ih p => Int.add (Int.mul a r) (Int.mul h p) :: ih r)

/-- Horner step: coefficients of `(a + h u) R + c`. -/
noncomputable def tsGo (a h c : Int) (R : List Int) : List Int :=
  @List.casesOn Int (fun _ => List Int) R [c] (fun r rest => Int.add c (Int.mul a r) :: mlGo a h rest r)

/-- Taylor shift `p(m') ↦ p(a + h u)` (power basis). -/
noncomputable def taylor (a h : Int) (p : List Int) : List Int :=
  lfoldr (tsGo a h) [] p

/-- Row `q` of the substituted polynomial: `(c₀ + e u)^q p_q(a + h u)`. -/
noncomputable def substRows (a h c0 e : Int) : List (List Int) → Nat → List (List Int) :=
  @List.rec (List Int) (fun _ => Nat → List (List Int)) (fun _ => [])
    (fun r _ ih k => iterN (fun R => mlGo c0 e R 0) k (taylor a h r) :: ih (k + 1))

/-! ## Bernstein conversion, dimension checks and split trees -/

/-- Pad a list with zeros to length `N + 1`. -/
def padTo (N : Nat) (r : List Int) : List Int := r ++ List.replicate (N + 1 - r.length) 0

/-- 2D Bernstein coefficients of bidegree `(N, K)` (rows = powers / Bernstein indices of `v`). -/
noncomputable def toB2 (N K : Nat) (Q : List (List Int)) : List (List Int) :=
  toBL (ladd Int.add) []
    (lmap (fun r => toBL Int.add 0 (padTo N r)) Q ++ List.replicate (K + 1 - Q.length) [])

/-- Doubling of an integer row. -/
noncomputable def dblRow (r : List Int) : List Int := lmap (fun x => Int.add x x) r

/-- `Int` positivity test. -/
def isPos (a : Int) : Bool :=
  match a with
  | .ofNat (_ + 1) => true
  | _ => false

/-- All rows of `G` have length `N + 1` and there are `K + 1` rows. -/
def dimsOK (N K : Nat) (G : List (List Int)) : Bool :=
  G.length == K + 1 && G.all (fun r => r.length == N + 1)

/-- `Q` has at most `K + 1` rows, each of length at most `N + 1`. -/
def dimsLe (N K : Nat) (Q : List (List Int)) : Bool :=
  Nat.ble Q.length (K + 1) && Q.all (fun r => Nat.ble r.length (N + 1))

/-- A split tree: `su` halves the `u`-interval (inner index), `sv` halves the `v`-interval (outer index). -/
inductive STree
  | leaf
  | su (l r : STree)
  | sv (l r : STree)

/-- Positivity of all Bernstein coefficients after the halvings prescribed by the tree. -/
noncomputable def checkT (N K : Nat) : STree → List (List Int) → Bool
  | .leaf, G => dimsOK N K G && G.all (fun r => r.all isPos)
  | .su l r, G => dimsOK N K G &&
      (checkT N K l (lmap (subL Int.add (fun x => Int.add x x) 0) G) &&
        checkT N K r (lmap (subR Int.add (fun x => Int.add x x)) G))
  | .sv l r, G => dimsOK N K G &&
      (checkT N K l (subL (ladd Int.add) dblRow [] G) && checkT N K r (subR (ladd Int.add) dblRow G))

/-- The certificate check of `P > 0` on the trapezoid `(a, h, c₀, e)` with split tree `t`. -/
noncomputable def checkPT (N K : Nat) (P : List (List Int)) (a h c0 e : Int) (t : STree) : Bool :=
  dimsLe N K (substRows a h c0 e P 0) && checkT N K t (toB2 N K (substRows a h c0 e P 0))

/-- Check a list of trapezoids `(a, h, c₀, e, tree)` for the same polynomial. -/
noncomputable def checkTraps (N K : Nat) (P : List (List Int)) :
    List (Int × Int × Int × Int × STree) → Bool
  | [] => true
  | (a, h, c0, e, t) :: rest => checkPT N K P a h c0 e t && checkTraps N K P rest

/-! ## The cell polynomials certified in `ClosureCertK.lean` (scale `S = 16`) -/

/-- `10⁹ 16¹² P̂(m'/16)`. -/
noncomputable def PP (ci : CI) : List (List Int) := Ppoly ci 16

/-- `6540 · 10⁹ 16¹³ J₁(m'/16, x'/16)`. -/
noncomputable def J1P (ci : CI) : List (List Int) := Jpoly 16 ci.R1 (Cpoly ci 16)

/-- `6540² · 10³¹ 16²⁶ V₀(m'/16, x'/16)`. -/
noncomputable def V0P (ci : CI) : List (List Int) :=
  Vpoly ci 16 ci.R0 (Bpoly ci 16) (Cpoly ci 16) (Apoly ci 16)

/-- `6540² · 10³¹ 16²⁶ V₁(m'/16, x'/16)`. -/
noncomputable def V1P (ci : CI) : List (List Int) :=
  Vpoly ci 16 ci.R1 (Bpoly ci 16) (Cpoly ci 16) (Apoly ci 16)

/-! ## Integer data of the ten cells (`induction.py`, `ROWS`, `COEFS`; `QStab.Sec9.cell0` … `cell9`) -/

/-- Cell 0. -/
def ci0 : CI := ⟨11139, 11270, 681, 1091, 20414, [264670981, 228606882, -5719068, 89920525, 1152315223,
  -812498686, -3429772965, 4540961293, 4303981751, -6904162262, -1667199233, 3615317480]⟩
/-- Cell 1. -/
def ci1 : CI := ⟨11270, 11550, 667, 1127, 20498, [285332075, 224439952, 48108221, 230688361, 757734549,
  -1066550367, -2141352413, 4407304257, 2720213240, -6302691559, -964876438, 3291007765]⟩
/-- Cell 2. -/
def ci2 : CI := ⟨11550, 12000, 634, 1248, 20755, [328079478, 204663299, 145262260, 710739422, 57069301,
  -2495675384, 366988746, 6137658204, -675712181, -6926286156, 670919798, 3251353580]⟩
/-- Cell 3. -/
def ci3 : CI := ⟨12000, 12600, 609, 1227, 20877, [408490111, 258943480, 145052956, 552585619, 188894730,
  -1676807553, 484719146, 4652531082, -1143338639, -5626654164, 1096119584, 2912417237]⟩
/-- Cell 4. -/
def ci4 : CI := ⟨12600, 13050, 577, 1226, 20991, [480803907, 341086560, 248731597, 429456150, -138236335,
  -1066535258, 1865641547, 3921619034, -3254130389, -5472990391, 2398894516, 3273669600]⟩
/-- Cell 5. -/
def ci5 : CI := ⟨13050, 13330, 559, 1207, 21050, [527048118, 399019768, 352504423, 420696519, -438787892,
  -909118217, 2926976775, 3903778879, -4732003696, -5733790294, 3317057392, 3658212902]⟩
/-- Cell 6. -/
def ci6 : CI := ⟨13330, 13500, 538, 1218, 21128, [552295655, 432433998, 383845433, 370082405, -406372575,
  -479870138, 2968547181, 2978238071, -4895357858, -4816778242, 3552162501, 3436627211]⟩
/-- Cell 7. -/
def ci7 : CI := ⟨13500, 13560, 524, 1227, 21161, [564695852, 449919573, 392577756, 346962528, -300565912,
  -213264491, 2694153254, 2290986335, -4537947575, -3981628016, 3438529936, 3113854368]⟩
/-- Cell 8. -/
def ci8 : CI := ⟨13560, 13610, 519, 1229, 21160, [570057005, 456345581, 393192664, 336942586, -247489835,
  -106651842, 2548375382, 2007949555, -4352099493, -3635024282, 3376964421, 2981241909]⟩
/-- Cell 9. -/
def ci9 : CI := ⟨13610, 13635, 515, 1231, 21156, [573657000, 461015649, 394068223, 334003193, -201710554,
  -47723910, 2418076060, 1842081436, -4184364350, -3417715265, 3319712332, 2897080115]⟩

end QStab.Sec9.CB2


