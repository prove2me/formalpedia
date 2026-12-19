-- Prove2me | Definitions.hex_f4.hex_0b.Def_XQ9E801V
-- name    : XQ9E801V
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T10:07:00.63549+00:00
-- url     : https://prove2.me/theorems/f40bc412-a2e7-58d9-8c21-1ded4e276cb8

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_b5.hex_76.Def_YuQ9_E799
import Definitions.hex_1e.hex_7d.Def_YuQ9_E798
/-!
# XQ9E801V: a reduced port, cut from the published body of the source module.
#
# ATG mechanism (Arithmetic Tensor Geometry, transplanted to the Lean import graph):
#   * restriction to a face   -- only the declarations the consumer actually
#     uses are carried, plus the private helpers their bodies need;
#   * construct-don-t-store   -- the carried declarations are copied verbatim;
#     the source module is never re-stored wholesale;
#   * local map / renaming    -- every public declaration carries the suffix
#     V, so the port cannot collide with the published original
#     held by the platform base environment;
#   * two-error certificate   -- the statements are identical up to the rename
#     map (exactness), and the dropped declarations are enumerated together
#     with the no-leak check (one-sided error).  The certificate is
#     run/port_certificate_XQ9E801V.json.
#
# Price: the import hull of this port is a subset of the hull of the source, so
# the price pi = |hull| * log2(q) cannot increase (ATG: a local linear map cannot
# raise the price; a restriction to a face can only lower it).
-/


/-!
# The five box exclusions of Definitions.Def_YuQ9_E801, cut as a reduced port.

# This module reproduces ONLY the five box-exclusion declarations of the published
# Definitions.Def_YuQ9_E801 (E801 lines 688-775): excl_source_parsevalRV,
# excl_island_khintchineRV, excl_khintchine_tangentRV, excl_refinedRV and excl_stein97RV.
# Their whole dependency cone is Definitions.Def_YuQ9_E798 (the SectionLaw structure with
# S.beta and S.v) and Definitions.Def_YuQ9_E799 / E800 (the Khintchine island, the
# tangent quadratic and the two w^3/2 power bounds).

# Why: Definitions.Def_YuQ9_E801 also imports Definitions.Def_YuQ9_E711 and
# Definitions.Def_YuQ9_E702, which are NOT needed by the exclusions; dropping them
# shrinks the transitive closure of Definitions.Def_XQ9H12 by two modules (28 -> 26),
# which is the difference between a failing and a publishing closure.

# The declarations are renamed with an R suffix so that this port does not clash with the
# fully qualified names of the published Definitions.Def_YuQ9_E801, namely
# YuQ9.Base97.Rows.BonusAndExcl.excl_* .
-/

namespace YuQ9.Base97.Rows

open Finset QStab YuQ9.HC YuQ9.Base97 YuQ9.Base97.Stein

section BonusAndExcl

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (S : SectionLaw ι)

/-- Exclusion (2) `source_parseval`: if `1 < B_lo + V_lo`, no `SectionLaw` exists in the box. -/
theorem excl_source_parsevalRV {B_lo V_lo : ℝ}
    (hBlo : B_lo ≤ S.β) (hVlo : V_lo ≤ S.v) (hexcl : 1 < B_lo + V_lo) : False := by
  linarith [S.β_add_v_le_one]

/-- Exclusion (3) `island_khintchine`: unconditional exclusion via `section_khintchine_island`.
If `w_lo = B_lo² + V_lo > B_hi²` and `s ≤ √w_lo`, `0 < den ≤ √(w_lo (w_lo - B_hi²))`,
`s > κ (1 + B_hi² / den)`, then no `SectionLaw` exists in the box! -/
theorem excl_island_khintchineRV {B_lo B_hi V_lo s den : ℝ}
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
theorem excl_khintchine_tangentRV {B_lo B_hi V_lo C s : ℝ}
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
theorem excl_refinedRV {B_lo B_hi V_lo w_min C0 s : ℝ}
    (hB0 : 0 ≤ B_lo) (hBlo : B_lo ≤ S.β) (hBhi : S.β ≤ B_hi) (hVlo : V_lo ≤ S.v)
    (hw_min : w_min ≤ S.β ^ 2 + S.v) (hdom : B_hi ^ 2 < w_min)
    (hC0 : 1 / Real.sqrt (1 - B_hi ^ 2 / w_min) ≤ C0)
    (hs : 0 ≤ s) (hA : 0 ≤ (3 / 2 : ℝ) * s - kappa)
    (hgap : let cap := kappa * (C0 / 2 - 1 / 8)
      let A := (3 / 2 : ℝ) * s - kappa
      let D := A - cap
      s ^ 3 / 2 < A * V_lo + D * (if 0 ≤ D then B_lo ^ 2 else B_hi ^ 2)) : False :=
  excl_khintchine_tangentRV S hB0 hBlo hBhi hVlo hs hA
    (section_w_pow32_refined S hBhi hw_min hdom hC0) hgap

/-- Concrete Exclusion (5) `stein97`. -/
theorem excl_stein97RV {B_lo B_hi V_lo w_min C0 s : ℝ}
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
  excl_khintchine_tangentRV S hB0 hBlo hBhi hVlo hs hA
    (section_w_pow32_stein97 S hBhi hw_min hdom hC0) hgap

end BonusAndExcl

end YuQ9.Base97.Rows

noncomputable def TS_valV : Fin 7 → ℝ
  | ⟨0, _⟩ => 5 / 8
  | ⟨1, _⟩ => 7 / 10
  | ⟨2, _⟩ => 3 / 4
  | ⟨3, _⟩ => 4 / 5
  | ⟨4, _⟩ => 17 / 20
  | ⟨5, _⟩ => 9 / 10
  | ⟨6, _⟩ => 19 / 20

noncomputable def secIntV (V_lo V_hi : ℝ) (j : ℕ) : ℝ :=
  if V_lo = V_hi then (1 - (j : ℝ)) * V_lo ^ j
  else V_lo ^ j - ((V_hi ^ j - V_lo ^ j) / (V_hi - V_lo)) * V_lo

/-- Convex upper secant bound: for `j ≥ 1` and `0 ≤ V_lo ≤ v ≤ V_hi`,
`v^j ≤ secSlopeV V_lo V_hi j * v + secIntV V_lo V_hi j`. -/
noncomputable def secSlopeV (V_lo V_hi : ℝ) (j : ℕ) : ℝ :=
  if V_lo = V_hi then (j : ℝ) * V_lo ^ (j - 1)
  else (V_hi ^ j - V_lo ^ j) / (V_hi - V_lo)


