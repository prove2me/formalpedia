-- Prove2me | Definitions.hex_5f.hex_d4.Def_Chemotaxis_Paper2_IntervalTruncatedFluxC2Bounds
-- name    : Chemotaxis_Paper2_IntervalTruncatedFluxC2Bounds
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:33.355064+00:00
-- url     : https://prove2.me/theorems/5fd4465d-f7e7-528a-92f0-ba1c48dba3f0
-- title:
--   Power bounds and first derivatives of the chemical-gradient factor
-- statement:
--   For real $A\ge1$ and $e\le0$, the auxiliary power bound is $0\le A^e\le1$. Thus $|vA^e|\le K_1$ whenever $|v|\le K_1$. If $\beta\ge0$, the same assumptions on $A$ and $v$ give $|(-\beta)A^{-\beta-1}v|\le\beta K_1$. The power bound applies to the exponents $-\beta$, $-\beta-1$, and $-\beta-2$ when $\beta\ge0$. Define $h=(1+R)^{-\beta}$ and $g=R'h$. At a point where $1+R\ge1$, the pointwise derivative of $R$ gives the first identity below, and the additional pointwise derivative of $R'$ gives the second. Neither identity requires $\beta\ge0$.
--   $$
--   h'=-\beta(1+R)^{-\beta-1}R',\qquad g'=R''(1+R)^{-\beta}-\beta(1+R)^{-\beta-1}(R')^2.
--   $$
--
--   The denominator floor controls the reciprocal powers without a smallness restriction on $R$. The two identities specify the terms that enter first-derivative estimates for the chemical-gradient factor.
-- source:
--   Chemotaxis/Paper2/IntervalTruncatedFluxC2Bounds.lean, lines 24-93, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper2.TruncatedFluxC2Bounds
open Real
/-- **Denominator power membership.** For `A ≥ 1` and a nonpositive exponent
`e ≤ 0`, `0 ≤ A^e ≤ 1`.  Applied with `A = 1+R ≥ 1` (from `R ≥ 0`) and
`e ∈ {-β, -β-1, -β-2}` (all `≤ 0` when `β ≥ 0`) — the δ-free denominator floor. -/
theorem rpow_nonpos_mem {A e : ℝ} (hA : 1 ≤ A) (he : e ≤ 0) :
    0 ≤ A ^ e ∧ A ^ e ≤ 1 :=
  ⟨Real.rpow_nonneg (by linarith) e, Real.rpow_le_one_of_one_le_of_nonpos hA he⟩
/-- **Chemical-gradient zeroth factor bound** `|g| = |R'·(1+R)^{-β}| ≤ K₁`,
using `0 ≤ (1+R)^{-β} ≤ 1`. -/
theorem chemGrad0_abs_le
    {R' A e K₁ : ℝ} (hA : 1 ≤ A) (he : e ≤ 0) (hR' : |R'| ≤ K₁) :
    |R' * A ^ e| ≤ K₁ := by
  obtain ⟨hp0, hp1⟩ := rpow_nonpos_mem hA he
  have hK₁ : 0 ≤ K₁ := le_trans (abs_nonneg _) hR'
  rw [abs_mul, abs_of_nonneg hp0]
  calc |R'| * A ^ e ≤ K₁ * 1 := by
        apply mul_le_mul hR' hp1 hp0 hK₁
    _ = K₁ := by ring
/-- **First denominator-derivative factor bound** `|h'| = |-β·(1+R)^{-β-1}·R'| ≤ β·K₁`. -/
theorem denom1_abs_le
    {β A R' K₁ : ℝ} (hβ : 0 ≤ β) (hA : 1 ≤ A) (hR' : |R'| ≤ K₁) :
    |(-β) * A ^ (-β - 1) * R'| ≤ β * K₁ := by
  have he : (-β - 1 : ℝ) ≤ 0 := by linarith
  obtain ⟨hp0, hp1⟩ := rpow_nonpos_mem hA he
  have hK₁ : 0 ≤ K₁ := le_trans (abs_nonneg _) hR'
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hβ, abs_of_nonneg hp0]
  calc β * A ^ (-β - 1) * |R'| ≤ β * 1 * K₁ := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp1 hβ) hR' (abs_nonneg _)
        positivity
    _ = β * K₁ := by ring
/-- **Denominator first derivative** `h = (1+R)^{-β}`, `h' = -β·(1+R)^{-β-1}·R'`,
via `HasDerivAt.rpow_const` with `Or.inl (1+R ≠ 0)`. -/
theorem denom0_hasDerivAt
    {β : ℝ} {R R1 : ℝ → ℝ} {x : ℝ}
    (hR0 : HasDerivAt R (R1 x) x) (hden : 1 ≤ 1 + R x) :
    HasDerivAt (fun y => (1 + R y) ^ (-β)) (-β * (1 + R x) ^ (-β - 1) * R1 x) x := by
  have hbase : HasDerivAt (fun y => 1 + R y) (R1 x) x := hR0.const_add 1
  have hbase_pos : (0 : ℝ) < 1 + R x := lt_of_lt_of_le zero_lt_one hden
  have hbase_ne : (1 + R x) ≠ 0 := hbase_pos.ne'
  have h := hbase.rpow_const (p := -β) (Or.inl hbase_ne)
  convert h using 1
  ring
/-- **Chemical-gradient first derivative** `g = R'·h`, `g' = R''·h + R'·h'`,
via `HasDerivAt.mul`. -/
theorem chemGrad_hasDerivAt
    {β : ℝ} {R R1 R2 : ℝ → ℝ} {x : ℝ}
    (hR0 : HasDerivAt R (R1 x) x) (hR1 : HasDerivAt R1 (R2 x) x)
    (hden : 1 ≤ 1 + R x) :
    HasDerivAt (fun y => R1 y * (1 + R y) ^ (-β))
      (R2 x * (1 + R x) ^ (-β)
        + R1 x * (-β * (1 + R x) ^ (-β - 1) * R1 x)) x :=
  hR1.mul (denom0_hasDerivAt (β := β) hR0 hden)
end Chemotaxis.Paper2.TruncatedFluxC2Bounds
end


