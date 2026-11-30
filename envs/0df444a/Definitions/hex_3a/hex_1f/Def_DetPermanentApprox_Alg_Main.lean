-- Prove2me | Definitions.hex_3a.hex_1f.Def_DetPermanentApprox_Alg_Main
-- name    : DetPermanentApprox_Alg_Main
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:35:49.814087+00:00
-- url     : https://prove2.me/theorems/3a1faa8f-021f-41ac-b933-742e305eec36
-- title:
--   The full permanent approximation algorithm
-- statement:
--   The complete permanent approximation algorithm, as a function of an accuracy parameter $s$.
--
--   For $0<\varepsilon\le1$, $s(\varepsilon)$ is the least integer $s\ge2$ with $2^{-s}\le\varepsilon/4$.
--
--   Given a nonnegative $n\times n$ real matrix $A$, the output `algOut s A` is defined as follows:
--
--   1. If $n=0$ the output is $1$; if $n=1$ it is $A_{11}$.
--   2. Otherwise phase A (`DetPermanentApprox_Alg_Scale`) runs. If the assignment phase fails, the output is $0$.
--   3. Otherwise phase A gives row and column scalings $X,Y$. The scaled matrix $B_{ij}=A_{ij}X_iY_j$ is rounded to $C$ with precision $p=\lceil\log_2(n\cdot n!)\rceil+s$, and phase B (`DetPermanentApprox_Alg_Optimize`) computes $Q=$ `optValue C p s`. The output is
--   $$\frac{Q}{\prod_iX_i\prod_jY_j}.$$
-- source:
--   Dong–Jain, A deterministic (1+ε)^n approximation for the permanent of a nonnegative matrix (STOC 2027 #704), Theorem 1.1 and its proof in Section 4

import Mathlib
import Definitions.hex_1d.hex_8c.Def_DetPermanentApprox_Alg_Scale
import Definitions.hex_f4.hex_ea.Def_DetPermanentApprox_Alg_Optimize

/-!
The complete algorithm used for the main theorem (Theorem 1.1 of Dong–Jain, STOC 2027 #704),
as a function of the accuracy parameter `s` (with `2^{-s} ≤ ε/4`):
`n = 0 ↦ 1`, `n = 1 ↦ A₁₁`; otherwise phase A (scaling, `scaling`), rounding (`roundUp`),
phase B (`optValue`) and unscaling.
-/

namespace DetPermanentApprox.Alg

open DetPermanentApprox.Main
open scoped BigOperators

/-- The accuracy parameter: the least `s ≥ 2` with `2^{-s} ≤ ε/4`. -/
noncomputable def sOf (ε : ℝ) : ℕ :=
  if h : 0 < ε then Nat.find (p := fun s => 2 ≤ s ∧ (1 : ℝ) / 2 ^ s ≤ ε / 4) (by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ε / 4)
      (by norm_num : (1 / 2 : ℝ) < 1)
    exact ⟨k + 2, by omega, by
      calc (1 : ℝ) / 2 ^ (k + 2) ≤ (1 / 2) ^ k := by
            rw [one_div, ← inv_pow, pow_add]; norm_num
        _ ≤ ε / 4 := hk.le⟩)
  else 2

/-- Output of the algorithm with accuracy parameter `s` on a real matrix `A`. -/
noncomputable def algOut (s : ℕ) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if n = 0 then 1 else
  if h1 : n = 1 then A ⟨0, by omega⟩ ⟨0, by omega⟩ else
  match scaling A with
  | none => 0
  | some XY =>
      let p := precision n s
      let C := roundUp (scaleMatrix A XY.1 XY.2) p
      (optValue C p s : ℝ) / ((∏ i, XY.1 i) * ∏ j, XY.2 j)

end DetPermanentApprox.Alg


