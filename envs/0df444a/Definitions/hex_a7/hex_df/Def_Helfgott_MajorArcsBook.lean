-- Prove2me | Definitions.hex_a7.hex_df.Def_Helfgott_MajorArcsBook
-- name    : Helfgott_MajorArcsBook
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T01:25:00.823399+00:00
-- url     : https://prove2.me/theorems/a7df2523-59db-5eed-81aa-a4106619c3c2
-- title:
--   Major-arc skeleton: visible density $\mu^2(q)/\varphi(q)$, arc radius and arc sets
-- statement:
--   Core objects for the major-arc decomposition of Helfgott (14.7): the visible density factor mPhi(q) = mu^2(q)/phi(q), the modulus qt(q) = q for even q and 2q for odd q, the arc radius wrad = delta_0 R/(qt(q) x), the arc arc(delta_0,R,x,q,b) = (b/q - wrad, b/q + wrad), the modulus set Qset(R) = {q >= 1 : qt(q) <= 2R}, and the reduced residue set Bset(q) = {0 <= b < q : gcd(b,q) = 1}.
-- source:
--   Helfgott, https://arxiv.org/abs/1501.05438, (14.7) and Lemma 10.3.1; reference implementation TernaryGoldbach/MinorArcs/LargeSieveArcs.lean, LargeSieveWeights.lean, MajorArcs/SumMuPhi.lean

import Mathlib

open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

/-- Visible density factor `mu^2(q)/phi(q)` (SumMuPhi.lean). -/
noncomputable def mPhi (q : ℕ) : ℝ := (if Squarefree q then (1 : ℝ) else 0) / (Nat.totient q : ℝ)

/-- `q-tilde`: the modulus used for the arc width, `q` if `q` is even and `2q` if odd
(LargeSieveWeights.lean). -/
noncomputable def qt (q : ℕ) : ℕ := if Even q then q else 2 * q

/-- The arc radius `w_q = delta_0 R / (q-tilde * x)` (LargeSieveArcs.lean). -/
noncomputable def wrad (delta₀ R x : ℝ) (q : ℕ) : ℝ := delta₀ * R / (qt q * x)

/-- The arc of modulus `q` around the residue `b/q` (LargeSieveArcs.lean). -/
noncomputable def arc (delta₀ R x : ℝ) (q b : ℕ) : Set ℝ :=
  Set.Ioo ((b : ℝ) / q - wrad delta₀ R x q) ((b : ℝ) / q + wrad delta₀ R x q)

/-- The moduli of the major arcs: `q >= 1` with `q-tilde <= 2R` (LargeSieveArcs.lean). -/
noncomputable def Qset (R : ℝ) : Finset ℕ :=
  (Finset.Icc (1 : ℕ) (Nat.floor (2 * R))).filter (fun q => (qt q : ℝ) ≤ 2 * R)

/-- The reduced residues `0 <= b < q` (LargeSieveArcs.lean). -/
noncomputable def Bset (q : ℕ) : Finset ℕ := (Finset.range q).filter (fun b => Nat.Coprime b q)

end Helfgott


