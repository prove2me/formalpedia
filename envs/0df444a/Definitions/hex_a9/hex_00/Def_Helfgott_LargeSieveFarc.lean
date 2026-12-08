-- Prove2me | Definitions.hex_a9.hex_00.Def_Helfgott_LargeSieveFarc
-- name    : Helfgott_LargeSieveFarc
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-08T04:59:55.977414+00:00
-- url     : https://prove2.me/theorems/a900f799-05d9-5906-8f3b-d36a5b5af83c
-- title:
--   The Farey arc function F_R, its active moduli m_R, and the character weights kappa, w, S_psi
-- source:
--   TernaryGoldbach/MinorArcs/LargeSieveProof.lean (mR, Farc) and TernaryGoldbach/MinorArcs/LargeSieveWeights.lean (kap), Bombieri.lean (wq, Schar)

import Mathlib
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.Algebra.Squarefree.Basic
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_1a.hex_0c.Def_Helfgott_LargeSieveArcs

open MeasureTheory Set Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace Helfgott

noncomputable def kap (c : ℕ) : ℝ := if Even c then 1 else 2

noncomputable def mR (δ₀ R x : ℝ) (β : ℝ) : ℕ :=
  Nat.findGreatest (fun n : ℕ => (n : ℝ) * |β| * x < δ₀ * R) ⌊2 * R⌋₊

noncomputable def Schar {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, a n * ψ (n : ZMod q) * Complex.exp (2 * Real.pi * Complex.I * ((n : ℝ) * β))

noncomputable def wq (q c : ℕ) : ℝ :=
  if Squarefree (q / c) ∧ Nat.Coprime (q / c) c then (c : ℝ) else 0

noncomputable def Farc (a : ℕ → ℂ) (δ₀ R x β : ℝ) : ℝ :=
  ∑ q ∈ Qset R, if |β| < wrad δ₀ R x q then ∑ b ∈ Bset q, ‖expSum a (((b : ℝ) / q + β : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 else 0

end Helfgott


