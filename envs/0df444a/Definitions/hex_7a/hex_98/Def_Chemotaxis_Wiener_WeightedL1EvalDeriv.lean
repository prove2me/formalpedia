-- Prove2me | Definitions.hex_7a.hex_98.Def_Chemotaxis_Wiener_WeightedL1EvalDeriv
-- name    : Chemotaxis_Wiener_WeightedL1EvalDeriv
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:35:45.795524+00:00
-- url     : https://prove2.me/theorems/7a987f21-e0fc-566e-b5fe-8a082fc724ad
-- title:
--   Fourier Differentiation and Inclusion into the Unweighted Space
-- statement:
--   For every $r\in\mathbb N$, define the Fourier derivative from $A^{r+1}$ to $A^r$. For every $s\in\mathbb N$, define the inclusion from $A^s$ to $A^0$ by retaining every coefficient. On the period-two Fourier scale these maps are given by
--   $$
--   (Da)_n=i\pi n a_n,\qquad (\iota_s a)_n=a_n,\qquad n\in\mathbb Z.
--   $$
--   The auxiliary membership facts ensure that the resulting sequences lie in the stated target spaces.
--
--   The derivative represents one spatial differentiation on the coefficient scale, while the inclusion makes weighted sequences available for unweighted Fourier synthesis.
-- source:
--   Chemotaxis/Wiener/WeightedL1EvalDeriv.lean, lines 44-53, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_63.hex_43.Def_Chemotaxis_Wiener_WeightedL1Algebra
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Chemotaxis.Wiener
namespace WA
/-- The Fourier derivative `(a_n) ↦ (iπn·a_n)` bundled `WA (r+1) → WA r`
(membership closure `memW_wDeriv`). -/
def wD {r : ℕ} (a : WA (r + 1)) : WA r := ⟨wDeriv a.toFun, memW_wDeriv a.mem⟩
@[simp] theorem wD_toFun {r : ℕ} (a : WA (r + 1)) : (wD a).toFun = wDeriv a.toFun := rfl
/-- The inclusion `WA s → WA 0` (membership drops by `mem0`). -/
def toZero {s : ℕ} (a : WA s) : WA 0 := ⟨a.toFun, mem0 a⟩
@[simp] theorem toZero_toFun {s : ℕ} (a : WA s) : (toZero a).toFun = a.toFun := rfl
end WA
end Chemotaxis.Wiener
end
end


