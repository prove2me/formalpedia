-- Prove2me | Definitions.hex_0f.hex_3c.Def_SumDifference_ThetaGridClosedForm
-- name    : SumDifference_ThetaGridClosedForm
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:06:43.240503+00:00
-- url     : https://prove2.me/theorems/0f3c2ade-4fa5-4c74-ae88-8c13dcae8f8b
-- title:
--   Theta Grid Closed Form
-- statement:
--   Definitions and structural lemmas for Theta Grid Closed Form, from kleinwaks and contributors (kleinwaks/sum-difference; see pinned Apache-2.0 LICENSE and source headers)'s pinned Improved sum-difference inequalities in abelian groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/kleinwaks/sum-difference/blob/9bd88c1a14ecedc6ecc6d96eb6403a62d9fc0989/SumDifference/ThetaGridClosedForm.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Real
namespace SumsDifferences
namespace GridClosedForm
noncomputable def B (m k : ℕ) : ℝ := ∫ t in (0:ℝ)..1, t ^ m * (1 - t) ^ k * exp t
noncomputable def Z (k : ℕ) : ℝ := B 1 k
def tau (f : ℕ → ℝ) (m : ℕ) : ℝ := m * f 1 - (m - 1) * f 0 - f m
section concave
variable {f : ℕ → ℝ} (hf : ∀ k, f (k + 2) + f k ≤ 2 * f (k + 1))
include hf
end concave
noncomputable def kap : ℝ := (exp 1 - 1) / 24660
noncomputable def Lam : ℝ := exp 1 + 13144 * kap
noncomputable def Nin : ℝ := 1 + 21512 * kap
section sym
variable {h : ℕ → ℕ → ℝ} {L S : ℝ}
  (hsym : ∀ i j, h i j = h j i)
  (hcx : ∀ i j, h (i + 2) j + h i j ≤ 2 * h (i + 1) j)
  (hlk : ∀ j, L + h 0 j ≤ h 1 j + h 0 (j + 1))
variable (hs : h 1 1 ≤ S)
  (hstar : 22882 * L ≤ 5820 * S + 8694 * h 1 1 + 23290 * h 0 1 + 1370 * h 0 2)
end sym
end GridClosedForm
end SumsDifferences
end


