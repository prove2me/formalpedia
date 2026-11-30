-- Prove2me | Definitions.hex_44.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_LapForms
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T04:53:24.937638+00:00
-- url     : https://prove2.me/theorems/44974207-905f-4269-816f-025b3228b153
-- title:
--   Lap Forms
-- statement:
--   Definitions and structural lemmas for Lap Forms, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/PartialDerivativeMinors/LapForms.lean

import Mathlib
import Definitions.hex_68.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PartialDerivativeMinors_PMinorAff
import Definitions.hex_56.hex_24.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MsMul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace PI.EntAtD.W
open PI.EntAtD MvPolynomial
section LapFormsSec
variable {H : Type} {N0 N1 : ℕ}
def lfo (t : H) (c : ℕ × Fin N1) : PolyXZ H N0 N1 :=
  ∑ a : Fin N0, X (Sum.inl ((false, t), c.1, a)) * X (Sum.inr ((false, t), a, c.2))
def tmL (t : H) (L : List (ℕ × Fin N1)) (h : PolyXZ H N0 N1) : PolyXZ H N0 N1 :=
  (L.map (lfo (N0 := N0) t)).prod * h
def nzc (L : List (ℕ × Fin N1)) : ℕ := (L.map fun c => if c.1 = 0 then 0 else 1).sum
def z0c (L : List (ℕ × Fin N1)) : ℕ := (L.map fun c => if c.1 = 0 then 1 else 0).sum
def Gf (t : H) (f h : PolyXZ H N0 N1) : PolyXZ H N0 N1 :=
  ∑ a : Fin N0, ∑ b : Fin N1,
    pderiv (Sum.inr ((false, t), a, b)) f * pderiv (Sum.inr ((true, t), a, b)) h
def RelL (L' : List (ℕ × Fin N1)) (k' : ℕ) (L : List (ℕ × Fin N1)) (k : ℕ) : Prop :=
  (nzc L' + 1 ≤ nzc L ∧ z0c L' ≤ z0c L ∧ k' ≤ k) ∨
    (nzc L' ≤ nzc L ∧ z0c L' + 1 ≤ z0c L ∧ k' + 1 ≤ k)
def GS (t : H) (L : List (ℕ × Fin N1)) (k : ℕ) : Set (PolyXZ H N0 N1) :=
  {Q | ∃ (L' : List (ℕ × Fin N1)) (h' : PolyXZ H N0 N1) (k' : ℕ), Q = tmL t L' h' ∧
    (∀ a b, pderiv (Sum.inr ((false, t), a, b)) h' = 0) ∧
    SDegD (fun b : Fin N1 => dRow (N0 := N0) t 0 b) k' h' ∧ RelL L' k' L k}
def MS (t : H) (a b : ℕ) : Submodule ℤ (PolyXZ H N0 N1) :=
  Submodule.span ℤ {Q | ∃ L : List (ℕ × Fin N1), Q = tmL t L 1 ∧ nzc L = a ∧ z0c L = b}
end LapFormsSec
end PI.EntAtD.W


