-- Prove2me | Definitions.hex_fa.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T13:37:53.665991+00:00
-- url     : https://prove2.me/theorems/fa0632d7-a08f-5014-941a-cf22330d40b8
-- title:
--   Tors Bound Pow
-- statement:
--   Definitions and structural lemmas for Tors Bound Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GeneratorCountTuples/TorsBoundPow.lean

import Mathlib
import Definitions.hex_2c.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_LemmaK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace UpperTheory.V.K
abbrev HGL (L : Type) [Field L] [NumberField L] (N m : ℕ) : Type :=
  groupHomology (Rep.trivial ℤ (GL (Fin N) (𝓞 L)) ℤ) m
abbrev torsHGL (L : Type) [Field L] [NumberField L] (N m : ℕ) : AddSubgroup (HGL L N m) :=
  AddCommGroup.torsion (HGL L N m)
def tBound (C : ℝ) (m N n D : ℕ) : ℝ :=
  Real.exp (C * m * ((n : ℝ) * N) ^ 3 * N * Real.log (2 * (D : ℝ) * ((n : ℝ) * N)))
def TorsBound (C : ℝ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ e : ℕ, 1 ≤ e →
    Finite (torsHGL L (4 * e + 4) (2 * e)) ∧
      Real.log (Nat.card (torsHGL L (4 * e + 4) (2 * e))) ≤
        tBound C (2 * e) (4 * e + 4) (Module.finrank ℚ L) (discr L).natAbs
def TorsBoundPow (C : ℝ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsTotallyComplex L → ∀ e : ℕ, 1 ≤ e →
    Finite (torsHGL L (4 * e + 4) (2 * e)) ∧
      Real.log (Nat.card (torsHGL L (4 * e + 4) (2 * e))) ≤ kBound C e (Module.finrank ℚ L) (discr L).natAbs
end UpperTheory.V.K
end


