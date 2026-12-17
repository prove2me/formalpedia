-- Prove2me | Definitions.hex_d8.hex_ee.Def_SymQStab_Half_HighRhoBoolean
-- name    : SymQStab_Half_HighRhoBoolean
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T14:40:38.724099+00:00
-- url     : https://prove2.me/theorems/d8ee003d-4cfe-538d-a1f1-8fa09e430ac1
-- title:
--   The mission's high-correlation Boolean statements in SymQStab.Spec vocabulary
-- statement:
--   HalfHighRhoBoolean and HalfHighRhoBooleanEq: for balanced Boolean f and 9/10 <= |rho| <= 1, deficit rho f >= 0, and equality holds only for dictators. Derived from the Proved SymQStab.Half.regime4, highRhoBoundedEq and endpointOne.

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Theorems.hex_53.hex_6a.Thm_SymQStab_Half_regime4
import Theorems.hex_69.hex_c8.Thm_SymQStab_Half_highRhoBoundedEq
import Theorems.hex_cd.hex_ae.Thm_SymQStab_Half_endpointOne

/-!
# Card A1 - `SymQStab_Half_HighRhoBoolean`

The mission's own high-correlation Boolean statements, in the mission's own
vocabulary `SymQStab.Spec`:

```
theorem SymQStab.Half.highRhoBoolean   : SymQStab.Spec.HalfHighRhoBoolean
theorem SymQStab.Half.highRhoBooleanEq : SymQStab.Spec.HalfHighRhoBooleanEq
```

These two are **not** on the platform as theorem cards: `SymQStab.Half` has
`highRhoBounded` (Proved) and `highRhoBoundedEq` (Proved) for *bounded*
inputs, and `regime4` (Proved), but the *Boolean*-input pair
`HalfHighRhoBoolean` / `HalfHighRhoBooleanEq` is stated in
`SymQStab.Spec` and proved nowhere.  This card closes that gap.

## Why it is short

The Boolean-input statements follow from the bounded-input ones because a
Boolean `f` is bounded:

* `SymQStab.Half.regime4`      (Proved) - `9/10 ≤ |ρ| < 1 ⇒ 0 ≤ deficit ρ f`
* `SymQStab.Half.highRhoBoundedEq` (Proved) - `9/10 ≤ |ρ| < 1 ⇒
  (deficit ρ f = 0 ↔ IsDictator f)`
* `SymQStab.Half.endpointOne`   (Proved) - the `|ρ| = 1` endpoint, needed
  because `HalfHighRhoBoolean` allows `|ρ| ≤ 1` while `regime4` needs `< 1`.

No transfer lemmas are used: this card stays entirely inside
`SymQStab.Spec`.
-/
set_option autoImplicit false
noncomputable section

namespace SymQStab.Half

/-- A Boolean function is bounded - the one-line bridge from the Boolean
statements to the bounded Proved cards. -/
theorem isBounded_of_isBoolean {N : ℕ} {f : (Fin N → Bool) → ℝ}
    (hf : SymQStab.Spec.IsBoolean f) : SymQStab.Spec.IsBounded f := by
  intro x
  rcases hf x with h | h <;> rw [h] <;> norm_num

/-- **H1a (`HalfHighRhoBoolean`)** - the high-correlation Boolean inequality for
balanced Boolean `f` and `9/10 ≤ |ρ| ≤ 1`. -/
theorem highRhoBoolean : SymQStab.Spec.HalfHighRhoBoolean := by
  intro N f ρ hbal hfB h90 hρ1
  have hbd : SymQStab.Spec.IsBounded f := isBounded_of_isBoolean hfB
  rcases lt_or_eq_of_le hρ1 with hlt1 | heq1
  · exact SymQStab.Half.regime4 N f ρ hbal hbd h90 hlt1
  · exact (SymQStab.Half.endpointOne N f ρ hbal hbd heq1).1

/-- **H1b (`HalfHighRhoBooleanEq`)** - equality cases of H1a: for balanced Boolean
`f` and `9/10 ≤ |ρ| < 1`, `deficit ρ f = 0` iff `f` is a dictator. -/
theorem highRhoBooleanEq : SymQStab.Spec.HalfHighRhoBooleanEq := by
  intro N f ρ hbal hfB h90 hlt1
  have hbd : SymQStab.Spec.IsBounded f := isBounded_of_isBoolean hfB
  exact SymQStab.Half.highRhoBoundedEq N f ρ hbal hbd h90 hlt1

end SymQStab.Half


