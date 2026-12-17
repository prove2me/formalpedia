-- Prove2me | Definitions.hex_09.hex_5a.Def_YuHalf_Bridge_ContractPos
-- name    : YuHalf_Bridge_ContractPos
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-17T13:14:21.749865+00:00
-- url     : https://prove2.me/theorems/095ad6c3-e0d0-5bfc-ab08-b9ca23106c16
-- title:
--   The high-correlation Boolean contract for the frozen YuHalf specification, transferred from the Proved SymQStab regime-4 and equality cards
-- statement:
--   For every balanced Boolean f on the discrete cube and every correlation rho with 9/10 <= rho < 1: the half-order deficit is non-negative, and if it vanishes then f is a dictator. Transferred from the Proved platform theorems SymQStab.Half.regime4 (non-negativity) and SymQStab.Half.highRhoBoundedEq (equality cases). The transfers between the frozen YuHalf spec and the mission spec are rfl, because their primitive definitions have byte-identical bodies.

import Definitions.hex_11.hex_e0.Def_YuHalf_Bridge_EndpointLite
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Theorems.hex_53.hex_6a.Thm_SymQStab_Half_regime4
import Theorems.hex_69.hex_c8.Thm_SymQStab_Half_highRhoBoundedEq

/-!
# Card A2 - `YuHalf_Bridge_ContractPos`

The high-correlation Boolean contract of the frozen `YuHalf` specification,
discharged as a **transfer**, with no new analysis:

```
theorem YuHalf.Bridge.highRho_boolean_pos :
    YuHalf.Bridge.HighRhoBooleanPosContract
```

i.e. for every balanced Boolean `f` and every `ρ` with `9/10 ≤ ρ < 1`:

    0 ≤ deficit ρ f   ∧   (deficit ρ f = 0 → IsDictator f)

## Ingredients (all already on the platform)

* `Theorems.Thm_SymQStab_Half_regime4`          - **Proved**: `9/10 ≤ |ρ| < 1 ⇒ 0 ≤ deficit ρ f`
  for balanced **bounded** `f`.
* `Theorems.Thm_SymQStab_Half_highRhoBoundedEq` - **Proved**: `9/10 ≤ |ρ| < 1 ⇒
  (deficit ρ f = 0 ↔ IsDictator f)` for balanced **bounded** `f`.
* `Definitions.Def_YuHalf_Bridge_EndpointLite` - the contract's own definition,
  `isBounded_of_isBoolean`, and the four `highRho*_of_pos` reducers.

Boolean `f` is bounded, so the two Proved cards apply verbatim.

## The transfers are `rfl`

`YuHalf_Spec` and `SymQStabSpec` are two *different* modules, but their
primitive definitions have **byte-identical bodies**: `D`, `expect`,
`noiseKernel`, `noiseOp`, `deficit`, `IsBalanced`, `IsBoolean`,
`IsBounded`, `IsDictator`.  (Verified against the live platform sources on
2026-12-17.)  So each transfer below is an `rfl`, exactly like the published
`SymQStab.Bridge.deficit_eq` and `YuHalf.Bridge.isBalanced_iff_qstab`.

This deliberately does **not** route through `QStab.Spec`: the mission spec is
the target vocabulary, `QStab.Spec` has no `IsBoolean` at all, and the
`SymQStab.Bridge` lemmas only speak `SymQStab.Spec ↔ QStab.Spec`.

## Cost

The Lite's closure (`YuHalf.Spec` 4 s + `YuHalf.SpecSanity` 15 s +
`QStab.Stage1.Assembly` 52 s = 71 s) plus `SymQStabSpec` (13 KB) and two
theorem modules.  Far inside the 300 s cap; the body is short.
-/
set_option autoImplicit false
noncomputable section

namespace YuHalf.Bridge

/-! ## 1.  The transfers `YuHalf.Spec` ↔ `SymQStab.Spec` (all by `rfl`) -/

/-- Balance agrees between the frozen `YuHalf` spec and the mission spec. -/
theorem isBalanced_yu_sym {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    YuHalf.Spec.IsBalanced f ↔ SymQStab.Spec.IsBalanced f := Iff.rfl

/-- Boundedness agrees between the two specs. -/
theorem isBounded_yu_sym {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    YuHalf.Spec.IsBounded f ↔ SymQStab.Spec.IsBounded f := Iff.rfl

/-- The dictator predicate agrees between the two specs. -/
theorem isDictator_yu_sym {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    YuHalf.Spec.IsDictator f ↔ SymQStab.Spec.IsDictator f := Iff.rfl

/-- The half-order deficit agrees between the two specs. -/
theorem deficit_yu_sym {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    YuHalf.Spec.deficit ρ f = SymQStab.Spec.deficit ρ f := rfl

/-! ## 2.  The contract -/

/-- **The high-correlation Boolean contract** (`9/10 ≤ ρ < 1`): non-negativity of the
half-order deficit and, if it vanishes, dictator-only equality.

Transferred from the Proved platform theorems `SymQStab.Half.regime4` and
`SymQStab.Half.highRhoBoundedEq`, both stated for balanced **bounded** `f`;
a Boolean `f` is bounded by `YuHalf.Bridge.isBounded_of_isBoolean`. -/
theorem highRho_boolean_pos : YuHalf.Bridge.HighRhoBooleanPosContract := by
  intro N f ρ hbal hfB h90 hlt1
  have hρ0 : 0 ≤ ρ := by linarith
  have hbal' : SymQStab.Spec.IsBalanced f := (isBalanced_yu_sym f).mp hbal
  have hbd' : SymQStab.Spec.IsBounded f :=
    (isBounded_yu_sym f).mp (YuHalf.Bridge.isBounded_of_isBoolean hfB)
  have hnb : 0 ≤ SymQStab.Spec.deficit ρ f :=
    SymQStab.Half.regime4 N f ρ hbal' hbd'
      (by rw [abs_of_nonneg hρ0]; linarith) (by rw [abs_of_nonneg hρ0]; linarith)
  have heq : SymQStab.Spec.deficit ρ f = 0 ↔ SymQStab.Spec.IsDictator f :=
    SymQStab.Half.highRhoBoundedEq N f ρ hbal' hbd'
      (by rw [abs_of_nonneg hρ0]; linarith) (by rw [abs_of_nonneg hρ0]; linarith)
  refine ⟨by rw [deficit_yu_sym ρ f]; exact hnb, ?_⟩
  intro hz
  have hz' : SymQStab.Spec.deficit ρ f = 0 := deficit_yu_sym ρ f ▸ hz
  exact (isDictator_yu_sym f).mpr (heq.mp hz')

end YuHalf.Bridge


