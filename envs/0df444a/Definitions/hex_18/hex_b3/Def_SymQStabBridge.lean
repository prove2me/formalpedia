-- Prove2me | Definitions.hex_18.hex_b3.Def_SymQStabBridge
-- name    : SymQStabBridge
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-12T01:23:55.229162+00:00
-- url     : https://prove2.me/theorems/18b3b210-b2f1-5702-9ca3-02082983159b

import Definitions.hex_c7.hex_6a.Def_SymQStabSpec
import Definitions.hex_6f.hex_fc.Def_SymQStabStructure
import Definitions.hex_98.hex_c9.Def_QStab_Spec

/-!
# Bridge: the mission specification and the upstream certified formalisation

`Definitions.Def_SymQStabSpec` and `Definitions.Def_QStab_Spec` are two copies of the *same*
trusted specification of the symmetric q-stability statements: the mission own
`SymQStab.Spec`, and the upstream Google Research `QStab.Spec` of the Lean 4 release
`symmetric-q-stability-lean` v1.0.0 (arXiv:2612.11578, verified end to end).

Their primitive definitions (`expect`, `IsBalanced`, `IsBounded`, `IsDictator`, `noiseKernel`,
`noiseOp`, `D`, `deficit`) are byte identical, and so are the radii `R_old` and `R_star`, so the
two specifications denote the same terms. This module records the transfer lemmas that let a
proof of the mission use the upstream certified theorems - in particular upstream
`QStab.halfOrderOld_both`, the Lean 4 proof of `(C)` Theorem `half` for `|ρ| ≤ R_old` - and
re-express them in the mission vocabulary `SymQStab.Spec` / `SymQStab.Structure`.
-/

namespace SymQStab.Bridge

/-- The two specifications agree on the half-order deficit. -/
theorem deficit_eq {N : ℕ} (ρ : ℝ) (f : (Fin N → Bool) → ℝ) :
    SymQStab.Spec.deficit ρ f = QStab.Spec.deficit ρ f := by
  rfl

/-- The two specifications agree on balance. -/
theorem isBalanced_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    SymQStab.Spec.IsBalanced f ↔ QStab.Spec.IsBalanced f := by
  constructor <;> intro h <;> exact h

/-- The two specifications agree on boundedness. -/
theorem isBounded_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    SymQStab.Spec.IsBounded f ↔ QStab.Spec.IsBounded f := by
  constructor <;> intro h <;> exact h

/-- The two specifications agree on the dictator predicate. -/
theorem isDictator_iff {N : ℕ} (f : (Fin N → Bool) → ℝ) :
    SymQStab.Spec.IsDictator f ↔ QStab.Spec.IsDictator f := by
  constructor <;> intro h <;> exact h

/-- The two specifications agree on the radius `R_old`. -/
theorem r_old_eq : SymQStab.Structure.R_old = QStab.Spec.R_old := by
  rfl

/-- The continuation anchor `ρ₀ = 27/50` lies inside the certified radius `R_old`.
This is `(M)` l. 3225-3226, as in upstream `QStab.Sec9.mem_section9_27_50`. -/
theorem le_r_old_27_50 : (27 / 50 : ℝ) ≤ SymQStab.Structure.R_old := by
  unfold SymQStab.Structure.R_old
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

end SymQStab.Bridge


