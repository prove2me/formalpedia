-- Prove2me | Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:50:42.391205+00:00
-- url     : https://prove2.me/theorems/8f7223d0-1480-5466-b49c-c726252fa607
-- title:
--   Irr Of Finrank One
-- statement:
--   Definitions and structural lemmas for Irr Of Finrank One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IrreducibleFinrankOne/IrrOfFinrankOne.lean

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
namespace PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]
def toGL {k : Type} [Field k] {n : ℕ} (ρ : Representation k G (Fin n → k)) : G →* GL (Fin n) k :=
  (Units.map (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin n)).toMonoidHom).comp ρ.toHomUnits
def ofGL {k : Type} [Field k] {n : ℕ} (ρ : G →* GL (Fin n) k) : Representation k G (Fin n → k) :=
  (Matrix.toLinAlgEquiv' (R := k) (n := Fin n)).toMonoidHom.comp ((Units.coeHom _).comp ρ)
end PI.XgCTieBrWork.Chars


