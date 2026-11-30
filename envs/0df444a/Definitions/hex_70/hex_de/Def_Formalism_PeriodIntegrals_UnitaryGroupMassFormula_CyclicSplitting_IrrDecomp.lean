-- Prove2me | Definitions.hex_70.hex_de.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CyclicSplitting_IrrDecomp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:59:29.136069+00:00
-- url     : https://prove2.me/theorems/70de375d-d5c8-4c14-acf4-381e68ed2ae7
-- title:
--   Irr Decomp
-- statement:
--   Definitions and structural lemmas for Irr Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CyclicSplitting/IrrDecomp.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
namespace CycSplitWork
open scoped BigOperators
section
variable {G : Type} [Group G] [Fintype G] {L : Type} [Field L] [CharZero L]
noncomputable def transportRep {V : Type} [AddCommGroup V] [Module L V] {n : ℕ} (e : V ≃ₗ[L] (Fin n → L))
    (σ : Representation L G V) : Representation L G (Fin n → L) where
  toFun g := e.conj (σ g)
  map_one' := LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]
  map_mul' g h := LinearMap.ext fun v => by simp [LinearEquiv.conj_apply]
def ListDecomp {V : Type} [AddCommGroup V] [Module L V] (σ : Representation L G V) : Prop :=
  ∃ l : List (Σ d : ℕ, Representation L G (Fin d → L)),
    (∀ x ∈ l, x.2.IsIrreducible) ∧ ∀ g : G, σ.character g = (l.map fun x => x.2.character g).sum
end
end CycSplitWork


