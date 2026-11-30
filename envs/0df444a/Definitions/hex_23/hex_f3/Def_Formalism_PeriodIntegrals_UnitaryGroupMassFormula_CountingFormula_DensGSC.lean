-- Prove2me | Definitions.hex_23.hex_f3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSC
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T12:44:33.301628+00:00
-- url     : https://prove2.me/theorems/23f39d6c-a530-5ee9-a880-9340cef39fe6
-- title:
--   Dens GSC
-- statement:
--   Definitions and structural lemmas for Dens GSC, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGSC.lean

import Mathlib
import Definitions.hex_34.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
section Herm
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
end Herm
section Coord
variable {F : Type} [Field F] {E : Type} [CommRing E] [Algebra F E]
variable {V : Type} [AddCommGroup V] [Module E V]
def sig (e : E ≃ₐ[F] F × F) {n : ℕ} (β : Module.Basis (Fin n) E V) (x : V) : (Fin n → F) × (Fin n → F) :=
  (fun k => (e (β.repr x k)).1, fun k => (e (β.repr x k)).2)
def tau (e : E ≃ₐ[F] F × F) {n : ℕ} (β : Module.Basis (Fin n) E V) (p : (Fin n → F) × (Fin n → F)) : V :=
  ∑ k, e.symm (p.1 k, p.2 k) • β k
end Coord
end PI.UnitaryGroupMassFormula.CntFormula


