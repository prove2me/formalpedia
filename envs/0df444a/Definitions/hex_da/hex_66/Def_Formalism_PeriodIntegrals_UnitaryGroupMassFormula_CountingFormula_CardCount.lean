-- Prove2me | Definitions.hex_da.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardCount
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CardCount
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T13:04:02.807783+00:00
-- url     : https://prove2.me/theorems/da66e955-615a-5c5e-832a-7b5bedd07194
-- title:
--   Card Count
-- statement:
--   Definitions and structural lemmas for Card Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CardCount.lean

import Mathlib
import Definitions.hex_28.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramCondIff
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
open Classical
namespace FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}
end FC
end PI.UnitaryGroupMassFormula.CntFormula


