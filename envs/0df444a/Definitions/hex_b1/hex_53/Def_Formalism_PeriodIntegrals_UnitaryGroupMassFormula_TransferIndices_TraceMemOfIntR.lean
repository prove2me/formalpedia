-- Prove2me | Definitions.hex_b1.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_TraceMemOfIntR
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_TraceMemOfIntR
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T04:59:21.508017+00:00
-- url     : https://prove2.me/theorems/b153e9ee-1996-46a4-ac66-1f1f9426328d
-- title:
--   Trace Mem Of Int R
-- statement:
--   Definitions and structural lemmas for Trace Mem Of Int R, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TransferIndices/TraceMemOfIntR.lean

import Mathlib
import Definitions.hex_46.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_MemOOfIsIntegral
import Definitions.hex_d9.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TransferIndices_AsAlgebraHomMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.Dv.TIW
open PI.Dv NumberField
section H
variable {K : Type} [Field K] [NumberField K] {G : Type} [Group G] [Fintype G]
  {W : Type} [AddCommGroup W] [Module K W] [FiniteDimensional K W] (τ : Representation K G W)
end H
section Absorb
variable {K : Type} [Field K] [CharZero K] {G : Type} [Group G] [Fintype G]
end Absorb
end PI.Dv.TIW


