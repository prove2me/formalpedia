-- Prove2me | Definitions.hex_96.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FiniteOnCompacts
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FiniteOnCompacts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T14:59:12.730683+00:00
-- url     : https://prove2.me/theorems/9614cb54-f809-5f7b-b23f-89bdf6cd4a90
-- title:
--   Finite On Compacts
-- statement:
--   Definitions and structural lemmas for Finite On Compacts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/StabilizerVolume/FiniteOnCompacts.lean

import Mathlib
import Definitions.hex_40.hex_85.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_RestrProdSt
import Definitions.hex_3f.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_TensAll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.VolStabS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain MeasureTheory PI.VolFromSW
  Topology
open scoped TensorProduct
namespace RestrictedProductFiber
end RestrictedProductFiber
end PI.VolStabS


