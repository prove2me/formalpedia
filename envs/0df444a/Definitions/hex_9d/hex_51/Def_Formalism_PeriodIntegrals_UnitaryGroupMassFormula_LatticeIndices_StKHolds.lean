-- Prove2me | Definitions.hex_9d.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_StKHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:46:03.111705+00:00
-- url     : https://prove2.me/theorems/9d51cb90-1abe-5eff-93fc-a2451bfbab05
-- title:
--   St KHolds
-- statement:
--   Definitions and structural lemmas for St KHolds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/StKHolds.lean

import Mathlib
import Definitions.hex_9a.hex_b2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_IsOpenForallMulVec
import Definitions.hex_c3.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_GOfPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxK
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub NumberField IsDedekindDomain Topology
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
end MassDataIdxK
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
end MassDataIdxSteps


