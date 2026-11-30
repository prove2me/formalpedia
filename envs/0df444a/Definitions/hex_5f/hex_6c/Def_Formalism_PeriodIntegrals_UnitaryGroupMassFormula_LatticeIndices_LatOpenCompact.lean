-- Prove2me | Definitions.hex_5f.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatOpenCompact
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatOpenCompact
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T11:25:03.973593+00:00
-- url     : https://prove2.me/theorems/5f6ca414-7bd6-5dea-89e3-ce17870f89fa
-- title:
--   Lat Open Compact
-- statement:
--   Definitions and structural lemmas for Lat Open Compact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatOpenCompact.lean

import Mathlib
import Definitions.hex_53.hex_18.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_T2SpaceScalarTensorExt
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
open scoped Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {n : ℕ} (v : HeightOneSpectrum (𝓞 F))
end MassDataIdxK


