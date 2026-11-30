-- Prove2me | Definitions.hex_bd.hex_b3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ProdNH
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_ProdNH
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T12:07:33.893057+00:00
-- url     : https://prove2.me/theorems/bdb30d19-d642-421b-a7bb-fb356c4613f2
-- title:
--   Prod NH
-- statement:
--   Definitions and structural lemmas for Prod NH, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelStructures/ProdNH.lean

import Mathlib
import Definitions.hex_78.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_GlobLevelSOf
import Definitions.hex_1f.hex_2c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicLocalCompactness_T2SpaceTensorProductFiniteExtension
import Definitions.hex_4c.hex_bc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TopoAF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataLevelSSteps.ProdW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.Volumes MeasureTheory NumberField
  IsDedekindDomain Topology PI.AdicCompletionValuation
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E)
instance secondCountable_HAf : SecondCountableTopology (HA (Af F) σ J) :=
  PI.VolStabSW.TopoAF.secondCountable_HA_of (Af F) σ J
end MassDataLevelSSteps.ProdW
namespace MassDataLevelSSteps
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.TypedSets
end MassDataLevelSSteps


