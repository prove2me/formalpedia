-- Prove2me | Definitions.hex_c9.hex_b7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelFifth
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelFifth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:13:56.92876+00:00
-- url     : https://prove2.me/theorems/c9b77f49-0bf5-5dd8-89ac-8ddd328b364b
-- title:
--   Model Fifth
-- statement:
--   Definitions and structural lemmas for Model Fifth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ModelFifth.lean

import Definitions.hex_da.hex_59.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ModelFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants
open scoped ENNReal
namespace Formalism.L2.SG.flagStabilizerModel
open Formalism.MainNotions.BigCellDensity Formalism.FourierDecayAlt.P.Dx2.Rad Formalism.L2.SG.monomialWeightModel Formalism.L2.SG.unitMultiplierModel
variable {r : ℕ} (pN : Formalism.MainNotions.S.Point ℂ (r + 1))
local notation "W" => wPt pN
end Formalism.L2.SG.flagStabilizerModel
end


