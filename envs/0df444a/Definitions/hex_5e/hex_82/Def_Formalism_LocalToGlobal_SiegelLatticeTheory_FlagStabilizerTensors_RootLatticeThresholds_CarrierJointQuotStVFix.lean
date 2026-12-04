-- Prove2me | Definitions.hex_5e.hex_82.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVFix
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVFix
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:14:37.172661+00:00
-- url     : https://prove2.me/theorems/5e82b400-478e-5cd7-93f5-4b0cefa879c4
-- title:
--   Carrier Joint Quot St VFix
-- statement:
--   Definitions and structural lemmas for Carrier Joint Quot St VFix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotStVFix.lean

import Mathlib
import Definitions.hex_63.hex_68.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVKer
import Definitions.hex_05.hex_65.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_UnipBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal ComplexConjugate
open Matrix
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
section FixLoc
variable {n r : ℕ} (ε : Fin n → Bool)
end FixLoc
section FixGlob
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end FixGlob
end Formalism.L2.SG.Pf.Carrier.JointQuot


