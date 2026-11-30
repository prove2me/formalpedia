-- Prove2me | Definitions.hex_be.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLIso
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:42:44.891034+00:00
-- url     : https://prove2.me/theorems/bec1e067-e17e-5792-9633-429196f9aba8
-- title:
--   Jac Const BHLIso
-- statement:
--   Definitions and structural lemmas for Jac Const BHLIso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/JacConstBHLIso.lean

import Mathlib
import Definitions.hex_93.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHSwA
import Definitions.hex_77.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_JacConstBHLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open MeasureTheory Filter Topology Matrix
open scoped ENNReal
namespace Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
end Formalism.L2.SG.Pf.BH.Sw
namespace Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
instance decMid (i : Fin (2 * r + k + 1)) : Decidable (Mid k r i) := by unfold Mid; infer_instance
def posP (Y : Mat k r) : Mat k r := fun i j => if dg k r i < dg k r j then Y i j else 0
def negP (Y : Mat k r) : Mat k r := fun i j => if dg k r j < dg k r i then Y i j else 0
def middlePart (Y : Mat k r) : Mat k r := fun i j => if Mid k r i ∧ Mid k r j then Y i j else 0
def xOf (Y : Mat k r) (a : Fin r) : ℂ := Y (eI k r a) (eI k r a)
end Formalism.L2.SG.Pf.BH.Sw
namespace Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
end Formalism.L2.SG.Pf.BH.Sw
namespace Formalism.L2.SG.Pf.BH.Sw
open Formalism.QuantumDeterminants Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BH Formalism.MainNotions.BridgeCSB Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
end Formalism.L2.SG.Pf.BH.Sw


