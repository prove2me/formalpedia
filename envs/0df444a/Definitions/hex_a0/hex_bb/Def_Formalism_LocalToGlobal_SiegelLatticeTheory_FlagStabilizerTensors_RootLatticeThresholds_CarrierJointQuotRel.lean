-- Prove2me | Definitions.hex_a0.hex_bb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotRel
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T18:44:29.578964+00:00
-- url     : https://prove2.me/theorems/a0bb5319-1a26-5ce3-a022-3e8128cf54fb
-- title:
--   Carrier Joint Quot Rel
-- statement:
--   Definitions and structural lemmas for Carrier Joint Quot Rel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/CarrierJointQuotRel.lean

import Mathlib
import Definitions.hex_1e.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuot
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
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
section Alg
variable {r : ℕ}
end Alg
section Pt
variable {K : Type*} [Zero K]
def ptPar : List (K × ℕ) → ℕ → ℕ
  | [], a => a
  | (_, s) :: bs, a => if a < s then s - 1 - a else s + ptPar bs (a - s)
def ptSc : List (K × ℕ) → ℕ → K
  | [], _ => 0
  | (t, s) :: bs, a => if a < s then t else ptSc bs (a - s)
end Pt
section Frame
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj
variable {n r : ℕ} (ε : Fin n → Bool)
end Frame
end Formalism.L2.SG.Pf.Carrier.JointQuot


