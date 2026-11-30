-- Prove2me | Definitions.hex_be.hex_5d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGOthNotDvd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:25:36.564051+00:00
-- url     : https://prove2.me/theorems/be5d560c-ad26-52be-ac8c-4a9f3ae34269
-- title:
--   Im AGOth Not Dvd
-- statement:
--   Definitions and structural lemmas for Im AGOth Not Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/ImAGOthNotDvd.lean

import Definitions.hex_d4.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_ImAGNonunit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures Formalism.L2.SG.TypedSets NumberField
  IsDedekindDomain Formalism.BasicNotions Formalism.L2.SG.HidaSetting
variable {D : D7} (X : HidaSetting D)
open Classical in

def gOth (p : TypX X) : ℕ := if ((D.host.g 0 : ℕ) : 𝓞 X.B.I.F) ∈ p.1.asIdeal then D.host.g 1 else D.host.g 0
end MassDataIdxSteps


