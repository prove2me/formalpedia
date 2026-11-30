-- Prove2me | Definitions.hex_13.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsSE
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ExistsSE
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T12:48:59.285924+00:00
-- url     : https://prove2.me/theorems/13a3fb44-a810-5799-9cd6-450ed4b4485a
-- title:
--   Exists SE
-- statement:
--   Definitions and structural lemmas for Exists SE, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ExistsSE.lean

import Mathlib
import Definitions.hex_ff.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GESymmApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowWeightPf
open PI.UnitaryGroupMassFormula.CntFormula.RowsMassW PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowMPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Section
variable (D : D7) {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
def lpS (Λ : Submodule (𝓞 D.host.E) (VS D).V) : Submodule (𝓞 D.host.E) (VS D).V :=
  Λ ⊓ (perpS (VS D) F0.X).restrictScalars (𝓞 D.host.E)
variable {D F0}
end Section
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.RowWeightPf


