-- Prove2me | Definitions.hex_b9.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResCharLeAbsNorm
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResCharLeAbsNorm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:59:10.225759+00:00
-- url     : https://prove2.me/theorems/b9a97776-9da7-5ec7-bd62-c984b4cebdd7
-- title:
--   Res Char Le Abs Norm
-- statement:
--   Definitions and structural lemmas for Res Char Le Abs Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean

import Mathlib
import Definitions.hex_3f.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensMultOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PI.UnitaryGroupMassFormula.CntFormula
open NumberField IsDedekindDomain
set_option linter.style.haveILetI false
section
variable {K : Type} [Field K] [NumberField K]
def resChar (p : HeightOneSpectrum (𝓞 K)) : ℕ := ringChar (𝓞 K ⧸ p.asIdeal)
end
end PI.UnitaryGroupMassFormula.CntFormula


