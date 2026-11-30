-- Prove2me | solution 1 for MassDataMassesW.NLev.mL_le_Lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:00:24.454329+00:00
-- url     : https://prove2.me/submissions/fec99a4e-d852-47d6-8813-273c8cb3cf8f

import Mathlib
import Definitions.hex_8b.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_StrongApproxN
import Definitions.hex_8d.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelStructures_FrameStd
import Definitions.hex_a9.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MassComputations_SigROneTmul
import Theorems.hex_82.hex_2e.Thm_MassDataMassesW_NLev_natCast_int
import Theorems.hex_fa.hex_27.Thm_MassDataMassesW_NLev_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
open Matrix
open MassDataMassesW MassDataMassesW.NLev
variable (I : AutInst)
namespace MassDataMassesW.NLev
theorem _root_.solution (m : ℕ) : mL I m ≤ I.Lf := by
  show Submodule.span _ _ ≤ _
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact sm I (natCast_int I m) hx
end MassDataMassesW.NLev
