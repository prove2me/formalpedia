-- Prove2me | Definitions.hex_93.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GramSchmidtFramesLocal
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GramSchmidtFramesLocal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T15:23:11.956094+00:00
-- url     : https://prove2.me/theorems/93acd993-1fef-5801-89bb-91f663cffad1
-- title:
--   Gram Schmidt Frames Local
-- statement:
--   Definitions and structural lemmas for Gram Schmidt Frames Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/GramSchmidtFrames/GramSchmidtFramesLocal.lean

import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
namespace PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
section loca3
variable {k r : ℕ}
end loca3
end PI.UnitaryGroupMassFormula.GsFr


