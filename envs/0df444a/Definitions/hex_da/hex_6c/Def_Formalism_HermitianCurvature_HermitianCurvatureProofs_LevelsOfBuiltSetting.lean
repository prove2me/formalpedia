-- Prove2me | Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T06:20:20.97383+00:00
-- url     : https://prove2.me/theorems/da6c2ff1-2ced-4822-ad58-f23aee15f578
-- title:
--   Levels Of Built Setting
-- statement:
--   Definitions and structural lemmas for Levels Of Built Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelsOfBuiltSetting.lean

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section typ
variable {k i r' : ℕ}
variable {Wp : Type*} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp]
end typ
section cast
variable {k : ℕ}
end cast
section haar
def embL (k r' : ℕ) (x : Mt k 0) : Mt k r' := ιLev k r' 0 x
def projL (k r' : ℕ) (x : Mt k r') : Mt k 0 := fun p q => x (levPos k r' 0 p) (levPos k r' 0 q)
variable {k r' : ℕ}
end haar
section cut
variable (P : M.Par)
end cut
end Formalism.FourierDecayAlt.P.JCTx5
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


