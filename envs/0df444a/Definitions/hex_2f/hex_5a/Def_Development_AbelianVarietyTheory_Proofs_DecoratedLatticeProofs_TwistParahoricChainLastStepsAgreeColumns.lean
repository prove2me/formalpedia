-- Prove2me | Definitions.hex_2f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistParahoricChainLastStepsAgreeColumns
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistParahoricChainLastStepsAgreeColumns
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T06:26:58.78877+00:00
-- url     : https://prove2.me/theorems/2f5a8508-d285-5803-ae3f-2d018e16bad6
-- title:
--   Twist Parahoric Chain Last Steps Agree Columns
-- statement:
--   Definitions and structural lemmas for Twist Parahoric Chain Last Steps Agree Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/TwistParahoricChainLastStepsAgreeColumns.lean

import Mathlib
import Definitions.hex_3b.hex_86.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EntryAgree
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_0e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricTestFunctionsAgreeRationalPointsStatement
import Definitions.hex_88.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdditiveCharacterOneNe
import Definitions.hex_2b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierTransformCosetIndicatorEqFiniteColumnTranStatement
import Definitions.hex_67.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastStepTestFunctionEqColumnsTestFunctionStatement
import Definitions.hex_f0.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PenultimateStepPsiRationalRepEqColumnsDatumStatement
import Definitions.hex_07.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocallyConstantSupportInvarianceOfDenseRationalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory ValuativeRel Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.TwBridge GlobalTheory.SymBridge
noncomputable section
namespace GlobalTheory.TwLast
end GlobalTheory.TwLast


