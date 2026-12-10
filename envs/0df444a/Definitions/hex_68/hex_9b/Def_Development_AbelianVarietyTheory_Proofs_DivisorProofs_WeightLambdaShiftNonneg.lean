-- Prove2me | Definitions.hex_68.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLambdaShiftNonneg
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightLambdaShiftNonneg
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T15:27:36.074732+00:00
-- url     : https://prove2.me/theorems/689b7cd5-4e44-5e64-abc0-9a93a860b918
-- title:
--   Weight Lambda Shift Nonneg
-- statement:
--   Definitions and structural lemmas for Weight Lambda Shift Nonneg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightLambdaShiftNonneg.lean

import Mathlib
import Definitions.hex_23.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightCombinatorialDataULeUZero
import Definitions.hex_32.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LambdaPrimeAllPointsStatement
import Definitions.hex_72.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterLargeAllPointsBoundStatement
import Definitions.hex_2a.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntryValuesStatement
import Definitions.hex_b1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoBlockConstantCentredStatement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoWindowContainsCloudStatement
import Definitions.hex_d7.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoLowsDistanceBoundsStatement
import Definitions.hex_4a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoThickPlaceCentreWindowStatement
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoNonThickPlaceCentreWidthStatement
import Definitions.hex_2f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftWeightRhoEntriesLeFloorHeightStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie
namespace GlobalTheory.ExpTie.Lift
open Formalism.IndefR.Bridge
end GlobalTheory.ExpTie.Lift
end


