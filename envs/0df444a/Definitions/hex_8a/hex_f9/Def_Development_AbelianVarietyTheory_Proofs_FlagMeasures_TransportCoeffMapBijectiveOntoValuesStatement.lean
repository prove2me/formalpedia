-- Prove2me | Definitions.hex_8a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportCoeffMapBijectiveOntoValuesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportCoeffMapBijectiveOntoValuesStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:08:40.694851+00:00
-- url     : https://prove2.me/theorems/8af98157-7a3c-5e07-85bc-f0e6452e6634
-- title:
--   Transport Coeff Map Bijective Onto Values Statement
-- statement:
--   Definitions and structural lemmas for Transport Coeff Map Bijective Onto Values Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TransportCoeffMapBijectiveOntoValuesStatement.lean

import Mathlib
import Definitions.hex_aa.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TransportCoeffMapBijectiveOntoValues
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


