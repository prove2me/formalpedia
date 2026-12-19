-- Prove2me | Definitions.hex_40.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinContinuousLeftAction
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EisensteinContinuousLeftAction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T13:41:40.016538+00:00
-- url     : https://prove2.me/theorems/40c5e4a8-a3d3-5668-8aca-fae9eabb0b51
-- title:
--   Eisenstein Continuous Left Action
-- statement:
--   Definitions and structural lemmas for Eisenstein Continuous Left Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/EisensteinContinuousLeftAction.lean

import Definitions.hex_b3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.V.Sd.Eis
noncomputable section
open NumberField MeasureTheory Topology Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Sd
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]


