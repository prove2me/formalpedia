-- Prove2me | solution 1 for CompanionTheory.LimBd.Main.span_powers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:28:43.229484+00:00
-- url     : https://prove2.me/submissions/9b562a77-404a-48f1-a09d-f6be026dfd96

import Definitions.hex_31.hex_9e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_Assemble
import Definitions.hex_b5.hex_72.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_BetaAtInfinityZero
import Definitions.hex_75.hex_6e.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_GeneratingFunctionPolynomial
import Definitions.hex_bd.hex_86.Def_CompanionTheory_AutomorphicTheory_KFiniteVectors_KDecay
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_9f.hex_14.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefCC
import Definitions.hex_17.hex_20.Def_CompanionTheory_AutomorphicTheory_SchurLimitBounds_ZuckermanDuality_LimBdFpm
import Theorems.hex_aa.hex_ba.Thm_CompanionTheory_LimBd_Main_mul_mem_spanBox_of_gap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CompanionTheory CompanionTheory.LimBd CompanionTheory.LimBd.Main
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
namespace CompanionTheory.LimBd.Main
theorem _root_.solution : SpanPow := mul_mem_spanBox_of_gap
end CompanionTheory.LimBd.Main
