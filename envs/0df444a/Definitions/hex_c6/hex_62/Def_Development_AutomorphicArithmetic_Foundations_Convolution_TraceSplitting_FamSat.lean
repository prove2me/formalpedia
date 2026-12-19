-- Prove2me | Definitions.hex_c6.hex_62.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FamSat
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FamSat
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:52:10.701723+00:00
-- url     : https://prove2.me/theorems/c6623010-755a-5496-937b-1518cf82a8cc
-- title:
--   Fam Sat
-- statement:
--   Definitions and structural lemmas for Fam Sat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/FamSat.lean

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_78.hex_04.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_ExCusp
import Definitions.hex_d0.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_CentreSplitting_SSatIff
import Definitions.hex_1c.hex_40.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_LiftPow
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
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V.Published UpperTheory.CBC PositivityTheory.RgJS


