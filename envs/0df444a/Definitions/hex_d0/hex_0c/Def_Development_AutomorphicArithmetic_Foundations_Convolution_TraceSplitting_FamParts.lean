-- Prove2me | Definitions.hex_d0.hex_0c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FamParts
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FamParts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T03:02:31.997236+00:00
-- url     : https://prove2.me/theorems/d00cccbb-b69b-533c-89a2-71865ed7cde1
-- title:
--   Fam Parts
-- statement:
--   Definitions and structural lemmas for Fam Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/FamParts.lean

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_c6.hex_62.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_FamSat
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
import Definitions.hex_12.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_LiftSum
import Definitions.hex_45.hex_69.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaRigidity_JacquetShalikaRigidity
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
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V.Published PositivityTheory.RgJS UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.T Filter


