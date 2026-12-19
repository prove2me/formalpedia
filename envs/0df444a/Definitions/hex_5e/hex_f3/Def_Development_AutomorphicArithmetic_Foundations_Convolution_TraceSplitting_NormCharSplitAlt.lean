-- Prove2me | Definitions.hex_5e.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplitAlt
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplitAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:29:57.737673+00:00
-- url     : https://prove2.me/theorems/5ef35171-8796-5f6e-a81c-524e2bdccaa5
-- title:
--   Norm Char Split Alt
-- statement:
--   Definitions and structural lemmas for Norm Char Split Alt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/NormCharSplitAlt.lean

import Mathlib
import Definitions.hex_94.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplit
import Definitions.hex_83.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_NormCharacterPowers_NormCharPowHolds
import Definitions.hex_f6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedAtValueHeckeCharCompIdeleNorm
import Definitions.hex_59.hex_58.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsWeilGroupRestrictExtension
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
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
noncomputable section
open scoped GroundTheory.Global.AdeleBaseChange GroundTheory.Global.SemiLocal
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.L2.Host Formalism.ConjugateSelfDual UpperTheory.V.Published UpperTheory.CBC UpperTheory.ConvolutionTheory.T
namespace UpperTheory.ConvolutionTheory.T.Ncs
end UpperTheory.ConvolutionTheory.T.Ncs


