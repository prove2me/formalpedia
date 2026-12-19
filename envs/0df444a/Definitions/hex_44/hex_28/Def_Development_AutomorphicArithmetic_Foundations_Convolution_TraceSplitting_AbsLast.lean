-- Prove2me | Definitions.hex_44.hex_28.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_AbsLast
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_AbsLast
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T02:35:17.21778+00:00
-- url     : https://prove2.me/theorems/4428b399-a88e-53cb-82dd-708d4cb32587
-- title:
--   Abs Last
-- statement:
--   Definitions and structural lemmas for Abs Last, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TraceSplitting/AbsLast.lean

import Mathlib
import Definitions.hex_57.hex_83.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_SplitStable
import Definitions.hex_68.hex_4c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_PowIndep
import Definitions.hex_90.hex_c6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_CharIndep
import Definitions.hex_6d.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LanglandsExhaustion_IrreducibleAdmissibleGL
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter
open GroundTheory.Automorphic GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C
open scoped Classical
namespace UpperTheory.ConvolutionTheory.T.AbsoluteValueFixed
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {v : Pl K}
end UpperTheory.ConvolutionTheory.T.AbsoluteValueFixed


