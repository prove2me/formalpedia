-- Prove2me | Definitions.hex_86.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_GaloisTwistPreservesSiegelBound
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_GaloisTwistPreservesSiegelBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T02:25:21.880854+00:00
-- url     : https://prove2.me/theorems/867a4bee-a0a2-5bf4-952e-3d2813563a87
-- title:
--   Galois Twist Preserves Siegel Bound
-- statement:
--   Definitions and structural lemmas for Galois Twist Preserves Siegel Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/GaloisTwistPreservesSiegelBound.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_d2.hex_ed.Def_Development_AutomorphicArithmetic_AdelicQuotients_OneLeEntryBoundOfBorelDiagonalDecomp
import Definitions.hex_9d.hex_78.Def_Development_AutomorphicArithmetic_AdelicQuotients_ExistsLowerEntryNeZeroOfNormCharpolyIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing TensorProduct
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end


