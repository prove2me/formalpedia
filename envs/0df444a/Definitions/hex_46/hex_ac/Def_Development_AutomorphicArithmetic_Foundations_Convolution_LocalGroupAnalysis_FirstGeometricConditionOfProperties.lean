-- Prove2me | Definitions.hex_46.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_FirstGeometricConditionOfProperties
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_FirstGeometricConditionOfProperties
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:29:42.109417+00:00
-- url     : https://prove2.me/theorems/46aceb45-f802-5755-82d3-7617707e4636
-- title:
--   First Geometric Condition Of Properties
-- statement:
--   Definitions and structural lemmas for First Geometric Condition Of Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/LocalGroupAnalysis/FirstGeometricConditionOfProperties.lean

import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_0f.hex_0c.Def_Development_AutomorphicArithmetic_AdelicQuotients_OneLeHeightOffAndSubmultiplicative
import Definitions.hex_f1.hex_52.Def_Development_AutomorphicArithmetic_AdelicQuotients_EqOneOfSmulPlaceEqOfCompletionMapSurjective
import Definitions.hex_b7.hex_4d.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormCoeffZeroDvdCharpolyLeInfinitePlace
import Definitions.hex_de.hex_62.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormCoeffZeroDvdCharpolyLeAdicCompletion
import Definitions.hex_de.hex_d2.Def_Development_AutomorphicArithmetic_AdelicQuotients_OneLeMulHeightConstHeightOffPowOfSmallAtPlace
import Definitions.hex_9f.hex_df.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormCoeffZeroFactorCharpolyIwahoriDiagPowLe
import Definitions.hex_65.hex_b6.Def_Development_AutomorphicArithmetic_AdelicQuotients_NormAlgebraMapBaseLeOneOfPlacesOver
import Definitions.hex_4c.hex_e0.Def_Development_AutomorphicArithmetic_AdelicQuotients_TwNormConjDiagonalEqConjNormGL
import Definitions.hex_1e.hex_7f.Def_Development_AutomorphicArithmetic_AdelicQuotients_CharpolyLocalAdelicConjDiagonalEq
import Definitions.hex_48.hex_f3.Def_Development_AutomorphicArithmetic_AdelicQuotients_HeightOffMapGLGalAd
import Definitions.hex_27.hex_ee.Def_Development_AutomorphicArithmetic_AdelicQuotients_FinAtMapGLGalAdMemIwahori
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped NumberField.AdeleRing
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
noncomputable abbrev th (σ : E ≃ₐ[F] E) (n : ℕ) : Monoid.End (AdelicGLn.AdelicGL E n) := mapGL n (galAd σ)
end


