-- Prove2me | Definitions.hex_f6.hex_97.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnimodularFiniteQuotientMeasureOfCocompact
-- name    : Development_AutomorphicArithmetic_AdelicQuotients_UnimodularFiniteQuotientMeasureOfCocompact
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:48:52.290815+00:00
-- url     : https://prove2.me/theorems/f697432e-6e23-530e-99e2-a3d9191a0eae
-- title:
--   Unimodular Finite Quotient Measure Of Cocompact
-- statement:
--   Definitions and structural lemmas for Unimodular Finite Quotient Measure Of Cocompact, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/UnimodularFiniteQuotientMeasureOfCocompact.lean

import Definitions.hex_99.hex_da.Def_GroundTheory_AutomorphicForms_TraceFormulaWeil
import Definitions.hex_b6.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_SelmerRankBounds_EllipticityFromProductFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Polynomial
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Global GroundTheory.Global.SemiLocal
open GroundTheory.Global.AdeleBaseChange
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.Tf.Geo
open scoped ENNReal NumberField.AdeleRing TensorProduct


