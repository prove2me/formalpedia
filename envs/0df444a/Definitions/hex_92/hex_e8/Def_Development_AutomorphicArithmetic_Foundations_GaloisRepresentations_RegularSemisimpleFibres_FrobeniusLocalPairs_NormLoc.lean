-- Prove2me | Definitions.hex_92.hex_e8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_NormLoc
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_NormLoc
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T03:02:36.747466+00:00
-- url     : https://prove2.me/theorems/92e89907-1228-5789-bd6c-c11e42a34db9
-- title:
--   Norm Loc
-- statement:
--   Definitions and structural lemmas for Norm Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/NormLoc.lean

import Mathlib
import Definitions.hex_33.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MatchSmulAlt
import Definitions.hex_5e.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_NormCharSplitAlt
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
import Definitions.hex_d3.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_NormTriv
import Definitions.hex_99.hex_21.Def_GroundTheory_GlobalFields_NormResidueSymbol_FunctorialFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain ValuativeRel Matrix GroundTheory.Global GroundTheory.Global.SemiLocal
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open GlobalTheory.SmGL hiding iwahori
open PositivityTheory.Rg.Tf.Geo (incFin galFin)
open UpperTheory.V.Published UpperTheory.CBC
open scoped Classical


