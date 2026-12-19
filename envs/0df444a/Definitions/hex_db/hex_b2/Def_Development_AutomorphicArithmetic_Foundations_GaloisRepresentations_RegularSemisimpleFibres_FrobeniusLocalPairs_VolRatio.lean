-- Prove2me | Definitions.hex_db.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_VolRatio
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_VolRatio
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T02:45:43.302305+00:00
-- url     : https://prove2.me/theorems/dbb247b9-5dbc-5017-8d67-9e05a654c010
-- title:
--   Vol Ratio
-- statement:
--   Definitions and structural lemmas for Vol Ratio, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/VolRatio.lean

import Mathlib
import Definitions.hex_33.hex_54.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_MatchSmulAlt
import Definitions.hex_ff.hex_25.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_VolIdx
import Definitions.hex_63.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_StrictNormal
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_BallSub
import Definitions.hex_08.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_ValuationNatCastLeOne
import Definitions.hex_d9.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_Bridge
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
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end


