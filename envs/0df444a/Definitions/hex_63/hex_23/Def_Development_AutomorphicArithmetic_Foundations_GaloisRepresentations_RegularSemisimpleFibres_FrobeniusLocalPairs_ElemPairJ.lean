-- Prove2me | Definitions.hex_63.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ElemPairJ
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ElemPairJ
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T03:27:19.18221+00:00
-- url     : https://prove2.me/theorems/63231dc0-aba6-5bc2-bc2f-d33fddbc6cc9
-- title:
--   Elem Pair J
-- statement:
--   Definitions and structural lemmas for Elem Pair J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/ElemPairJ.lean

import Mathlib
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SmallRadAlt
import Definitions.hex_9f.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_BallLev
import Definitions.hex_fb.hex_5b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ConjEntry
import Definitions.hex_b3.hex_88.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_SmallRad
import Definitions.hex_30.hex_8a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_BallSub
import Definitions.hex_da.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_OrbitalIntegrals_BrMain
import Definitions.hex_12.hex_76.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_Places
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain ValuativeRel Matrix GroundTheory.Global GroundTheory.Global.SemiLocal
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets PositivityTheory.Rg.Tf.Loc UpperTheory.ConvolutionTheory.Loc
open GlobalTheory.SmGL hiding iwahori
open PositivityTheory.Rg.Tf.Geo (incFin galFin)
open UpperTheory.V.Published UpperTheory.CBC
open UpperTheory.ConvolutionTheory UpperTheory.Gal.Join
namespace UpperTheory.Gal.InertialTypesAlt.L
section Local
variable {k k' : Type} [Field k] [Field k'] [Algebra k k'] [FiniteDimensional k k']
end Local
section Val
variable {k k' : Type} [Field k] [ValuativeRel k] [Field k'] [ValuativeRel k'] [Algebra k k'] [ValuativeExtension k k']
end Val
section Glob
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Glob
end UpperTheory.Gal.InertialTypesAlt.L


