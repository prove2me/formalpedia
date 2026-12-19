-- Prove2me | Definitions.hex_da.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_WeakPow
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_WeakPow
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-19T02:57:51.485439+00:00
-- url     : https://prove2.me/theorems/daa81290-5ab7-50df-9848-60fedaa8cb50
-- title:
--   Weak Pow
-- statement:
--   Definitions and structural lemmas for Weak Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/PowerMatchingTraces/WeakPow.lean

import Definitions.hex_c2.hex_cb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchPowAlt
import Definitions.hex_09.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TraceSplitting_PowTwist
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GroundTheory.Global GroundTheory.Global.SemiLocal
open PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.L1 Formalism.BasicNotions GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets
open Formalism.L2.Host UpperTheory.V.Published UpperTheory.CBC
open scoped Classical
open UpperTheory.Gal.InertialTypesAlt.G
open GroundTheory.Global.IdeleGroup PositivityTheory.RgJS
namespace UpperTheory.Gal.InertialTypesAlt.G.WP
variable {K : Type} [Field K] [NumberField K]
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [IsTotallyComplex F] [IsTotallyComplex E] {n : ℕ}
end UpperTheory.Gal.InertialTypesAlt.G.WP


