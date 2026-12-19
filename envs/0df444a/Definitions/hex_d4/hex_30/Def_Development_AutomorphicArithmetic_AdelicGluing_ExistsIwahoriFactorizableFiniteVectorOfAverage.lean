-- Prove2me | Definitions.hex_d4.hex_30.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsIwahoriFactorizableFiniteVectorOfAverage
-- name    : Development_AutomorphicArithmetic_AdelicGluing_ExistsIwahoriFactorizableFiniteVectorOfAverage
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:51:05.790622+00:00
-- url     : https://prove2.me/theorems/d43063d5-14ec-5325-9587-3487c191fa90
-- title:
--   Exists Iwahori Factorizable Finite Vector Of Average
-- statement:
--   Definitions and structural lemmas for Exists Iwahori Factorizable Finite Vector Of Average, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicGluing/ExistsIwahoriFactorizableFiniteVectorOfAverage.lean

import Definitions.hex_79.hex_39.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_HeckeFinAlt
import Definitions.hex_38.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_GeneralizedMeasures_ContinuousMapGL
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_46.hex_2b.Def_Development_AutomorphicArithmetic_AdelicGluing_ExistsOpenSubgroupRightInvariantFiniteAdelicGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain MvPolynomial Filter
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace
open GroundTheory.Automorphic.AutomorphicForm GroundTheory.Automorphic.CuspidalSpectrum UpperTheory.ConvolutionTheory.C PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo
open GroundTheory.Global GroundTheory.Global.SemiLocal GroundTheory.Automorphic.Spherical
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.GM
open scoped ComplexConjugate
section
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
noncomputable def pv (v : Pl F) (x : AdelicGLn.FiniteAdelicGL E n) : GL (Fin n) (CompletionsOver E v) :=
  mapGL n (atFin v) (finEmb E n x)
def iwSet (E : Type) [Field E] [NumberField E] [Algebra F E] (n : ℕ) (q : Pl F) :
    Set (GL (Fin n) (CompletionsOver E q)) :=
  {g | ∀ w : PlacesOver E q, cmp w g ∈ GLnLocal.iwahori (w.1.adicCompletion E) n}
end


