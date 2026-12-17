-- Prove2me | Definitions.hex_b3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaHeightAdelicSumBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaHeightAdelicSumBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T18:03:06.95867+00:00
-- url     : https://prove2.me/theorems/b36b226e-e282-54db-8e01-7de2b0bd36eb
-- title:
--   Omega Height Adelic Sum Bound
-- statement:
--   Definitions and structural lemmas for Omega Height Adelic Sum Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaHeightAdelicSumBound.lean

import Mathlib
import Definitions.hex_05.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelSt
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_80.hex_74.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DemaillyRegularisation_c3be44530b344356
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_3f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LieAlgebraMaps
import Definitions.hex_bb.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibrationLieLatticeFullStatement
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_45.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GrNormPosOfBasis
import Definitions.hex_14.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FrameCombinationCoeffUnique
import Definitions.hex_f2.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IoOfLeOneIff
import Definitions.hex_34.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdmissibleRepresentationFactorisation
import Definitions.hex_37.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricFrameEqRiemannFormAtInteriorPoint
import Definitions.hex_58.hex_47.Def_Development_AutomorphicArithmetic_DivisorFrames_HeightLogNormFormula
import Definitions.hex_95.hex_3f.Def_Development_AutomorphicArithmetic_DivisorFrames_FibreHermitianEmbedding
import Definitions.hex_6a.hex_d1.Def_Development_AutomorphicArithmetic_DivisorFrames_DualNumberTangentCoordinates
import Definitions.hex_be.hex_de.Def_Development_AutomorphicArithmetic_DivisorFrames_LieLatticeGenerator
import Definitions.hex_94.hex_86.Def_Development_AutomorphicArithmetic_DivisorFrames_LatticeGradingLogProduct
import Definitions.hex_83.hex_c6.Def_Development_AutomorphicArithmetic_DivisorFrames_PadicLogSumEqArchimedean
import Definitions.hex_07.hex_86.Def_Development_AutomorphicArithmetic_DivisorFrames_CoordinateEigenframeHeight
import Definitions.hex_4e.hex_f2.Def_Development_AutomorphicArithmetic_DivisorFrames_PosDefLetterBlockMatrix
import Definitions.hex_15.hex_70.Def_Development_AutomorphicArithmetic_DivisorFrames_HermitianDistinctLettersOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Cartier
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LieHt GlobalTheory.LieRead GlobalTheory.GradedNorm GlobalTheory.Mean4O
open scoped ComplexOrder
set_option autoImplicit false
namespace GlobalTheory.OmRead
section Free
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Z : Model Xo c β}
  {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F} (Y : FlagCpt Z e)
end Free
end GlobalTheory.OmRead


