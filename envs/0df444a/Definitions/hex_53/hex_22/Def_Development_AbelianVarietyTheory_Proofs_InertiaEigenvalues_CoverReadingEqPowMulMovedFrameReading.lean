-- Prove2me | Definitions.hex_53.hex_22.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverReadingEqPowMulMovedFrameReading
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverReadingEqPowMulMovedFrameReading
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:52:35.117398+00:00
-- url     : https://prove2.me/theorems/53223240-c091-548e-bde1-01893336ec77
-- title:
--   Cover Reading Eq Pow Mul Moved Frame Reading
-- statement:
--   Definitions and structural lemmas for Cover Reading Eq Pow Mul Moved Frame Reading, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverReadingEqPowMulMovedFrameReading.lean

import Mathlib
import Definitions.hex_1c.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IntFormsSubset
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_XiValIffXiAt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_CoeSelfDualLatticeInFrameCoordinatesEq
import Definitions.hex_32.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsObjMapOfCoprime
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ValuesAlgIffValuesUnitOfNe
import Definitions.hex_9c.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FrameUniformEmbeddingSecond
import Definitions.hex_94.hex_55.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeEmbeddingLiftDatumHermitianSpace
import Definitions.hex_6e.hex_60.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_DetOfTriangular
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_6e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0CompLinear
import Definitions.hex_31.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TransvectionEq
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_7e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MarkedLatticeIsometryDoubleCosetMove
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Definitions.hex_39.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPinnedOfIsUnf
import Definitions.hex_e6.hex_a5.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_OrthonormalBaseFrameNeg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj GlobalTheory.CoverRead GlobalTheory.Member GlobalTheory.CompRat GlobalTheory.FinalJoin
open scoped TensorProduct Matrix
noncomputable section
namespace GlobalTheory.CoverFrameRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Lattice
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end Lattice
section Geo
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : Moduli Dw l} {c : Coeff l} {n : ℕ}
end Geo
section Read
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi
end Read
end GlobalTheory.CoverFrameRead


