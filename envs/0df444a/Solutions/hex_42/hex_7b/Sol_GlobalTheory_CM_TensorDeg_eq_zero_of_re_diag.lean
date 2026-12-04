-- Prove2me | solution 1 for GlobalTheory.CM.TensorDeg.eq_zero_of_re_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:49:08.320481+00:00
-- url     : https://prove2.me/submissions/cdffb6e0-adfe-4b89-afc8-c1ef8db46e52

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_1a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SingleMemSpanIffOfSelfDual
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_7d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveLieCharacterOfAdjoinGenerator
import Definitions.hex_a8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormSumSum
import Definitions.hex_1c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieTensorLine
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeFormStatement
import Definitions.hex_c6.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegDualLineCmIdealStatement
import Definitions.hex_f5.hex_23.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraSquaredLengthCompPairingHomStatement
import Definitions.hex_5e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFractionalIdealTraceFormRankOneStatement
import Definitions.hex_a3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TwoMulDegreeEigenLatticeTensorRankOne
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.TensorDeg
namespace GlobalTheory.CM.TensorDeg
theorem _root_.solution {L : Type} [AddCommGroup L] (B : L → L → ℂ) (W : L → L) (l : ℂ) (hl : l.im ≠ 0)
    (hadd : ∀ a b c, B a (b + c) = B a b + B a c) (hsym : ∀ a b, starRingEnd ℂ (B a b) = B b a)
    (hW : ∀ a b, B a (W b) = l * B a b) (hd : ∀ a, (B a a).re = 0) (a b : L) : B a b = 0 := by
  have hre : ∀ a b, (B a b).re = (B b a).re := fun a b => by rw [← hsym a b, Complex.conj_re]
  have h0 : ∀ a b, (B a b).re = 0 := fun a b => by
    have h1 := hd (a + b)
    rw [hadd, Complex.add_re, hre (a + b) a, hre (a + b) b, hadd, hadd, Complex.add_re, Complex.add_re, hd, hd,
      hre b a] at h1
    linarith
  have h2 := h0 a (W b)
  rw [hW, Complex.mul_re, h0, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h2
  exact Complex.ext (h0 a b) (h2.resolve_left hl)
end GlobalTheory.CM.TensorDeg
