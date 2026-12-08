-- Prove2me | solution 2 for GlobalTheory.LevelHeight.map_mul_three_alt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:37:07.054956+00:00
-- url     : https://prove2.me/submissions/af229c92-4053-4b6f-a941-ad5f6e6ce039

import Mathlib
import Definitions.hex_c8.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerAlong
import Definitions.hex_60.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientHeightLowerBoundShortIsotropicVector
import Definitions.hex_e3.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFinNormComparison
import Definitions.hex_b2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsInfFamAndStdChar
import Definitions.hex_76.hex_79.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNatMulIntegralMatricesSubsetOpenAddSubgrouStatement
import Definitions.hex_fd.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqSumFiniteCoordsOfInfinitePartZeroStatement
import Definitions.hex_16.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteAdeleTensorCoordsMulDenominatorBoundStatement
import Definitions.hex_59.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFixedDenominatorFiniteCoordsIntegralStatement
import Definitions.hex_11.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OpenSubgroupTranslateHeightBound
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition GlobalTheory.MixedTerm
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LevelHeight
open GlobalTheory.HolDict.ShortVec (intRing finPr)
open GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies (finCoord)
theorem solution {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {a b c d : ℕ} (A : Matrix (Fin a) (Fin b) R)
    (B : Matrix (Fin b) (Fin c) R) (C : Matrix (Fin c) (Fin d) R) : (A * B * C).map f = A.map f * B.map f * C.map f := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold map; try unfold A.map; try unfold B.map; first | rfl | omega | ring | norm_num | simp_all | grind)
