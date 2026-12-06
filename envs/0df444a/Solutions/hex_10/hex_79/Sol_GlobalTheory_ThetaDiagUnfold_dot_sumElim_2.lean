-- Prove2me | solution 2 for GlobalTheory.ThetaDiagUnfold.dot_sumElim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T03:08:47.300797+00:00
-- url     : https://prove2.me/submissions/ade9942e-3280-4f08-a5c1-d560c9354b40

import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_1e.hex_28.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_SqNormIntegralFundamentalDomainEqL2NormSq
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDiagInt
import Definitions.hex_bb.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatPairIff
import Definitions.hex_6b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemRatVecIff
import Definitions.hex_4b.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundDomainRationalPointsAdeleTupleFinitePo
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMem
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParsevalFundamentalDomainTheta
import Definitions.hex_9d.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAdelicThetaSumSqParsevalSecondVariable
import Definitions.hex_ee.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDiagonalThetaSecondVariableDiagonal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.ThetaDiagUnfold
theorem solution {R : Type} [CommSemiring R] {κ : Type} [Fintype κ] (a b c d : κ → R) :
    Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by
  simp [dotProduct, Fintype.sum_sum_type]
