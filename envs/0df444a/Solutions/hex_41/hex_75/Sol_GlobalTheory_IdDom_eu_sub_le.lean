-- Prove2me | solution 1 for GlobalTheory.IdDom.eu_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:32:20.616169+00:00
-- url     : https://prove2.me/submissions/194dff19-5499-4a2a-b619-ba5e3b0126b3

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_54.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEmbeddingStabilizerStatement
import Definitions.hex_5c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LongElementEmbeddingNormStatement
import Definitions.hex_dc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumProdNormLeOfProdNormLowerBoundStatement
import Definitions.hex_d4.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnfoldTsumAlongSubgroupStatement
import Definitions.hex_84.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousRealPlacesMatrixCoefficientProductStatement
import Definitions.hex_93.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsOpenCongruenceEmbeddingStatement
import Definitions.hex_60.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRationalImageRationalPointMulVecStatement
import Definitions.hex_fc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeSumLongVectorsDecayWeightLeStatement
import Definitions.hex_bf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PoincareSeriesIdentityTermDominates
import Theorems.hex_f4.hex_03.Thm_Formalism_L2_Col_GFamS_Ev_norm_eq
import Theorems.hex_4c.hex_39.Thm_Formalism_L2_Col_GFam_Ev_norm_eq
import Theorems.hex_dd.hex_fe.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_AdmissibleUnits_norm_eq
import Theorems.hex_7c.hex_b1.Thm_Formalism_L2_Th1_D_BrC_norm_sub_le
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.IdDom
namespace GlobalTheory.IdDom
theorem _root_.solution {n : ℕ} (u u' : Fin n → ℂ) : eu (u - u') ≤ eu u + eu u' := by
  have h : ∀ y : Fin n → ℂ, eu y = ‖(WithLp.toLp 2 y : EuclideanSpace ℂ (Fin n))‖ := fun y => by
    rw [EuclideanSpace.norm_eq]; rfl
  rw [h, h, h, WithLp.toLp_sub]; exact norm_sub_le _ _
end GlobalTheory.IdDom
