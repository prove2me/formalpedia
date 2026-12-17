-- Prove2me | solution 1 for P2M_GlobalTheory_IdDom_nrm_nonneg__9b8cdcc19cac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:01:14.657358+00:00
-- url     : https://prove2.me/submissions/263ed90e-2c18-474f-ae92-c4bf0a79a8ca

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
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank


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
theorem _root_.solution {D : D7} (θ : InfFam D) {V : HSp D} (B : Fr V) (g : GA D V) (τ : D.what₂.Tau)
    (y : Fin V.rank → D.host.E) : 0 ≤ nrm θ B g τ y := Real.sqrt_nonneg _
end GlobalTheory.IdDom
