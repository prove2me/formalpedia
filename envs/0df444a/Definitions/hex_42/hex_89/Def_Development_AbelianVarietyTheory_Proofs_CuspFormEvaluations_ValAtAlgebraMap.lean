-- Prove2me | Definitions.hex_42.hex_89.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ValAtAlgebraMap
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T01:37:49.326052+00:00
-- url     : https://prove2.me/theorems/428964ad-5502-57b0-b45e-664ff1108a84
-- title:
--   Val At Algebra Map
-- statement:
--   Definitions and structural lemmas for Val At Algebra Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ValAtAlgebraMap.lean

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_ae.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_GamAt
import Definitions.hex_17.hex_ec.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_TheoremZeroOfReducedInputs
import Definitions.hex_1f.hex_2c.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_LiftIndexPowFourLeDegree
import Definitions.hex_0a.hex_f6.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AdmissibleModuleIffLatticeQuotients
import Definitions.hex_40.hex_b7.Def_Formalism_LocalToGlobal_ProjectiveLattices_ArchimedeanQuadraticData_MaximalCuspKernels_KerExistsStatement
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_43.hex_ed.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_SupBoundPageRows
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_29.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_JInjRdOf
import Definitions.hex_4d.hex_15.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspMulOf
import Definitions.hex_c5.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_CurvNumStatementPf
import Definitions.hex_a7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_FirstMinimumInvariantContinuousPosOnFrames
import Definitions.hex_fa.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunWeightDom
import Definitions.hex_4c.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MarginsOfGaps
import Definitions.hex_3c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsBaseEmbeddingReadingForms
import Definitions.hex_67.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsIsHomogeneousAevalEqZero
import Definitions.hex_d0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_MemSpanCuspReadingsIffComponents
import Definitions.hex_15.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ComponentModelWeightDimensionDictionary
import Theorems.hex_3f.hex_bb.Thm_Formalism_L2_Pj_evalAt_one
import Theorems.hex_ca.hex_18.Thm_Formalism_L2_Pj_rdU_mul
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_db.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_rdU_apply_dom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.RunIn GlobalTheory.Shares
noncomputable section
namespace GlobalTheory.ArchInputs
section Model
open ReciprocityTheory.ChartRestriction.G.I2 (phiFD PT)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end Model
section Record
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ) (hj : InR D j)
def valAt (k : (T.U j T.σ₀).Comp) (x : ((T.U j T.σ₀).X k).dom) : T.R j →+* ℂ where
  toFun f := rdU (T.U j T.σ₀) f k x.1
  map_zero' := by rw [map_zero]; rfl
  map_add' f g := by rw [map_add]; rfl
  map_mul' f g := by rw [rdU_mul]; rfl
  map_one' := by
    rw [ReciprocityTheory.ChartRestriction.G.PullbackSections.rdU_apply_dom]
    exact congrArg (toC (σ := T.σ₀)) (evalAt_one _ _ ((T.U j T.σ₀).un k x) (h.unTest j hj T.σ₀ T.good_σ₀ k x))
end Record
end GlobalTheory.ArchInputs


