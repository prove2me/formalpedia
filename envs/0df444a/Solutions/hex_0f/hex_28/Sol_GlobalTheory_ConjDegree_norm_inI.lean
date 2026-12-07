-- Prove2me | solution 1 for GlobalTheory.ConjDegree.norm_inI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:04.236644+00:00
-- url     : https://prove2.me/submissions/06eea76a-02cc-4568-8455-7ada6ec17318

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedTensorInj
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqZeroOfStable
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegree
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_1d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConjugateNotMemFiltrationOne
import Theorems.hex_3a.hex_d5.Thm_GlobalTheory_ConjDegree_basisC_apply
import Theorems.hex_52.hex_74.Thm_GlobalTheory_ConjNorm_norm_map
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open GlobalTheory.MemLoc GlobalTheory.ConjNorm Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ConjDegree
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied l P AI) (K : FinExt l)
namespace GlobalTheory.ConjDegree
theorem _root_.solution (c : ↥(OL K)) :
    Algebra.norm (Per.Acris l) (inI K c) = aC l (wA l (fK K) (Algebra.norm (W0 K) c)) :=
  norm_map (Module.Free.chooseBasis (W0 K) ↥(OL K)) (basisC K) ((aC l).comp (wA l (fK K)).toRingHom) (inI K)
    (fun w => (inC_wA K w).symm) (fun i => (basisC_apply K i).symm) c
end GlobalTheory.ConjDegree
