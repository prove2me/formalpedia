-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.IntCoord.smul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:56:29.3774+00:00
-- url     : https://prove2.me/submissions/fc606e99-a3d8-47e1-9c27-7e4ff9478714

import Mathlib
import Definitions.hex_7b.hex_f0.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_GENSL
import Definitions.hex_0f.hex_09.Def_GroundTheory_GlobalFields_SemilocalAlgebras_NormTrace
import Definitions.hex_d3.hex_b1.Def_GroundTheory_HeightsAndTheta_Theta_WeilNonarchProps
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_db.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralBasisLocalIntegrality
import Theorems.hex_25.hex_9a.Thm_GlobalTheory_CompanionTheory_IntCoord_mem_O_iff
import Theorems.hex_e8.hex_08.Thm_GroundTheory_Global_IdeleClassLimit_smul_def
import Theorems.hex_56.hex_e6.Thm_GroundTheory_Global_valued_algebraMap_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3.R (G2 Jd md KA LInv pri dia2 pt)
open scoped NumberField.AdeleRing ValuativeRel ComplexConjugate
open GroundTheory.Global.AdicLiesOver
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IntCoord
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.IntCoord
theorem _root_.solution (v : Pl) (w : PlK K) [w.asIdeal.LiesOver v.asIdeal] {a : Qv v} {b : Kv K w}
    (ha : a ∈ 𝒪[Qv v]) (hb : b ∈ 𝒪[Kv K w]) : a • b ∈ 𝒪[Kv K w] := by
  rw [Algebra.smul_def]
  refine mul_mem ?_ hb
  rw [mem_O_iff, valued_algebraMap_adicCompletion v w a]
  exact pow_le_one' ((mem_O_iff v a).1 ha) _
end GlobalTheory.CompanionTheory.IntCoord
