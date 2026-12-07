-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilGaussScale.mul_mem_valBall_add_ord_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:27:20.595483+00:00
-- url     : https://prove2.me/submissions/249e3254-bc5d-4b38-95c9-2cc38cdc75df

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_93.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormFormBallIntegralScaling

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilGaussScale
namespace GlobalTheory.CompanionTheory.WeilGaussScale
theorem _root_.solution {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {t : K} (ht : t ≠ 0) (n : ℤ) (u : K) :
    t * u ∈ (valBall K (n + ord t) : Set K) ↔ u ∈ (valBall K n : Set K) := by
  rw [← smul_valBall ht n, ← smul_eq_mul]
  exact Set.smul_mem_smul_set_iff₀ ht _ _
end GlobalTheory.CompanionTheory.WeilGaussScale
