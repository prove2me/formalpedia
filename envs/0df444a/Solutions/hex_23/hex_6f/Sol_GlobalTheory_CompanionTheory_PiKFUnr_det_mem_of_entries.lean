-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PiKFUnr.det_mem_of_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:18.937224+00:00
-- url     : https://prove2.me/submissions/61bba8ab-f667-499b-b317-b3e50f6123e4

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PiKFUnr
namespace GlobalTheory.CompanionTheory.PiKFUnr
theorem _root_.solution {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] {g : Matrix (Fin 2) (Fin 2) K} (h : ∀ i j, g i j ∈ 𝒪[K]) :
    g.det ∈ 𝒪[K] := by
  rw [Matrix.det_fin_two]
  exact sub_mem (mul_mem (h 0 0) (h 1 1)) (mul_mem (h 0 1) (h 1 0))
end GlobalTheory.CompanionTheory.PiKFUnr
