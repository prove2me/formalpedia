-- Prove2me | solution 1 for GlobalTheory.RSTheta.rowGL_single
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:17:53.438951+00:00
-- url     : https://prove2.me/submissions/ef7a2d64-6f35-4a6e-881d-99ac15b8292e

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_b2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainIUnion
import Definitions.hex_12.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFiniteMeasureQuotMeasure
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.ThetaPoisson GroundTheory.Global
open scoped ComplexConjugate nonZeroDivisors
open GlobalTheory GlobalTheory.RSTheta
variable {R : Type} [CommRing R] {a : ℕ}
theorem solution (ℓ : Fin a) : rowGL ℓ (Pi.single ℓ (1 : R)) = 1 := by
  unfold rowGL
  split_ifs with h
  · ext i j
    simp only [IsUnit.unit_spec, Units.val_one]
    by_cases hi : i = ℓ
    · subst hi; simp [rowMat, Matrix.one_apply, Pi.single_apply, eq_comm]
    · simp [rowMat, Matrix.updateRow_ne hi]
  · rfl
