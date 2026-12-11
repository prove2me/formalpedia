-- Prove2me | Definitions.hex_93.hex_c5.Def_EulerChunk3641_010cb_e
-- name    : EulerChunk3641_010cb_e
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:02:19.90924+00:00
-- url     : https://prove2.me/theorems/93c5415d-6ae7-5c9a-be27-476c7baaa78b
-- title:
--   Euler chunk 010cb_e
-- statement:
--   Euler 010cb_e (piece 5/6 of burned 010cb split) after 010cb_d. Predecessor EulerChunk3641_010cb_d job a60f6f10 PUBLISHED theorem bdf5c3ab-9ae0-50f8-a216-31ecfe9e2a6c this run (harvest-run102-job-a60f6f10.json asserted; run101 COMPILING); metadata STAGED-VERIFIED-PENDING-GATE narrow-sbx lake build OK, gate FULL64 79ab3d9a (metadata carries no sha field); L1 import Definitions.Def_EulerChunk3641_010cb_d; 0 bans incl comments; stripped name EulerChunk3641_010cb_e. Next strictly 010cb_c2.
-- source:
--   Local v4.33.1 port; see euler/010cb_e/chunk_010cb_e.lean (gate run102).

import Definitions.hex_bd.hex_f5.Def_EulerChunk3641_010cb_d
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Adjugate

section EulerChunkUnit

/-! The actual smooth representative retains the proved compact spatial support of its L² class. -/

noncomputable section

namespace EulerCylinderSmoothOrbit

open Set MeasureTheory EulerSmoothLimit EulerLiftedGradientSpace EulerMetricTransport
  EulerLpSupportedSubspace EulerLpCylinderTranslation EulerLpCylinderPaths

variable (period : ℝ) [Fact (0 < period)]

/-- Vanishing outside a closed support region passes from the actual L² class to its smooth representative. -/
theorem representative_zero_outside (S : Set Space) (hS : MeasurableSet S) (hSc : IsClosed S)
    (u : LiftL2 period) (hu : SmoothOrbit period u) (hs : u ∈ Supported period Space S hS)
    (x : LiftDomain period) (hx : x.1 ∉ S) : representative period u hu x = 0 := by
  have hset : IsClosed (spatialSet period S) := hSc.preimage continuous_fst
  have hout : (representative period u hu) =ᵐ[(liftMeasure period).restrict (spatialSet period S)ᶜ]
      (fun _ => 0) := by
    apply (ae_restrict_iff' hset.measurableSet.compl).2
    filter_upwards [(mem_supportedSpace_ae _ _ _ u).1 hs,representative_ae period u hu] with y hy he hnot
    exact he.symm.trans (hy hnot)
  exact Measure.eqOn_open_of_ae_eq hout hset.isOpen_compl
    (smoothField_continuous period _ (representative_smooth period u hu)).continuousOn
    continuous_const.continuousOn hx

/-- The actual topological support is contained in the same closed spatial support. -/
theorem representative_tsupport_subset (S : Set Space) (hS : MeasurableSet S) (hSc : IsClosed S)
    (u : LiftL2 period) (hu : SmoothOrbit period u) (hs : u ∈ Supported period Space S hS) :
    tsupport (representative period u hu) ⊆ spatialSet period S := by
  apply closure_minimal _ (hSc.preimage continuous_fst)
  intro x hx
  by_contra hnot
  exact hx (representative_zero_outside period S hS hSc u hu hs x hnot)

/-- Compact spatial support remains compact after adjoining the periodic angle. -/
theorem representative_hasCompactSupport (S : Set Space) (hS : MeasurableSet S) (hSc : IsCompact S)
    (u : LiftL2 period) (hu : SmoothOrbit period u) (hs : u ∈ Supported period Space S hS) :
    HasCompactSupport (representative period u hu) := by
  have hcompact : IsCompact (spatialSet period S) := by
    have he : spatialSet period S = S ×ˢ (univ : Set (AddCircle period)) := by
      ext x
      simp only [spatialSet,mem_preimage,mem_prod,mem_univ,and_true]
    rw [he]
    exact hSc.prod isCompact_univ
  exact hcompact.of_isClosed_subset (isClosed_tsupport _)
    (representative_tsupport_subset period S hS hSc.isClosed u hu hs)

end EulerCylinderSmoothOrbit
end
end EulerChunkUnit


