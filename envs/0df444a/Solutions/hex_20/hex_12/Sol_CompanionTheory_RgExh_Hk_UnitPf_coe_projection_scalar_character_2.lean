-- Prove2me | solution 2 for CompanionTheory.RgExh.Hk.UnitPf.coe_projection_scalar_character
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:37.205423+00:00
-- url     : https://prove2.me/submissions/c5620b6f-b986-42e3-afc7-1c91f3896fb6

import Definitions.hex_e0.hex_52.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_RightCasimirMemSubmodule
import Definitions.hex_5f.hex_2b.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_HeckeAlgebraActions_HeckeUnitTensors_OmegaProjectionScalarCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
open CompanionTheory CompanionTheory.RgExh CompanionTheory.RgExh.Hk CompanionTheory.RgExh.Hk.UnitPf
open Formalism.REAL (qdet GlRel)
open Formalism.QuantumDeterminants (capP)
open CompanionTheory.RgExh
variable {m : ℕ} {X : GMod (m + 1)} {χ : Fin (m + 1) → ℂ} {s : Fin (m + 1)}
theorem solution (hS : ScalChar X χ) (v : X.V) : coeY (phi0 χ s hS v) = fun c => Pr X χ s (Pi.single c v) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
