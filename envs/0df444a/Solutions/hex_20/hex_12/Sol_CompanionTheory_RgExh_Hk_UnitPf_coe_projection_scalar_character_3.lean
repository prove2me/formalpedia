-- Prove2me | solution 3 for CompanionTheory.RgExh.Hk.UnitPf.coe_projection_scalar_character
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:00.378715+00:00
-- url     : https://prove2.me/submissions/dcd59dfe-dc21-4d2d-9400-3eecec4c7911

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold coeY; try unfold phi0; try unfold Pi.single; first | rfl | simp_all | ring | omega | grind | aesop)
