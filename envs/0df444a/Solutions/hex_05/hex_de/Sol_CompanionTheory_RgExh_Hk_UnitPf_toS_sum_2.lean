-- Prove2me | solution 2 for CompanionTheory.RgExh.Hk.UnitPf.toS_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T21:11:47.947811+00:00
-- url     : https://prove2.me/submissions/9e399814-3b80-4d17-a360-bf87bd123c14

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

set_option maxHeartbeats 400000 in
theorem solution (g : Fin (m + 1) → (step X (χ s)).V) : toS X χ s (∑ c, g c) = ∑ c, toS X χ s (g c) := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [step, toS]; done)
  | (simp [step, toS] <;> ring)
  | (unfold step toS <;> simp)
  | (simp only [step, toS] <;> rfl)
