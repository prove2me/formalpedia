-- Prove2me | Definitions.hex_ed.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatios
-- name    : GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_HeckeRatios
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:15.201771+00:00
-- url     : https://prove2.me/theorems/edfd2924-d0ef-53bb-a906-726837b88d6f
-- title:
--   Hecke Ratios
-- statement:
--   Definitions and structural lemmas for Hecke Ratios, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ChowlaSelberg/HeckeRatios.lean

import Mathlib
import Definitions.hex_67.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_ChowlaSelberg_Statements
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.ChowlaSelberg
open UpperHalfPlane ModularForm
open scoped Real
noncomputable section
def mulPoint (n : ℕ+) (τ : ℍ) : ℍ := (⟨(n : ℝ), by positivity⟩ : {x : ℝ // 0 < x}) • τ
def divPoint (n : ℕ+) (a : ℕ) (τ : ℍ) : ℍ :=
  (⟨(n : ℝ)⁻¹, by positivity⟩ : {x : ℝ // 0 < x}) • ((a : ℝ) +ᵥ τ)
def heckeRatios (n : ℕ+) (τ : ℍ) : Multiset ℂ :=
  ((n : ℂ) ^ 12 * discriminant (mulPoint n τ) / discriminant τ) ::ₘ
    (Multiset.range n).map fun a ↦ discriminant (divPoint n a τ) / discriminant τ
def HasIntegralLaurentQExpansion (f : ℍ → ℂ) : Prop :=
  ∃ (N : ℕ) (c : ℕ → ℤ) (A : ℝ), ∀ τ : ℍ, A < τ.im →
    HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ ^ N * f τ)
end
end GroundTheory.Heights₂.Heights.ChowlaSelberg


