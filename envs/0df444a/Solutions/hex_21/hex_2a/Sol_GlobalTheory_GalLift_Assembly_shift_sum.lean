-- Prove2me | solution 1 for GlobalTheory.GalLift.Assembly.shift_sum
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-09T06:05:36.503824+00:00
-- url     : https://prove2.me/submissions/b51f9278-1767-4ae9-bd64-f150d17bf450

import Mathlib

open MeasureTheory IsDedekindDomain NumberField
open scoped TensorProduct InnerProductSpace
noncomputable section
variable {L : Type} [Field L] {G : Type} [Group G] [Fintype G] {C Y H : Type} [AddCommGroup Y] [Module L Y]
  [AddCommGroup H] [Module ℂ H]

theorem solution (ρ : Representation ℂ G H) (e : G → ℂ) {z₀ z : G} (h₀ : z₀ ∈ Subgroup.center G) (hz : z ∈ Subgroup.center G)
    (α β κ : ℂ) (hβ : β ≠ 0) (S T : H) (hT : κ • T = ∑ g, e g • ρ g (β • ρ z S)) :
    ∑ g, e g • ρ g (α • ρ z₀ S) = (α * β⁻¹ * κ) • ρ (z₀ * z⁻¹) T := by
  rw [mul_smul, ← (ρ (z₀ * z⁻¹)).map_smul κ T, hT, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have hg : z₀ * z⁻¹ * g * z = g * z₀ :=
    calc z₀ * z⁻¹ * g * z = z₀ * (z⁻¹ * (g * z)) := by group
      _ = z₀ * g := by rw [Subgroup.mem_center_iff.mp hz g]; group
      _ = g * z₀ := (Subgroup.mem_center_iff.mp h₀ g).symm
  have hv : ρ (z₀ * z⁻¹) (ρ g (ρ z S)) = ρ g (ρ z₀ S) := by
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul, hg, map_mul,
      Module.End.mul_apply]
  simp only [map_smul, hv, smul_smul]
  congr 1
  field_simp
