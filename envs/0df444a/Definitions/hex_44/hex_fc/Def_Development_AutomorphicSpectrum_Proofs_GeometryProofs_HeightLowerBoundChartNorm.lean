-- Prove2me | Definitions.hex_44.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_HeightLowerBoundChartNorm
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:11.99976+00:00
-- url     : https://prove2.me/theorems/44fcc3fb-d976-59fe-b1e4-c32a59154f75
-- title:
--   Height Lower Bound Chart Norm
-- statement:
--   Definitions and structural lemmas for Height Lower Bound Chart Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HeightLowerBoundChartNorm.lean

import Mathlib
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_fc.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsFormNotInCoordIdeal
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Ht.SecLow
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Cmp
  GlobalTheory.CompanionTheory.Ar.Ht GlobalTheory.CompanionTheory.Ar.Flat.UnitChart GlobalTheory.CompanionTheory.Ar.Flat.CptIn.Intr
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable {L : Type} [Field L] [NumberField L]
def placeRing (v : FinitePlace L) : ValuationSubring L where
  carrier := {x | v x ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_mul] at *
    exact mul_le_one₀ ha (apply_nonneg v b) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq] at *
    exact (FinitePlace.add_le v a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by
    simp only [Set.mem_setOf_eq] at *
    have : v (-a) = v a := v.1.map_neg a
    rwa [this]
  mem_or_inv_mem' := fun x => by
    change v x ≤ 1 ∨ v x⁻¹ ≤ 1
    rw [map_inv₀]
    rcases le_total (v x) 1 with h | h
    · exact Or.inl h
    · exact Or.inr (inv_le_one_of_one_le₀ h)
end GlobalTheory.CompanionTheory.Ar.Ht.SecLow


