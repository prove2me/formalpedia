-- Prove2me | Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T19:05:09.339738+00:00
-- url     : https://prove2.me/theorems/68cb945a-b0b4-5992-b8e0-fc54a011092a
-- title:
--   Norm Lt One Of Irreducible
-- statement:
--   Definitions and structural lemmas for Norm Lt One Of Irreducible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/SmoothGaloisGeometry/NormLtOneOfIrreducible.lean

import Mathlib
import Definitions.hex_c8.hex_bf.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HarishChandraFormulaStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
namespace CrystallineSemistableComparison
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
theorem mem_OK (x : K) : x ∈ OK l K ↔ ‖(x : PadicAlgCl l)‖ ≤ 1 := by
  show (x : PadicAlgCl l) ∈ GroundTheory.PAdicHodge.normInteger (PadicAlgCl l) ↔ _
  exact GroundTheory.PAdicHodge.mem_normInteger
theorem norm_OK_le (a : OK l K) : ‖((a : K) : PadicAlgCl l)‖ ≤ 1 := (mem_OK _).1 a.2
theorem isUnit_OK_iff (a : OK l K) : IsUnit a ↔ ‖((a : K) : PadicAlgCl l)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 := norm_OK_le (u : OK l K)
    have h2 := norm_OK_le ((u⁻¹ : (OK l K)ˣ) : OK l K)
    have h3 : ((((u : OK l K) : K) : PadicAlgCl l)) * (((((u⁻¹ : (OK l K)ˣ) : OK l K) : K) : PadicAlgCl l)) = 1 := by
      have := congrArg (fun z : OK l K => ((z : K) : PadicAlgCl l)) u.mul_inv
      exact this
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    refine le_antisymm h1 ?_
    calc (1 : ℝ) = _ := h4.symm
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) h2
  · intro h
    have ha : (a : K) ≠ 0 := by
      intro e; rw [e] at h; simp at h
    refine isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, (mem_OK _).2 ?_⟩, Subtype.ext ?_⟩
    · rw [IntermediateField.coe_inv, norm_inv, h, inv_one]
    · show (a : K) * (a : K)⁻¹ = 1
      exact mul_inv_cancel₀ ha
variable [FiniteDimensional ℚ_[l] K]
instance : IsLocalRing (OK l K) := .of_nonunits_add fun a b ha hb => by
  rw [mem_nonunits_iff, isUnit_OK_iff] at *
  have h1 := lt_of_le_of_ne (norm_OK_le a) ha
  have h2 := lt_of_le_of_ne (norm_OK_le b) hb
  show ‖((a : K) : PadicAlgCl l) + ((b : K) : PadicAlgCl l)‖ ≠ 1
  exact ((PadicAlgCl.isNonarchimedean l _ _).trans_lt (max_lt h1 h2)).ne
end CrystallineSemistableComparison


