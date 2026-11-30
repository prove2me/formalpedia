-- Prove2me | solution 1 for GlobalTheory.PadicCocycleLift.IsCocycleThree.cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:22.698098+00:00
-- url     : https://prove2.me/submissions/8e5a5797-a709-4b3e-a298-f001255c8cdf

import Mathlib
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_50.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModLThreeCocycleCondition
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.GaloisCohomology
open GlobalTheory GlobalTheory.PadicCocycleLift
variable {l : ℕ} [Fact l.Prime]
variable {Γ : Type} [Group Γ]
namespace GlobalTheory.PadicCocycleLift
namespace IsCocycleThree
theorem _root_.solution {χ : Γ → ℤ_[l]} {c c' : Γ × Γ × Γ → ℤ_[l]} (hc : IsCocycleThree χ c)
    {a : ℤ_[l]} (ha : a ≠ 0) (e : ∀ p, c p = a * c' p) : IsCocycleThree χ c' := by
  intro g h k m
  have := hc g h k m
  simp only [e] at this
  apply mul_left_cancel₀ ha
  linear_combination this
end IsCocycleThree
end GlobalTheory.PadicCocycleLift
