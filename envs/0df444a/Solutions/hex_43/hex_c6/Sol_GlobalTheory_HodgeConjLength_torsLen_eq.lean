-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.torsLen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:57:35.958944+00:00
-- url     : https://prove2.me/submissions/8b7db4d1-bc65-4c49-b56e-647c1a77b5d6

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_HodgeConjLength_coe_torsMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HodgeConjLength.coe_torsMap

set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hfg : LinearMap.ker g = LinearMap.range f) (hA : ∀ a : A, a ∈ torsion R A)
    (hC : ∀ c ∈ torsion R C, c ∈ LinearMap.range g) :
    Module.length R (torsion R B) =
      Module.length R (torsion R A) + Module.length R (torsion R C) := by
  refine Module.length_eq_add_of_exact (torsMap f) (torsMap g) ?_ ?_ ?_
  · intro x y hxy
    exact Subtype.ext (hf (congrArg Subtype.val hxy))
  · rintro ⟨c, hc⟩
    obtain ⟨b, rfl⟩ := hC c hc
    obtain ⟨r, hr⟩ := (mem_torsion_iff _).1 hc
    rw [Submonoid.smul_def, ← map_smul] at hr
    have : (r : R) • b ∈ LinearMap.range f := hfg ▸ hr
    obtain ⟨a, ha⟩ := this
    obtain ⟨s, hs⟩ := (mem_torsion_iff _).1 (hA a)
    refine ⟨⟨b, (mem_torsion_iff _).2 ⟨s * r, ?_⟩⟩, rfl⟩
    rw [Submonoid.smul_def] at hs ⊢
    rw [Submonoid.coe_mul, mul_smul, ← ha, ← map_smul, hs, map_zero]
  · intro b
    constructor
    · intro hb
      have : (b : B) ∈ LinearMap.range f := hfg ▸ (congrArg Subtype.val hb : g b = 0)
      obtain ⟨a, ha⟩ := this
      exact ⟨⟨a, hA a⟩, Subtype.ext ha⟩
    · rintro ⟨a, rfl⟩
      have : f a ∈ LinearMap.ker g := hfg ▸ LinearMap.mem_range_self f a
      exact Subtype.ext this
end GlobalTheory.HodgeConjLength
