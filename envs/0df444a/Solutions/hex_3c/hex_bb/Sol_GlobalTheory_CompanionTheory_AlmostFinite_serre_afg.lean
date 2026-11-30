-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AlmostFinite.serre_afg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:08:04.444992+00:00
-- url     : https://prove2.me/submissions/1bbdba5d-d7a8-421f-9e26-9debf3673917

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_35.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFinitelyGeneratedSerreClass
import Theorems.hex_c7.hex_b5.Thm_GlobalTheory_CompanionTheory_AlmostFinite_afg_mid

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlmostFinite
namespace GlobalTheory.CompanionTheory.AlmostFinite
theorem _root_.solution : ∀ (R : Type) [CommRing R] (I : Ideal R) (c : R), I.FG → IsNilpotent I → I.IsPrime →
    (∀ x y : R, x ∈ Ideal.span {y} ⊔ I ∨ y ∈ Ideal.span {x} ⊔ I) → (∀ x : R, x ∉ I → ∃ n : ℕ, c ^ n ∈ Ideal.span {x} ⊔ I) →
    ∃ 𝒮 : Serre.{1} R, ∀ (M : Type 1) [AddCommGroup M] [Module R M], 𝒮.P M ↔ AFG c M := by
  intro R _ I c hI hnil _ _ hc
  refine ⟨⟨fun M _ _ => AFG c M, fun M _ _ _ => ⟨0, ⊥, Submodule.fg_bot, fun x => ?_⟩,
    fun M₁ M₂ M₃ _ _ _ _ _ _ f g hfg h₁ h₃ => afg_mid hI hnil hc f g hfg h₁ h₃⟩,
    fun M _ _ => Iff.rfl⟩
  simp [Subsingleton.elim x 0]
end GlobalTheory.CompanionTheory.AlmostFinite
