-- Prove2me | Definitions.hex_13.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_Latfil
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_Latfil
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:55:04.636301+00:00
-- url     : https://prove2.me/theorems/13a4173e-cff7-5788-b08d-e5a1b1adb98b
-- title:
--   Latfil
-- statement:
--   Definitions and structural lemmas for Latfil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/Latfil.lean

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_6a.hex_d9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_NegWeightLe
import Definitions.hex_15.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_Satfil
import Theorems.hex_98.hex_77.Thm_UpperTheory_V_Alg_M_fil_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M
section SlopeTestRemainingChoices
variable {O A E τ : Type} [CommRing O] [CommRing A] [Algebra O A] [CommRing E] [Algebra O E]
  (𝒜 : ℤ → Submodule O A) [GradedAlgebra 𝒜] (wt : τ → ℤ) (φ : A →ₐ[O] MvPowerSeries τ E)
theorem mem_fil_zero (g : MvPowerSeries τ E) : g ∈ fil E wt 0 :=
  fun _ h => absurd h (Nat.not_lt_zero _)
theorem fil_mul {a b : ℕ} {g h : MvPowerSeries τ E} (hg : g ∈ fil E wt a) (hh : h ∈ fil E wt b) :
    g * h ∈ fil E wt (a + b) := (fil_holds E τ wt a b g h hg hh).1
def sf (j : ℤ) (n : ℕ) : Submodule (𝒜 0) A where
  carrier := {f | f ∈ 𝒜 j ∧ φ f ∈ fil E wt n}
  add_mem' hf hg := ⟨add_mem hf.1 hg.1, by rw [map_add]; exact add_mem hf.2 hg.2⟩
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  smul_mem' c f hf := by
    refine ⟨(oz 𝒜 j).smul_mem c hf.1, ?_⟩
    show φ ((c : A) * f) ∈ fil E wt n
    have := fil_mul wt (mem_fil_zero wt (φ (c : A))) hf.2
    rwa [zero_add, ← map_mul] at this
end SlopeTestRemainingChoices


