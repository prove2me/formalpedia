-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.UnramDual.map_le_one_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:38:49.725639+00:00
-- url     : https://prove2.me/submissions/473422e8-06a0-4f8e-821c-7ed32af7092c

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_3f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDualFamilyHolds
import Theorems.hex_e1.hex_e2.Thm_GlobalTheory_CompanionTheory_UnramDual_ints
import Theorems.hex_07.hex_51.Thm_GlobalTheory_CompanionTheory_UnramDual_algebraMap_le_one
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_CompanionTheory_UnramDual_isIntegral_of_basis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnramDual
noncomputable section
open ValuativeRel PositivityTheory.Rg.Tf.Loc
variable {k E : Type} [Field k] [ValuativeRel k] [Field E] [ValuativeRel E] [Algebra k E]
  [ValuativeExtension k E]
namespace GlobalTheory.CompanionTheory.UnramDual
theorem _root_.solution {n : Type} [Fintype n] (b : Module.Basis n k E)
    (hbi : ∀ i, b i ∈ intO E) (hbr : ∀ x : E, x ∈ intO E ↔ ∀ i, b.repr x i ∈ intO k)
    (τ : E ≃ₐ[k] E) {x : E} (hx : valuation E x ≤ 1) : valuation E (τ x) ≤ 1 := by
  have h1 : IsIntegral 𝒪[k] (τ x) := by
    have := (isIntegral_of_basis b hbi hbr hx).map ((τ : E →ₐ[k] E).restrictScalars 𝒪[k])
    simpa using this
  obtain ⟨p, hp, hp0⟩ := h1
  let φ : 𝒪[k] →+* RO E :=
    { toFun := fun r => ⟨algebraMap k E r, algebraMap_le_one E (a := (r : k)) r.2⟩
      map_one' := by ext; simp
      map_mul' := fun a c => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a c => by ext; simp }
  have h2 : IsIntegral (RO E) (τ x) := by
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact hp0
  exact (ints (E := E)).mem_of_integral h2
end GlobalTheory.CompanionTheory.UnramDual
