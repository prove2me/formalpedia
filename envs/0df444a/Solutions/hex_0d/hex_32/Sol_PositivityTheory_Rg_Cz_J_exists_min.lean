-- Prove2me | solution 1 for PositivityTheory.Rg.Cz.J.exists_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T17:20:18.52989+00:00
-- url     : https://prove2.me/submissions/d9188e8b-5087-4444-b027-87bdcdfa857f

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_be.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneParameterSubgroupExists
import Definitions.hex_91.hex_8b.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_MatrixConjugateSums_Summand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J
variable {I G : Type} [Fintype I] [DecidableEq I] (T : G → Matrix I I ℂ)
variable {T}
namespace PositivityTheory.Rg.Cz.J
theorem _root_.solution {D : Submodule ℂ (I → ℂ)} (hD : ∀ g, ∀ v ∈ D, T g *ᵥ v ∈ D) {v₀ : I → ℂ} (hv : v₀ ∈ D)
    (h0 : v₀ ≠ 0) :
    ∃ S, Good T D v₀ S ∧ ∀ S', Good T D v₀ S' → Module.finrank ℂ S ≤ Module.finrank ℂ S' := by
  classical
  let D' : Submodule ℂ (EuclideanSpace ℂ I) := D.comap (WithLp.linearEquiv 2 ℂ (I → ℂ)).toLinearMap
  have hD' : Good T D v₀ D' := by
    refine ⟨fun g v hv => ?_, fun v hv => hv, WithLp.toLp 2 v₀, hv, ?_⟩
    · exact hD g _ hv
    · rw [inner_self_ne_zero]
      intro h; exact h0 (congrArg WithLp.ofLp h)
  have hex : ∃ n, ∃ S, Good T D v₀ S ∧ Module.finrank ℂ S = n := ⟨_, D', hD', rfl⟩
  obtain ⟨S, hS, hn⟩ := Nat.find_spec hex
  exact ⟨S, hS, fun S' h' => hn ▸ Nat.find_min' hex ⟨S', h', rfl⟩⟩
end PositivityTheory.Rg.Cz.J
