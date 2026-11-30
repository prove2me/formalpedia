-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_exists_decomp_3dc8e05e4f35
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:59:50.095461+00:00
-- url     : https://prove2.me/submissions/c9407b20-963c-44d7-9501-2cdf9f36f70e

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
  Matrix
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
variable {K : Type} [Field K] [NumberField K] {i : ℕ}
namespace GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
theorem _root_.solution {F F' : HermLattice K i} (hle : F'.lattice ≤ F.lattice)
    (hcov : ∀ N : Submodule (𝓞 K) (Fin i → K), F'.lattice ≤ N → N ≤ F.lattice → N = F'.lattice ∨ N = F.lattice)
    {y : Fin i → K} (hyF : y ∈ F.lattice) (hy : y ∉ F'.lattice) {x : Fin i → K} (hx : x ∈ F.lattice) :
    ∃ z ∈ F'.lattice, ∃ μ : 𝓞 K, x = z + μ • y := by
  have hsup : F'.lattice ⊔ Submodule.span (𝓞 K) {y} = F.lattice := by
    rcases hcov _ le_sup_left (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).mpr hyF)) with h | h
    · exact absurd (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)) hy
    · exact h
  rw [← hsup, Submodule.mem_sup] at hx
  obtain ⟨z, hz, w, hw, rfl⟩ := hx
  obtain ⟨μ, rfl⟩ := Submodule.mem_span_singleton.mp hw
  exact ⟨z, hz, μ, rfl⟩
end GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
