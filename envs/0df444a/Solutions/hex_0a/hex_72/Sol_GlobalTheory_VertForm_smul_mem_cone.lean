-- Prove2me | solution 1 for GlobalTheory.VertForm.smul_mem_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:51:14.276741+00:00
-- url     : https://prove2.me/submissions/ce20b237-0f41-4125-8522-9de3df918afe

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.Mean4O
open scoped NNReal
open GlobalTheory GlobalTheory.VertForm
universe u
variable {E : Type u} [AddCommGroup E] [Module ℝ E] {D : ℕ}
variable {num : Form E D} {G : Set E}
namespace GlobalTheory.VertForm
theorem _root_.solution {x : E} {c : ℝ} (hc : 0 ≤ c) (hx : x ∈ cone num G) : c • x ∈ cone num G := by
  obtain ⟨z, hz, h⟩ := hx
  exact ⟨c • z, Submodule.smul_mem _ (⟨c, hc⟩ : ℝ≥0) hz, by rw [← smul_sub]; exact Submodule.smul_mem _ c h⟩
end GlobalTheory.VertForm
