-- Prove2me | solution 1 for GlobalTheory.FlagBundle.Fr.det_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:14:36.986216+00:00
-- url     : https://prove2.me/submissions/5f2427b6-e6fc-4063-afd6-1fe378c1f94d

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk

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
open GlobalTheory GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
variable {ι : Type} {m : ι → ℕ}
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
open GlobalTheory.FlagBundle.Fr
variable {M : RatModel F Ω} {k : ι → ℕ}
variable (S : Fr M m k)
variable {S} {z : M.Z} {A A' : Mat m Ω}
namespace GlobalTheory.FlagBundle.Fr
theorem _root_.solution (h : A ∈ S.S z) (τ : ι) : (A τ).det ≠ 0 := by
  obtain ⟨U, B, hz, hB, hU⟩ := S.loc z
  have := ((hU z hz A).1 h).det_ne τ
  rw [Pi.mul_apply, Matrix.det_mul] at this
  exact left_ne_zero_of_mul this
end GlobalTheory.FlagBundle.Fr
