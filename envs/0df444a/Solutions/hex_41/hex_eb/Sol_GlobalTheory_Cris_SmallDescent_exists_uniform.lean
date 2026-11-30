-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.exists_uniform
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:25.030913+00:00
-- url     : https://prove2.me/submissions/05ffa110-0151-48d6-9235-53ddcf9253c3

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective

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
open CategoryTheory AlgebraicGeometry DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
  GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham
open GlobalTheory GlobalTheory.Cris GlobalTheory.Cris.SmallDescent
variable {R : Type} [CommRing R] {I : Ideal R} {κ : DividedPowers I} {X : Scheme.{0}}
  {s : X ⟶ Sp R}
namespace GlobalTheory.Cris.SmallDescent
theorem _root_.solution {ι : Type} [Finite ι] (P : ι → ℕ → Prop)
    (mono : ∀ i n k, P i n → P i (n + k)) (h : ∀ i, ∃ n, P i n) : ∃ N, ∀ i, P i N := by
  choose n hn using h
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun i ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (hN (Set.mem_range_self i))
  exact mono _ _ _ (hn i)
end GlobalTheory.Cris.SmallDescent
