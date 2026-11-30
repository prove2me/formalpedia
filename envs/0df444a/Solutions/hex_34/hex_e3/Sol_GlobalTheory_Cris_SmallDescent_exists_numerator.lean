-- Prove2me | solution 1 for GlobalTheory.Cris.SmallDescent.exists_numerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:53:17.345965+00:00
-- url     : https://prove2.me/submissions/22f171c5-a316-4fc5-920d-429ecce08e64

import Mathlib
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDPMorphismOfComp
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallDescentH1Surjective
import Theorems.hex_ad.hex_d6.Thm_GlobalTheory_Cris_SmallDescent_exists_isLoc
import Theorems.hex_41.hex_eb.Thm_GlobalTheory_Cris_SmallDescent_exists_uniform
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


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
theorem _root_.solution {T : Thick κ s} {ι : Type} [Finite ι] (x : ι → T.B)
    (g : ∀ i (S : Thick κ s) (a : T ⟶ S), IsUnit (a.φ (x i)) → S.B)
    (hg : ∀ i (S S' : Thick κ s) (a : T ⟶ S) (u : S ⟶ S') h h',
      u.φ (g i S a h) = g i S' (a ≫ u) h') :
    ∃ (N : ℕ) (n : ι → T.B), ∀ i S a h, g i S a h * a.φ (x i) ^ N = a.φ (n i) := by
  obtain ⟨N, hN⟩ := exists_uniform
    (fun i N ↦ ∃ n : T.B, ∀ S a h, g i S a h * a.φ (x i) ^ N = a.φ n)
    (fun i N k ⟨n, e⟩ ↦ ⟨n * x i ^ k, fun S a h ↦ by
      rw [pow_add, ← mul_assoc, e, map_mul, map_pow]⟩)
    fun i ↦ by
      obtain ⟨L, ι, hι⟩ := exists_isLoc T (x i)
      obtain ⟨n, N, e⟩ := hι.2.1 (g i L ι hι.1)
      refine ⟨N, n, fun S a h ↦ ?_⟩
      obtain ⟨ψ, rfl⟩ := hι.2.2.2 S a h
      rw [← hg i L S ι ψ hι.1 h, Thick.comp_φ, Thick.comp_φ, ← e, map_mul, map_pow]
  choose n hn using hN
  exact ⟨N, n, hn⟩
end GlobalTheory.Cris.SmallDescent
