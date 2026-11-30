-- Prove2me | solution 1 for GlobalTheory.TorsionZero.eq_of_gr_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:54:47.34252+00:00
-- url     : https://prove2.me/submissions/d7284095-ec96-4e79-98ed-002aa0b7b77d

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_NonemptyGradedAlgebraSubGrading
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_CardZerosOnTorsionCosetLe
import Theorems.hex_03.hex_4b.Thm_GlobalTheory_TorsionZero_sec_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped BigOperators Real
open GlobalTheory GlobalTheory.TorsionZero
variable {K : Type} [Field K] {X : Scheme.{0}} (p : X ⟶ Sp K) {L : LB X}
  {R : Type} [CommRing R] [Algebra K R] {𝒜 : ℕ → Submodule K R}
  (Φ : ∀ e : ℕ, (lbPow L e).Sec ≃ 𝒜 e)
  (ρ : ∀ j : PUnit → L.ι, R →+* Γ(X, (lbPow L 0).U j))
namespace GlobalTheory.TorsionZero
theorem _root_.solution [IsIntegral X] (hρ : ∀ j e (s : (lbPow L e).Sec), ρ j (Φ e s) = s.f j)
    (k : PUnit → L.ι) (hk : genericPoint X ∈ (lbPow L 0).U k) (e : ℕ) (y : R) (hy : y ∈ 𝒜 e) (y' : R)
    (hy' : y' ∈ 𝒜 e) (h : gr _ _ hk (ρ k y) = gr _ _ hk (ρ k y')) : y = y' := by
  obtain ⟨s, hs⟩ := (Φ e).surjective ⟨y, hy⟩
  obtain ⟨t, ht⟩ := (Φ e).surjective ⟨y', hy'⟩
  obtain rfl : (Φ e s : R) = y := congrArg Subtype.val hs
  obtain rfl : (Φ e t : R) = y' := congrArg Subtype.val ht
  rw [hρ, hρ] at h
  rw [sec_ext s t k hk h]
end GlobalTheory.TorsionZero
