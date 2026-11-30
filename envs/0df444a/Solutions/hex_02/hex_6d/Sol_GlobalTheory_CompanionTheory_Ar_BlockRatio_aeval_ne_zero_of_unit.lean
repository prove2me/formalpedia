-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.BlockRatio.aeval_ne_zero_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:22:01.312029+00:00
-- url     : https://prove2.me/submissions/3a487fe4-d824-4cd9-bbf3-5c4d36dc2b39

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_59.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUniqueStatement
import Definitions.hex_00.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmallPointsCoordRatioBound
import Theorems.hex_fa.hex_c3.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_aeval_scale
import Theorems.hex_d8.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_BlockRatio_aeval_map_hom
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BlockRatio
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
variable {σ : Type} [Fintype σ]
variable {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.BlockRatio
theorem _root_.solution {L S : Type} [Field L] [CharZero L] [CommRing S] (g : S →+* Ω)
    (hg : Function.Injective g) (φ : S →+* L) {x : σ → Ω} {w : σ → L} {i : σ} (hx : x i ≠ 0) (hw : w i ≠ 0)
    (t : σ → S) (ht : ∀ j, g (t j) = x j / x i) (ht' : ∀ j, φ (t j) * w i = w j)
    {F : MvPolynomial σ ℤ} {n N : ℕ} (hN : N ≠ 0) (hF : F.IsHomogeneous n) {e : S} (he : IsUnit e)
    (hFe : MvPolynomial.aeval x F = (N : Ω) * x i ^ n * g e) : MvPolynomial.aeval w F ≠ 0 := by
  have h1 : x = fun j => x i * g (t j) := funext fun j => by rw [ht, mul_div_cancel₀ _ hx]
  have h2 : MvPolynomial.aeval x F = x i ^ n * g (MvPolynomial.aeval t F) := by
    conv_lhs => rw [h1]
    rw [aeval_scale hF, aeval_map_hom]
  have h3 : MvPolynomial.aeval t F = (N : S) * e := by
    apply hg
    apply mul_left_cancel₀ (pow_ne_zero n hx)
    rw [← h2, hFe, map_mul, map_natCast]
    ring
  have h4 : w = fun j => w i * φ (t j) := funext fun j => by rw [← ht', mul_comm]
  have h5 : MvPolynomial.aeval w F = w i ^ n * φ (MvPolynomial.aeval t F) := by
    conv_lhs => rw [h4]
    rw [aeval_scale hF, aeval_map_hom]
  rw [h5, h3, map_mul, map_natCast]
  exact mul_ne_zero (pow_ne_zero _ hw) (mul_ne_zero (Nat.cast_ne_zero.2 hN) (he.map φ).ne_zero)
end GlobalTheory.CompanionTheory.Ar.BlockRatio
