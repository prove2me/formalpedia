-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.not_inFibre_of_inFibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:35:35.936063+00:00
-- url     : https://prove2.me/submissions/778f0988-4f73-433d-9c7f-95accbb6d086

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
import Theorems.hex_a1.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_unitAt_nat_iff
import Theorems.hex_a1.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_regAt_isLocalRing_isFractionRing_stalk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatGlue
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.LatGlue
theorem _root_.solution [CharZero Ω] (hξ : IsCptGen ξ) (q : Cpt ξ) {l l' : ℕ} (hl : l.Prime)
    (hl' : l'.Prime) (hne : l ≠ l') (h : InFibre ξ l q) : ¬ InFibre ξ l' q := by
  have hloc : IsLocalRing (regAt ξ q) := (regAt_isLocalRing_isFractionRing_stalk X Ω ξ hξ q).1
  have hcop : IsCoprime (l : ℤ) (l' : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hl hl').2 hne)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (regAt ξ q))
  simp only [eq_intCast, Int.cast_natCast] at hab
  intro h'
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab with hu | hu
  · exact h ((unitAt_nat_iff q hl.ne_zero).2 (isUnit_of_mul_isUnit_right hu))
  · exact h' ((unitAt_nat_iff q hl'.ne_zero).2 (isUnit_of_mul_isUnit_right hu))
end GlobalTheory.CompanionTheory.Ar.LatGlue
