-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatGlue.isUnit_nat_of_primes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:18:20.833198+00:00
-- url     : https://prove2.me/submissions/04fd8b48-d196-464c-b234-cdd0bf5bcb3a

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_a5.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeGlueOverPrimes
import Theorems.hex_a1.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_LatGlue_unitAt_nat_iff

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
theorem _root_.solution [CharZero Ω] (q : Cpt ξ) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ n : ℕ, n.Prime → n ∣ m → ¬ InFibre ξ n q) : IsUnit (m : regAt ξ q) := by
  induction m using induction_on_primes with
  | zero => exact absurd rfl hm
  | one => simp
  | prime_mul p a hp ih =>
    have ha : a ≠ 0 := right_ne_zero_of_mul hm
    rw [Nat.cast_mul]
    refine IsUnit.mul ?_ (ih ha fun n hn hd => h n hn (Dvd.dvd.mul_left hd p))
    exact (unitAt_nat_iff q hp.ne_zero).1 (not_not.1 (h p hp (dvd_mul_right p a)))
end GlobalTheory.CompanionTheory.Ar.LatGlue
