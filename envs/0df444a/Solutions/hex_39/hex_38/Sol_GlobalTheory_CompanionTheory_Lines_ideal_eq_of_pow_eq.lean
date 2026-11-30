-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Lines.ideal_eq_of_pow_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:07:25.856224+00:00
-- url     : https://prove2.me/submissions/40ba8553-53c1-4e40-9500-dc8379f01ca0

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_11.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsDenominatorPrimesPrescribed
import Definitions.hex_b4.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GroundTheory.Heights₂.Heights
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Lines
namespace GlobalTheory.CompanionTheory.Lines
theorem _root_.solution {R : Type} [CommRing R] [IsDedekindDomain R] {a b : Ideal R} {h : ℕ}
    (hh : h ≠ 0) (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hab : a ^ h = b ^ h) : a = b := by
  classical
  have h1 := congrArg UniqueFactorizationMonoid.normalizedFactors hab
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_pow] at h1
  have h2 : UniqueFactorizationMonoid.normalizedFactors a
      = UniqueFactorizationMonoid.normalizedFactors b := by
    ext p
    have h3 := congrArg (Multiset.count p) h1
    rw [Multiset.count_nsmul, Multiset.count_nsmul] at h3
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hh) h3
  exact associated_iff_eq.mp
    ((UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors ha hb).mpr h2)
end GlobalTheory.CompanionTheory.Lines
