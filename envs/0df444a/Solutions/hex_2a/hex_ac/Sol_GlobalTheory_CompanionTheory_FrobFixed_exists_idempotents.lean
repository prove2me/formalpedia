-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FrobFixed.exists_idempotents
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:53:52.465181+00:00
-- url     : https://prove2.me/submissions/94d97f47-86b4-4293-85a0-721488d2e14e

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_dc.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrthogonalIdempotentsOfPowPrimeEqSelf
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_CompanionTheory_FrobFixed_sum_one_sub_pow
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FrobFixed
namespace GlobalTheory.CompanionTheory.FrobFixed
theorem _root_.solution {R : Type*} [CommRing R] {l : ℕ} [Fact l.Prime] [NeZero l]
    (hR : (l : R) = 0) (x : R) (hx : x ^ l = x) :
    ∃ e : ZMod l → R, CompleteOrthogonalIdempotents e ∧ ∀ c, e c * (x - (c.val : R)) = 0 := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨0, ⟨⟨fun _ => Subsingleton.elim _ _, fun _ _ _ => Subsingleton.elim _ _⟩,
      Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩
  have hl : l.Prime := Fact.out
  have hl1 : l - 1 ≠ 0 := by
    have := hl.two_le
    omega
  haveI : CharP R l := (CharP.charP_iff_prime_eq_zero hl).2 hR
  letI : Algebra (ZMod l) R := ZMod.algebra R l
  have hφ : ∀ c : ZMod l, (c.val : R) = algebraMap (ZMod l) R c := fun c => by
    rw [← map_natCast (algebraMap (ZMod l) R), ZMod.natCast_zmod_val]
  have hpow : ∀ c : ZMod l, (x - algebraMap (ZMod l) R c) ^ l = x - algebraMap (ZMod l) R c := fun c => by
    rw [sub_pow_char, hx, ← map_pow, ZMod.pow_card]
  obtain ⟨e, he⟩ : ∃ e : ZMod l → R, ∀ c, e c = 1 - (x - algebraMap (ZMod l) R c) ^ (l - 1) := ⟨_, fun _ => rfl⟩
  have hann : ∀ c, e c * (x - algebraMap (ZMod l) R c) = 0 := fun c => by
    have h1 : (x - algebraMap (ZMod l) R c) ^ (l - 1) * (x - algebraMap (ZMod l) R c)
        = x - algebraMap (ZMod l) R c := by
      rw [← pow_succ, Nat.sub_add_cancel hl.one_le, hpow]
    rw [he, sub_mul, one_mul, h1, sub_self]
  have hlin : ∀ c d, e c * (x - algebraMap (ZMod l) R d) = e c * algebraMap (ZMod l) R (c - d) := fun c d => by
    have h1 : x - algebraMap (ZMod l) R d
        = (x - algebraMap (ZMod l) R c) + algebraMap (ZMod l) R (c - d) := by
      rw [map_sub]; ring
    rw [h1, mul_add, hann, zero_add]
  have hmul : ∀ c d k, e c * (x - algebraMap (ZMod l) R d) ^ k
      = e c * algebraMap (ZMod l) R ((c - d) ^ k) := fun c d k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih, mul_right_comm, hlin, mul_assoc, ← map_mul, pow_succ']
  refine ⟨e, ⟨⟨fun c => ?_, fun c d hcd => ?_⟩, ?_⟩, fun c => by rw [hφ, hann]⟩
  · change e c * e c = e c
    have h1 : e c * e c = e c * (1 - (x - algebraMap (ZMod l) R c) ^ (l - 1)) := congrArg (e c * ·) (he c)
    rw [h1, mul_sub, mul_one, hmul, sub_self, zero_pow hl1, map_zero, mul_zero, sub_zero]
  · change e c * e d = 0
    rw [he d, mul_sub, mul_one, hmul, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 hcd), map_one, mul_one,
      sub_self]
  · have h1 := congrArg (Polynomial.aeval x) (sum_one_sub_pow (l := l))
    simp only [map_sum, map_sub, map_one, map_pow, Polynomial.aeval_X, Polynomial.aeval_C] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun c _ => he c
end GlobalTheory.CompanionTheory.FrobFixed
