-- Prove2me | solution 1 for GlobalTheory.HeckeVal.exists_coprime_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:38:36.745991+00:00
-- url     : https://prove2.me/submissions/a58e3c24-71fb-45ec-9458-f9a2ba7aed01

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryHeckeCharacterValues
import Theorems.hex_29.hex_a8.Thm_Formalism_BasicNotions_HNeZero_ne_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.HeckeVal
variable {E A : Type} [Field E] [NumberField E] [CommRing A] (ι : E →+* A) (S : Subring A)
namespace GlobalTheory.HeckeVal
theorem _root_.solution (p : ℕ) (hp : p.Prime)
    (hden : ∀ x : A, ∃ n : ℕ, 0 < n ∧ (n : A) * x ∈ S) (w : Aˣ)
    (hw : ∀ k : ℕ, ∃ m : ℕ, 0 < m ∧ Nat.Coprime m p ∧ ∃ s ∈ S,
      (m : A) * ((w : A) - 1) = (p : A) ^ k * s) :
    (∃ M : ℕ, M.Coprime p ∧ (M : A) * w ∈ S) ∧
      ∃ M : ℕ, M.Coprime p ∧ (M : A) * ((w⁻¹ : Aˣ) : A) ∈ S := by
  constructor
  · obtain ⟨m, -, hm, s, hs, e⟩ := hw 0
    refine ⟨m, hm, ?_⟩
    rw [show (m : A) * w = m + s by linear_combination e]
    exact add_mem (natCast_mem S m) hs
  · obtain ⟨n, hn, hnw⟩ := hden ((w⁻¹ : Aˣ) : A)
    obtain ⟨k, n', hn', rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
    obtain ⟨m, -, hm, s, hs, e⟩ := hw k
    refine ⟨m * n', Nat.Coprime.mul_left hm ((Nat.Prime.coprime_iff_not_dvd hp).2 hn').symm, ?_⟩
    have h1 := w.mul_inv
    rw [show ((m * n' : ℕ) : A) * ((w⁻¹ : Aˣ) : A) =
      ((m * n' : ℕ) : A) - s * (((p ^ k * n' : ℕ) : A) * ((w⁻¹ : Aˣ) : A)) by
        push_cast
        linear_combination (-(n' : A) * ((w⁻¹ : Aˣ) : A)) * e + (m : A) * n' * h1]
    exact sub_mem (natCast_mem S _) (mul_mem hs hnw)
end GlobalTheory.HeckeVal
