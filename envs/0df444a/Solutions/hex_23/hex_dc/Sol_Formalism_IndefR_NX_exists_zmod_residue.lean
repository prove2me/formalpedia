-- Prove2me | solution 1 for Formalism.IndefR.NX.exists_zmod_residue
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T07:10:04.768297+00:00
-- url     : https://prove2.me/submissions/3285f91d-7dd3-4c52-bfe1-751e589c73ab

import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Definitions.hex_d4.hex_35.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_XiNeZeroOfIsStdGeneric
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {E : Type} [Field E] [NumberField E]
theorem _root_.solution (g : ℕ) (hg : g.Prime) (w : HeightOneSpectrum (𝓞 E))
    (hsplit : ({v : HeightOneSpectrum (𝓞 E) | ((g : ℕ) : 𝓞 E) ∈ v.asIdeal}).ncard = Module.finrank ℚ E)
    (hw : ((g : ℕ) : 𝓞 E) ∈ w.asIdeal) (y : 𝓞 E ⧸ w.asIdeal) :
    ∃ x : ZMod g, Ideal.Quotient.mk w.asIdeal ((x.val : ℕ) : 𝓞 E) = y  := by
  classical
  set S : Set (HeightOneSpectrum (𝓞 E)) := {v | ((g : ℕ) : 𝓞 E) ∈ v.asIdeal} with hS
  have hI : (Ideal.span {((g : ℕ) : 𝓞 E)} : Ideal (𝓞 E)) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hg.ne_zero
  have hfin : S.Finite := by
    refine (Ideal.finite_factors (I := Ideal.span {((g : ℕ) : 𝓞 E)}) hI).subset (fun v hv => ?_)
    show v.asIdeal ∣ Ideal.span {((g : ℕ) : 𝓞 E)}
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]; exact hv
  have hdvd : ∏ v ∈ hfin.toFinset, v.asIdeal ∣ Ideal.span {((g : ℕ) : 𝓞 E)} := by
    have himg : ∏ v ∈ hfin.toFinset, v.asIdeal = ∏ I ∈ hfin.toFinset.image HeightOneSpectrum.asIdeal, I := by
      rw [Finset.prod_image]
      intro a _ b _ h
      exact HeightOneSpectrum.ext h
    rw [himg]
    refine Finset.prod_primes_dvd _ (fun I hI' => ?_) (fun I hI' => ?_)
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hI'
      exact v.prime
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hI'
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (hfin.mem_toFinset.mp hv)
  have hnorm : Ideal.absNorm (Ideal.span {((g : ℕ) : 𝓞 E)}) = g ^ Module.finrank ℚ E := by
    have e : ((g : ℕ) : 𝓞 E) = algebraMap ℤ (𝓞 E) (g : ℤ) := by simp
    rw [Ideal.absNorm_span_singleton, e, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
    rw [Int.natAbs_pow, Int.natAbs_natCast]
  have hN := map_dvd Ideal.absNorm hdvd
  rw [map_prod, hnorm] at hN
  have hpow : ∀ v ∈ hfin.toFinset, ∃ k : ℕ, 1 ≤ k ∧ Ideal.absNorm v.asIdeal = g ^ k := by
    intro v hv
    have h1 : Ideal.absNorm v.asIdeal ∣ g ^ Module.finrank ℚ E := by
      rw [← hnorm]
      refine map_dvd Ideal.absNorm ?_
      rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
      exact (hfin.mem_toFinset.mp hv)
    obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hg).mp h1
    refine ⟨k, ?_, hk⟩
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, pow_zero, Ideal.absNorm_eq_one_iff] at hk
      exact absurd hk v.isPrime.ne_top
    · exact h0
  choose! kf hk1 hk using hpow
  have hsum : ∑ v ∈ hfin.toFinset, kf v ≤ Module.finrank ℚ E := by
    rw [Finset.prod_congr rfl hk, Finset.prod_pow_eq_pow_sum] at hN
    exact (Nat.pow_dvd_pow_iff_le_right hg.one_lt).mp hN
  have hcard : hfin.toFinset.card = Module.finrank ℚ E := by
    rw [← hsplit, Set.ncard_eq_toFinset_card S hfin]
  have hw' : w ∈ hfin.toFinset := hfin.mem_toFinset.mpr hw
  have hkw : kf w = 1 := by
    by_contra h
    have h2 : 2 ≤ kf w := by have := hk1 w hw'; omega
    have : ∑ v ∈ hfin.toFinset, 1 < ∑ v ∈ hfin.toFinset, kf v :=
      Finset.sum_lt_sum hk1 ⟨w, hw', by omega⟩
    rw [Finset.sum_const, smul_eq_mul, mul_one, hcard] at this
    omega
  have hnw : Ideal.absNorm w.asIdeal = g := by rw [hk w hw', hkw, pow_one]
  have : NeZero g := ⟨hg.ne_zero⟩
  have hfact : Fact g.Prime := ⟨hg⟩
  have : w.asIdeal.IsMaximal := w.isMaximal
  have : Nontrivial (𝓞 E ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr w.isPrime.ne_top
  have hcardQ : Nat.card (𝓞 E ⧸ w.asIdeal) = g := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]; exact hnw
  have : Finite (𝓞 E ⧸ w.asIdeal) := Nat.finite_of_card_ne_zero (by rw [hcardQ]; exact hg.ne_zero)
  have hgz : ((g : ℕ) : 𝓞 E ⧸ w.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hw
  have : CharP (𝓞 E ⧸ w.asIdeal) g := by
    have h1 := ringChar.dvd hgz
    have h2 : ringChar (𝓞 E ⧸ w.asIdeal) = g := by
      rcases (Nat.dvd_prime hg).mp h1 with h | h
      · exact absurd h (CharP.ringChar_ne_one)
      · exact h
    exact ringChar.of_eq h2
  let f : ZMod g →+* 𝓞 E ⧸ w.asIdeal := ZMod.castHom (dvd_refl g) _
  have hinj : Function.Injective f := f.injective
  have hbij : Function.Bijective f :=
    (Nat.bijective_iff_injective_and_card f).mpr ⟨hinj, by rw [Nat.card_zmod, hcardQ]⟩
  obtain ⟨x, hx⟩ := hbij.2 y
  refine ⟨x, ?_⟩
  rw [map_natCast, ← hx]
  show ((x.val : ℕ) : 𝓞 E ⧸ w.asIdeal) = f x
  conv_rhs => rw [← ZMod.natCast_zmod_val x]
  rw [map_natCast]

