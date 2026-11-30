-- Prove2me | solution 1 for UpperTheory.V.Stick.splitProd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:10:15.038871+00:00
-- url     : https://prove2.me/submissions/6c885904-d746-47c6-94a4-e65271763266

import Definitions.hex_4a.hex_08.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_ImportsBis
import Definitions.hex_4b.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitInj
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_19.hex_b0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_SplitProd
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_4e.hex_8b.Thm_UpperTheory_V_Stick_red
import Theorems.hex_d7.hex_1d.Thm_UpperTheory_V_Stick_splitInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open scoped nonZeroDivisors
namespace UpperTheory.V.Stick
theorem _root_.solution :
    ∀ (M : ℕ) [NeZero M] (K : Type) [Field K] [NumberField K] [IsCyclotomicExtension {M} ℚ K] (p : ℕ) [Fact p.Prime] (π : 𝓞 K →+* ZMod p), p.Coprime M →
    (∀ t, Prime (conjI M K (RingHom.ker π) t)) ∧ ∏ t, conjI M K (RingHom.ker π) t = Ideal.span {(p : 𝓞 K)} := by
  intro M _ K _ _ _ p _ π hcop
  classical
  have hker : ∀ t, conjI M K (RingHom.ker π) t = RingHom.ker (π.comp (sgO M K t : 𝓞 K →+* 𝓞 K)) := by
    intro t
    ext x
    simp [conjI, RingHom.mem_ker]
  have hfact : ∀ t, Ideal.absNorm (conjI M K (RingHom.ker π) t) = p ∧ (conjI M K (RingHom.ker π) t).IsMaximal ∧
      Prime (conjI M K (RingHom.ker π) t) ∧ (p : 𝓞 K) ∈ conjI M K (RingHom.ker π) t := fun t =>
    (red K p (conjI M K (RingHom.ker π) t)).2 _ (hker t).symm
  refine ⟨fun t => (hfact t).2.2.1, ?_⟩
  have hinj := splitInj M K p π hcop
  have hdvd : ∏ t, conjI M K (RingHom.ker π) t ∣ Ideal.span {(p : 𝓞 K)} := by
    apply Fintype.prod_dvd_of_coprime
    · intro s t hst
      haveI := (hfact s).2.1
      haveI := (hfact t).2.1
      exact Ideal.isCoprime_of_isMaximal (fun h => hst (hinj h))
    · intro t
      rw [Ideal.dvd_iff_le, Ideal.span_le, Set.singleton_subset_iff]
      exact (hfact t).2.2.2
  obtain ⟨Q, hQ⟩ := hdvd
  have hfr : Module.finrank ℚ K = M.totient :=
    IsCyclotomicExtension.finrank K (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne M)))
  have hnp : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p ^ M.totient := by
    rw [Ideal.absNorm_span_singleton]
    have e : ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) := by simp
    rw [e, Algebra.norm_algebraMap, RingOfIntegers.rank, hfr]
    simp [Int.natAbs_pow]
  have hnprod : Ideal.absNorm (∏ t, conjI M K (RingHom.ker π) t) = p ^ M.totient := by
    rw [map_prod, Finset.prod_congr rfl (fun t _ => (hfact t).1), Finset.prod_const, Finset.card_univ,
      ZMod.card_units_eq_totient]
  have hQ1 : Ideal.absNorm Q = 1 := by
    have h := congrArg Ideal.absNorm hQ
    rw [map_mul, hnp, hnprod] at h
    have hp0 : p ^ M.totient ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) (h.symm.trans (mul_one _).symm)
  rw [Ideal.absNorm_eq_one_iff] at hQ1
  rw [hQ, hQ1, Ideal.mul_top]
end UpperTheory.V.Stick
