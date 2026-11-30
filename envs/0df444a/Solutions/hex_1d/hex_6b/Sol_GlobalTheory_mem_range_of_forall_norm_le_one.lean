-- Prove2me | solution 1 for GlobalTheory.mem_range_of_forall_norm_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:22:29.956129+00:00
-- url     : https://prove2.me/submissions/727e3611-e176-432b-99ff-170ab9ad482d

import Mathlib
import Definitions.hex_96.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosurePadicInt
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_75.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueExtensionOfForallNormLeOne
import Theorems.hex_5f.hex_a9.Thm_GlobalTheory_exists_notMem_mul_eq_of_forall_norm_le_one
import Theorems.hex_9e.hex_15.Thm_GlobalTheory_exists_prime_natCast_mem_of_finiteType_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open IsLocalRing
variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [Algebra.FiniteType ℤ A]
variable {a : A} {S : Type*} [CommRing S] [Algebra A S] [IsLocalization.Away a S]
namespace GlobalTheory
theorem _root_.solution [IsIntegrallyClosed A] (ha : a ≠ 0) {φ : S}
    (h : ∀ (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] (PadicAlgCl p))
      [FiniteDimensional ℚ_[p] K] (y : A →+* integralClosure ℤ_[p] K) (hya : y a ≠ 0),
        ‖(IsLocalization.Away.lift a (isUnit_val_comp_of_ne_zero y hya) φ : PadicAlgCl p)‖ ≤ 1) :
    φ ∈ (algebraMap A S).range := by
  let I : Ideal A := (Submodule.span A {(1 : S)}).comap (LinearMap.toSpanSingleton A S φ)
  have hI : ∀ s, s ∈ I ↔ ∃ b, algebraMap A S s * φ = algebraMap A S b := fun s => by
    simp [I, Submodule.mem_span_singleton, Algebra.smul_def, eq_comm]
  have : I = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal I hne
    obtain ⟨q, hq, hqm⟩ := exists_prime_natCast_mem_of_finiteType_int m
    haveI : Fact q.Prime := ⟨hq⟩
    haveI : IsIntegrallyClosed (Localization.AtPrime m) :=
      isIntegrallyClosed_of_isLocalization _ _ m.primeCompl_le_nonZeroDivisors
    obtain ⟨s, hs, hb⟩ := exists_notMem_mul_eq_of_forall_norm_le_one m hqm
      (Localization.AtPrime m) ha (φ := φ) fun K _ y hya _ => h q K y hya
    exact hs (hle ((hI s).mpr hb))
  obtain ⟨b, hb⟩ := (hI 1).mp (this ▸ Submodule.mem_top)
  exact ⟨b, by simpa using hb.symm⟩
end GlobalTheory
