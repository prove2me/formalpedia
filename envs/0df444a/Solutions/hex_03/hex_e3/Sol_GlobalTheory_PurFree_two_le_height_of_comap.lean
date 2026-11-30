-- Prove2me | solution 1 for GlobalTheory.PurFree.two_le_height_of_comap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:23.447279+00:00
-- url     : https://prove2.me/submissions/1213fe6b-c1b8-4212-bf07-715a68a19b73

import Mathlib
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_c8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FreeOfIsIntegrallyClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PurFree
namespace GlobalTheory.PurFree
theorem _root_.solution (R A : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
    [IsLocalRing R] [IsNoetherianRing R] [CommRing A] [IsDomain A] [Algebra R A]
    [Algebra.IsIntegral R A] [FaithfulSMul R A] (h2 : ringKrullDim R = 2)
    (P : Ideal A) (hPp : P.IsPrime) (hP : P.comap (algebraMap R A) = maximalIdeal R) :
    2 ≤ P.height := by
  have hm : (maximalIdeal R).height = 2 := by
    have := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := R)
    rw [h2] at this
    exact WithBot.coe_injective (this.trans rfl)
  have hmbot : maximalIdeal R ≠ ⊥ := by
    intro h
    rw [h, Ideal.height_bot] at hm
    exact absurd hm (by decide)
  obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hmbot
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hxm)
  have hqp : q.IsPrime := hq.1.1
  have hq1 : q.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ q hq
  have hqne : q ≠ maximalIdeal R := by
    rintro rfl
    rw [hm] at hq1
    exact absurd hq1 (by decide)
  have hqbot : q ≠ ⊥ := by
    intro h
    have := hq.1.2
    rw [h, Ideal.span_singleton_le_iff_mem, Ideal.mem_bot] at this
    exact hx0 this
  haveI : P.LiesOver (maximalIdeal R) := ⟨hP.symm⟩
  obtain ⟨Q, hQP, hQ, hQo⟩ := Ideal.exists_ideal_le_liesOver_of_le (p := q) (q := maximalIdeal R) P hqm
  have hQq : Q.comap (algebraMap R A) = q := hQo.over.symm
  have hQlt : Q < P := by
    refine lt_of_le_of_ne hQP ?_
    rintro rfl
    exact hqne (hQq.symm.trans hP)
  have hQbot : Q ≠ ⊥ := by
    rintro rfl
    apply hqbot
    rw [← hQq]
    ext z
    simp only [Ideal.mem_comap, Ideal.mem_bot]
    exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective R A))
  have h1 : 1 ≤ Q.height := by
    rw [ENat.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    exact hQbot
  have h3 : Q.height + 1 ≤ P.height := Ideal.height_add_one_le_of_lt_of_isPrime hQlt
  calc (2 : ℕ∞) = 1 + 1 := by norm_num
    _ ≤ Q.height + 1 := by gcongr
    _ ≤ P.height := h3
end GlobalTheory.PurFree
