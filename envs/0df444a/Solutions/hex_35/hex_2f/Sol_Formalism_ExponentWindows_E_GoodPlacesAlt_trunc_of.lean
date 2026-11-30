-- Prove2me | solution 1 for Formalism.ExponentWindows.E.GoodPlacesAlt.trunc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:27.054377+00:00
-- url     : https://prove2.me/submissions/7ee088fd-6ba0-4a02-86fa-a0db70980ca8

import Mathlib
import Definitions.hex_b9.hex_e6.Def_Formalism_DistinguishedUnitIdeals_FrobeniusDiffBijective
import Definitions.hex_52.hex_8d.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_RhoMapFunctorial
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Theorems.hex_fc.hex_ab.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_tr_arithN
import Theorems.hex_ff.hex_1f.Thm_Formalism_ExponentWindows_E_GoodPlacesAlt_tr_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open GoodPlacesAlt IdempotentNormalFormsRhoFacts
open Formalism.ExponentWindows.E.GoodPlacesAlt
namespace Formalism.ExponentWindows.E.GoodPlacesAlt
theorem _root_.solution {O : Type} [CommRing O] (B : Base O) (j M g sig : ℕ) (h3 : 3 ≤ B.ℓ)
    (hj : 1 ≤ j) (hE3 : B.E3it j) (hE2 : B.E2 (j - 1)) (hs : SigOK B.ℓ j M g sig) :
    B.Trunc j M g sig := by
  intro r a ha
  by_cases hsa : a ≤ sig
  · refine ⟨B.lc ^ (sig - a) * ((⇑B.φ)^[j] X) ^ r, ?_⟩
    have : B.lc ^ sig * ((⇑B.φ)^[j] X) ^ r - B.lc ^ a * (B.lc ^ (sig - a) * ((⇑B.φ)^[j] X) ^ r)
        = 0 := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hsa, sub_self]
    rw [this]
    exact Ideal.zero_mem _
  · replace hsa := not_le.mp hsa
    obtain ⟨e, he1, he2⟩ := tr_arithN B.ℓ (B.ℓ ^ (j - 1)) (3 * g) M r a sig h3
      (Nat.one_le_pow _ _ (by omega)) hs ha hsa
    obtain ⟨u, hu⟩ := hE3
    obtain ⟨α, β, hαβ⟩ := tr_split B.lc (X ^ (B.ℓ ^ (j - 1))) (B.p (j - 1)) hE2 (a - sig) e
    obtain ⟨e', he'⟩ := Nat.exists_eq_add_of_le he2
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hαβ he'
    set P : PowerSeries O := ∏ k ∈ Finset.range (j' + 1), B.p k ^ (3 * g) with hP
    set Q : PowerSeries O := ∏ k ∈ Finset.range j', B.p k ^ ((a - sig) + e) with hQ
    have hprod : (∏ k ∈ Finset.range (j' + 1), B.p k ^ (B.ℓ - 1)) ^ r
        = P * (Q * B.p j' ^ ((a - sig) + e)) := by
      rw [hP, hQ, ← Finset.prod_range_succ (fun k => B.p k ^ ((a - sig) + e)),
        ← Finset.prod_mul_distrib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← pow_mul, he1, pow_add]
    have hXe : ((X : PowerSeries O) ^ (B.ℓ ^ j')) ^ e = X ^ M * X ^ e' := by
      rw [← pow_mul, he', pow_add]
    have hla : B.lc ^ a = B.lc ^ sig * B.lc ^ (a - sig) := by
      rw [← pow_add, Nat.add_sub_cancel' hsa.le]
    refine ⟨(u : PowerSeries O) ^ r * X ^ r * P * Q * α, ?_⟩
    rw [Ideal.mem_span_singleton']
    refine ⟨B.lc ^ sig * (u : PowerSeries O) ^ r * X ^ r * Q * X ^ e' * β, ?_⟩
    rw [hu, mul_pow, mul_pow, hprod, hαβ, hXe, hla, Base.ff, ← hP]
    ring
end Formalism.ExponentWindows.E.GoodPlacesAlt
