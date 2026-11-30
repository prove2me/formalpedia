-- Prove2me | solution 1 for GlobalTheory.TameDifferent.not_pow_dvd_differentIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:01:39.881711+00:00
-- url     : https://prove2.me/submissions/65b43d94-27a4-4e78-9f51-adb91e3bf6cc

import Mathlib
import Definitions.hex_81.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DlogRatioVolumeFormNeZero
import Definitions.hex_91.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdDifferentIdealIffPowSuccDvdMap
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_TameDifferent_intTrace_mk_eq
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm



set_option autoImplicit false
open GlobalTheory.PD GlobalTheory.CechDR KaehlerDifferential
open GlobalTheory GlobalTheory.TameDifferent
open nonZeroDivisors Module
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  [IsDedekindDomain A] [IsDedekindDomain B] [Module.IsTorsionFree A B] [Module.Finite A B]
namespace GlobalTheory.TameDifferent
theorem _root_.solution [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    {p : Ideal A} [p.IsMaximal] (P Q : Ideal B) [P.IsMaximal] [P.LiesOver p]
    [Algebra.IsSeparable (A ⧸ p) (B ⧸ P)] (hP0 : P ≠ ⊥)
    (n : ℕ) (hPQ : IsCoprime P Q) (hP : P ^ (n + 1) * Q = Ideal.map (algebraMap A B) p)
    (hn : ((n + 1 : ℕ) : A ⧸ p) ≠ 0) :
    ¬ P ^ (n + 1) ∣ differentIdeal A B := by
  intro h
  let := Ideal.Quotient.field p
  let := Ideal.Quotient.field P
  obtain ⟨x, hx⟩ : ∃ x, Algebra.trace (A ⧸ p) (B ⧸ P) x ≠ 0 := by
    simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero (A ⧸ p) (B ⧸ P)
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : x ∈ P ⊔ Q := by
    rw [Ideal.isCoprime_iff_sup_eq.mp hPQ]; trivial
  obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp h1
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hu, zero_add] at hx
  refine not_dvd_differentIdeal_of_intTrace_not_mem A _ Q hP y hy ?_ h
  rw [← Ideal.Quotient.eq_zero_iff_mem, intTrace_mk_eq P Q hP0 n hPQ hP y hy]
  exact mul_ne_zero hn hx
end GlobalTheory.TameDifferent
