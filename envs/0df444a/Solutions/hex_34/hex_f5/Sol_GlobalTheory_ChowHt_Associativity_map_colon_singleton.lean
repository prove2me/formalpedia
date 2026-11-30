-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.map_colon_singleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:08:37.343645+00:00
-- url     : https://prove2.me/submissions/b074e80d-6836-4723-ac07-51bc99ff6595

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk



set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {A : Type} [CommRing A]
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution {B : Type} [CommRing B] [Algebra A B] (M : Submonoid A)
    [IsLocalization M B] (I : Ideal A) (f : A) :
    (Submodule.colon I {f}).map (algebraMap A B) =
      Submodule.colon (I.map (algebraMap A B)) {algebraMap A B f} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, ← map_mul]
    have := Submodule.mem_colon_singleton.1 hx
    rw [smul_eq_mul] at this
    exact Ideal.mem_map_of_mem _ this
  · intro x hx
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hx
    obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj M x
    simp only at hrs
    have h1 : algebraMap A B (f * r) ∈ I.map (algebraMap A B) := by
      rw [map_mul, ← hrs, mul_comm, mul_assoc, mul_comm (algebraMap A B s), ← mul_assoc]
      exact Ideal.mul_mem_right _ _ hx
    obtain ⟨⟨i, t⟩, hit⟩ := (IsLocalization.mem_map_algebraMap_iff M B).1 h1
    simp only at hit
    rw [← map_mul] at hit
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M B).1 hit
    have h2 : (c : A) * t * r ∈ Submodule.colon I {f} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul]
      have : (c : A) * t * r * f = c * (f * r * t) := by ring
      rw [this, hc]
      exact I.mul_mem_left _ i.2
    have h3 := Ideal.mem_map_of_mem (algebraMap A B) h2
    have h4 : algebraMap A B ((c : A) * t * r) = algebraMap A B ((c * t * s : M) : A) * x := by
      rw [map_mul _ _ r, ← hrs]
      simp only [Submonoid.coe_mul, map_mul]
      ring
    rw [h4] at h3
    exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units B (c * t * s))).1 h3
end GlobalTheory.ChowHt.Associativity
