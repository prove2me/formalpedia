-- Prove2me | solution 1 for GlobalTheory.ChowHt.Associativity.length_quotient_eq_sup_add_colon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:08:35.543676+00:00
-- url     : https://prove2.me/submissions/d8c2df63-2ebc-44cb-be90-0e2bdd6ad0e2

import Mathlib
import Definitions.hex_bb.hex_20.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsMultiHomogeneousFixFirstBlock_b3ed944b577456bc
import Definitions.hex_c3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertDegreeEqSumOverComponents

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPolynomial GlobalTheory.ChowHt
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ChowHt GlobalTheory.ChowHt.Associativity
variable {A : Type} [CommRing A]
namespace GlobalTheory.ChowHt.Associativity
theorem _root_.solution (K : Ideal A) (f : A) :
    Module.length A (A ⧸ K) =
      Module.length A (A ⧸ Submodule.colon K {f}) +
        Module.length A (A ⧸ (K ⊔ Ideal.span {f})) := by
  have hmap : Submodule.colon K {f} ≤ Submodule.comap (LinearMap.lsmul A A f) K := by
    intro x hx
    have := Submodule.mem_colon_singleton.1 hx
    rw [smul_eq_mul, mul_comm] at this
    exact this
  let g : (A ⧸ Submodule.colon K {f}) →ₗ[A] (A ⧸ K) :=
    Submodule.mapQ _ _ (LinearMap.lsmul A A f) hmap
  have hle : K ≤ K ⊔ Ideal.span {f} := le_sup_left
  let h : (A ⧸ K) →ₗ[A] (A ⧸ (K ⊔ Ideal.span {f})) := Submodule.factor hle
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have hx' : (Submodule.Quotient.mk (f • x) : A ⧸ K) = 0 := hx
    rw [Submodule.Quotient.mk_eq_zero] at hx'
    rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    refine Submodule.mem_colon_singleton.2 ?_
    rw [smul_eq_mul, mul_comm]
    exact hx'
  have hex : Function.Exact g h := by
    intro y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    constructor
    · intro hy
      have hy' : (Submodule.Quotient.mk y : A ⧸ (K ⊔ Ideal.span {f})) = 0 := hy
      rw [Submodule.Quotient.mk_eq_zero] at hy'
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy'
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
      refine ⟨Submodule.Quotient.mk c, ?_⟩
      change (Submodule.Quotient.mk (f • c) : A ⧸ K) = Submodule.Quotient.mk (a + c * f)
      rw [Submodule.Quotient.eq]
      have : f • c - (a + c * f) = -a := by rw [smul_eq_mul]; ring
      rw [this]
      exact K.neg_mem ha
    · rintro ⟨z, hz⟩
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
      rw [← hz]
      change (Submodule.Quotient.mk (f • z) : A ⧸ (K ⊔ Ideal.span {f})) = 0
      rw [Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f))
  exact Module.length_eq_add_of_exact g h hg (Submodule.factor_surjective hle) hex
end GlobalTheory.ChowHt.Associativity
