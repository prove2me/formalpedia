-- Prove2me | solution 1 for GlobalTheory.HodgeConjLength.torsLen_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:06.964825+00:00
-- url     : https://prove2.me/submissions/0f91596f-bc49-4d05-937d-2d739625d262

import Mathlib
import Definitions.hex_d1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearRankComparison
import Theorems.hex_ab.hex_35.Thm_GlobalTheory_HodgeConjLength_coe_torsMap
import Theorems.hex_b6.hex_5a.Thm_GlobalTheory_HodgeConjLength_mk_mem_torsion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HodgeConjLength.coe_torsMap

set_option autoImplicit false
open Module Submodule
open GlobalTheory GlobalTheory.HodgeConjLength
variable {R : Type} [CommRing R] {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B]
  [Module R B] [AddCommGroup C] [Module R C]
namespace GlobalTheory.HodgeConjLength
theorem _root_.solution [IsDomain R] {ι κ : Type} [Fintype ι] [Fintype κ] (b : Basis ι R A)
    (f : κ ↪ ι) (a : κ → R) (ha : ∀ k, a k ≠ 0) (P : Submodule R A)
    (hP : P = span R (Set.range fun k => a k • b (f k))) :
    Module.length R (torsion R (A ⧸ P)) = ∑ k, Ring.ord R (a k) := by
  classical
  have hli : LinearIndependent R (fun k => b (f k)) := b.linearIndependent.comp f f.injective
  let h : (κ → R) →ₗ[R] A := Fintype.linearCombination R (fun k => b (f k))
  have hh : ∀ x, h x = ∑ k, x k • b (f k) := fun x => Fintype.linearCombination_apply _ _ _
  have hinj : Function.Injective h := hli.fintypeLinearCombination_injective
  have hmem : ∀ y, y ∈ P ↔ ∃ c : κ → R, h (fun k => c k * a k) = y := by
    intro y
    rw [hP, Submodule.mem_span_range_iff_exists_fun]
    simp only [hh, mul_smul]
  let Q : Submodule R (κ → R) := Submodule.pi Set.univ fun k => Ideal.span {a k}
  have hker : LinearMap.ker (P.mkQ ∘ₗ h) = Q := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, hmem, Q, Submodule.mem_pi, Set.mem_univ, true_imp_iff,
      Ideal.mem_span_singleton']
    constructor
    · rintro ⟨c, hc⟩ k
      exact ⟨c k, congrFun (hinj hc) k⟩
    · intro hx
      choose c hc using hx
      exact ⟨c, congrArg h (funext hc)⟩
  have hrange : LinearMap.range (P.mkQ ∘ₗ h) = torsion R (A ⧸ P) := by
    ext y
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective P y
    rw [mk_mem_torsion]
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨∏ k, a k, Finset.prod_ne_zero_iff.2 fun k _ => ha k, ?_⟩
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, ← hx, ← map_smul,
        ← LinearMap.mem_ker, hker]
      intro k _
      exact Ideal.mem_span_singleton.2 ((Finset.dvd_prod_of_mem a (Finset.mem_univ k)).mul_right _)
    · rintro ⟨r, hr, hy⟩
      obtain ⟨c, hc⟩ := (hmem _).1 hy
      have hy' : y ∈ span R (b '' Set.range f) := by
        rw [Basis.mem_span_image]
        intro t ht
        by_contra hn
        have h1 : b.repr (r • y) t = 0 := by
          rw [← hc, hh, map_sum, Finsupp.finset_sum_apply]
          refine Finset.sum_eq_zero fun k _ => ?_
          have : f k ≠ t := fun e => hn ⟨k, e⟩
          simp [Finsupp.single_apply, this]
        rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_eq_zero] at h1
        exact (Finsupp.mem_support_iff.1 ht) (h1.resolve_left hr)
      rw [← Set.range_comp, Submodule.mem_span_range_iff_exists_fun] at hy'
      obtain ⟨x, hx⟩ := hy'
      exact ⟨x, by simp only [LinearMap.comp_apply, Submodule.mkQ_apply, hh]; exact congrArg _ hx⟩
  rw [← hrange, ← (P.mkQ ∘ₗ h).quotKerEquivRange.length_eq, hker,
    (Submodule.quotientPi fun k => Ideal.span {a k}).length_eq, Module.length_pi_of_fintype]
  rfl
end GlobalTheory.HodgeConjLength
