-- Prove2me | solution 1 for GlobalTheory.TupleCone.exists_generators
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:15:48.548477+00:00
-- url     : https://prove2.me/submissions/65d1ed59-1857-4205-b8dd-460e962b8731

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Theorems.hex_c7.hex_46.Thm_GlobalTheory_TupleCone_coeff_mem_span_pow
import Theorems.hex_b9.hex_9e.Thm_GlobalTheory_TupleCone_isIntegral_cone_iff
import Theorems.hex_2e.hex_c2.Thm_GlobalTheory_TupleCone_finite_integralClosure_cone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TupleCone
open Polynomial
variable (o : Type*) [CommRing o] {L : Type*} [Field L] [Algebra o L] {σ : Type*} (t : σ → L)
variable {o t}
variable (o t) [IsDedekindDomain o] [CharZero L] [Algebra.EssFiniteType o L] [Finite σ]
namespace GlobalTheory.TupleCone
theorem _root_.solution : ∃ e : ℕ, 0 < e ∧ ∃ N : ℕ → Submodule o L, (∀ q, (N q).FG) ∧
    (∀ q, N q ≤ piece o t q) ∧ (∀ q, e < q → N q = ⊥) ∧ ∀ n, piece o t n ≤
      ⨆ c ∈ Finset.HasAntidiagonal.antidiagonal n, Submodule.span o (Set.range t) ^ c.1 * N c.2 := by
  classical
  obtain ⟨G, hG⟩ := (finite_integralClosure_cone o t).fg_top
  let N : ℕ → Submodule o L := fun q => Submodule.span o
    ((fun g : integralClosure (cone o t) L[X] => (g : L[X]).coeff q) '' G)
  refine ⟨G.sup (fun g => g.1.natDegree) + 1, Nat.succ_pos _, N,
    fun q => Submodule.fg_span (G.finite_toSet.image _), fun q => Submodule.span_le.mpr ?_,
    fun q hq => Submodule.span_eq_bot.mpr ?_, fun n a ha => ?_⟩
  · rintro _ ⟨g, -, rfl⟩
    exact isIntegral_cone_iff.mp g.2 q
  · rintro _ ⟨g, hg, rfl⟩
    have := Finset.le_sup (f := fun g : integralClosure (cone o t) L[X] => (g : L[X]).natDegree) hg
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  · have key : ∀ p ∈ Submodule.span (cone o t) (G : Set (integralClosure (cone o t) L[X])), ∀ n,
        (p : L[X]).coeff n ∈
          ⨆ c ∈ Finset.HasAntidiagonal.antidiagonal n, Submodule.span o (Set.range t) ^ c.1 * N c.2 := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem g hg =>
        intro n
        refine Submodule.mem_iSup_of_mem (0, n) (Submodule.mem_iSup_of_mem (by simp) ?_)
        rw [pow_zero, one_mul]
        exact Submodule.subset_span ⟨g, hg, rfl⟩
      | zero => intro n; simp
      | add x y _ _ hx hy => intro n; simpa using add_mem (hx n) (hy n)
      | smul s x _ hx =>
        intro n
        change ((s : L[X]) * (x : L[X])).coeff n ∈ _
        rw [coeff_mul]
        refine Submodule.sum_mem _ fun d hd => ?_
        refine SetLike.le_def.mp ?_ (Submodule.mul_mem_mul (coeff_mem_span_pow s.2 d.1) (hx d.2))
        rw [Submodule.mul_iSup]
        refine iSup_le fun c => ?_
        rw [Submodule.mul_iSup]
        refine iSup_le fun hc => ?_
        rw [← mul_assoc, ← pow_add]
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc hd
        exact le_iSup₂_of_le (d.1 + c.1, c.2) (by rw [Finset.HasAntidiagonal.mem_antidiagonal]; omega) le_rfl
    simpa using key ⟨_, ha⟩ (hG ▸ Submodule.mem_top) n
end GlobalTheory.TupleCone
