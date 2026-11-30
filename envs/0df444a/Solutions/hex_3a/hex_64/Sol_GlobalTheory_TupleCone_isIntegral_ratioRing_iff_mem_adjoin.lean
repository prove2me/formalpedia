-- Prove2me | solution 1 for GlobalTheory.TupleCone.isIntegral_ratioRing_iff_mem_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:01:27.897788+00:00
-- url     : https://prove2.me/submissions/41631190-e266-40e4-9c41-327243ba3155

import Mathlib
import Definitions.hex_b1.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIntegralClosureOfEssFiniteTypeField
import Definitions.hex_b5.hex_34.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIntegralRatioRingIffMemAdjoin
import Theorems.hex_f8.hex_13.Thm_GlobalTheory_TupleCone_mul_mem_piece
import Theorems.hex_2a.hex_40.Thm_GlobalTheory_TupleCone_pow_mem_piece
import Theorems.hex_62.hex_f1.Thm_GlobalTheory_TupleCone_isIntegral_div_of_mem_piece
import Theorems.hex_68.hex_e6.Thm_GlobalTheory_TupleCone_isIntegral_ratioRing_iff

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
namespace GlobalTheory.TupleCone
theorem _root_.solution {τ : Type*} {z : τ → L} {e : ℕ} (he : 0 < e)
    (hz : Submodule.span o (Set.range z) = piece o t e)
    (hv : ∀ j, 0 < j → piece o t (j * e) = piece o t e ^ j) {i : σ} (hi : t i ≠ 0) {f : L} :
    IsIntegral (ratioRing o t i) f ↔
      f ∈ Algebra.adjoin o (Set.range fun k => z k / t i ^ e) := by
  constructor
  · intro hf
    obtain ⟨n, hn⟩ := (isIntegral_ratioRing_iff hi).mp hf
    obtain ⟨m, hm⟩ : ∃ m, (n + 1) * e = n + m :=
      Nat.exists_eq_add_of_le ((Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ he))
    have h1 := mul_mem_piece hn (pow_mem_piece i m)
    rw [mul_assoc, ← pow_add, ← hm, hv _ n.succ_pos, ← hz] at h1
    have key : ∀ j, ∀ a ∈ Submodule.span o (Set.range z) ^ j,
        a / t i ^ (j * e) ∈ Algebra.adjoin o (Set.range fun k => z k / t i ^ e) := by
      intro j a ha
      induction ha using Submodule.pow_induction_on_left' with
      | algebraMap r => simpa using Subalgebra.algebraMap_mem _ r
      | add x y i hx hy ihx ihy => rw [add_div]; exact add_mem ihx ihy
      | mem_mul m hm j x hx ih =>
        rw [Nat.succ_mul, pow_add, mul_comm (t i ^ _), mul_div_mul_comm]
        refine mul_mem ?_ ih
        clear ih hx
        induction hm using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨k, rfl⟩ := hx
          exact Algebra.subset_adjoin ⟨k, rfl⟩
        | zero => simp
        | add x y _ _ hx hy => rw [add_div]; exact add_mem hx hy
        | smul c x _ hx => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hx c
    simpa [hi] using key _ _ h1
  · intro hf
    have h : Algebra.adjoin o (Set.range fun k => z k / t i ^ e) ≤
        (integralClosure (ratioRing o t i) L).restrictScalars o := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨k, rfl⟩
      exact isIntegral_div_of_mem_piece i (hz ▸ Submodule.subset_span ⟨k, rfl⟩)
    exact h hf
end GlobalTheory.TupleCone
