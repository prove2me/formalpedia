-- Prove2me | solution 1 for GlobalTheory.SquareZeroLift.pow_dvd_of_weaklyRegular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:24.169664+00:00
-- url     : https://prove2.me/submissions/9e94a4ef-e37e-457a-b5da-df1f69cb1b8a

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_4d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgHomLiftSquareZeroOfFormallyEtaleAwayDepth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.SquareZeroLift
open RingTheory.Sequence
open scoped Pointwise
namespace GlobalTheory.SquareZeroLift
theorem _root_.solution {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (x y : R)
    (h : IsWeaklyRegular M [x, y]) (a b : ℕ) (s u : M) (hsu : y ^ b • s = x ^ a • u) :
    ∃ v : M, s = x ^ a • v := by
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_cons_iff] at h
  obtain ⟨hx, hy, -⟩ := h
  have step : ∀ s u : M, y • s = x • u → ∃ v : M, s = x • v := by
    intro s u hsu
    have h0 : y • (Submodule.Quotient.mk s : M ⧸ x • (⊤ : Submodule R M)) = y • 0 := by
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hsu]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top
    have h1 := hy h0
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at h1
    obtain ⟨v, -, hv⟩ := h1
    exact ⟨v, hv.symm⟩
  have P : ∀ (a : ℕ) (s u : M), y • s = x ^ a • u → ∃ v : M, s = x ^ a • v := by
    intro a
    induction a with
    | zero => intro s u _; exact ⟨s, by simp⟩
    | succ a ih =>
      intro s u hsu
      rw [pow_succ', mul_smul] at hsu
      obtain ⟨s1, rfl⟩ := step s _ hsu
      rw [smul_comm] at hsu
      obtain ⟨v, rfl⟩ := ih s1 u (hx hsu)
      exact ⟨v, by rw [pow_succ', mul_smul]⟩
  induction b generalizing s with
  | zero => exact ⟨u, by simpa using hsu⟩
  | succ b ih =>
    rw [pow_succ, mul_smul] at hsu
    obtain ⟨v, hv⟩ := ih (y • s) hsu
    exact P a s v hv
end GlobalTheory.SquareZeroLift
