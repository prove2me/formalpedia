-- Prove2me | solution 1 for MoserTardos.Inst.expected_count_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:47:20.987055+00:00
-- url     : https://prove2.me/submissions/5c4b8b45-44d5-4f16-9eb7-3a6dfd9fb458

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Theorems.hex_80.hex_6c.Thm_MoserTardos_Inst_count_le_card_check
public import Theorems.hex_17.hex_67.Thm_MoserTardos_Inst_pProb_check_le
public import Theorems.hex_fb.hex_f6.Thm_MoserTardos_Inst_sum_weight_le
public import Theorems.hex_9b.hex_97.Thm_MoserTardos_Pseudorandom_pE_mono
public import Theorems.hex_5d.hex_c2.Thm_MoserTardos_Pseudorandom_pE_sum
public import Theorems.hex_fb.hex_c3.Thm_MoserTardos_Pseudorandom_pProb_nonneg
public import Theorems.hex_be.hex_0d.Thm_MoserTardos_tableLaw_isPMF


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
open Classical
namespace MoserTardos.Inst
theorem _root_.solution (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j) (hx1 : ∀ j, x j < 1)
    (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k)) (j : Fin n) (t : ℕ) :
    pE (tableLaw P t) (fun T => (I.count (extend a₀ T) j t : ℝ)) ≤ x j / (1 - x j) := by
  have hPL := tableLaw_isPMF hP t
  calc pE (tableLaw P t) (fun T => (I.count (extend a₀ T) j t : ℝ))
      ≤ pE (tableLaw P t)
          (fun T => ∑ τ : I.Tr (t + 1) j, if I.Check a₀ τ T then (1 : ℝ) else 0) := by
        refine _root_.Pseudorandom.pE_mono hPL fun T => ?_
        have h := I.count_le_card_check a₀ T j
        rw [card_filter] at h
        exact_mod_cast h
    _ = ∑ τ : I.Tr (t + 1) j, pProb (tableLaw P t) (I.Check a₀ τ) := by
        rw [_root_.Pseudorandom.pE_sum]
        rfl
    _ ≤ ∑ τ : I.Tr (t + 1) j, I.weight (fun k => pProb P (I.ev k)) (t + 1) j τ :=
        sum_le_sum fun τ _ => I.pProb_check_le hP a₀ t τ
    _ ≤ x j / (1 - x j) :=
        I.sum_weight_le (fun k => _root_.Pseudorandom.pProb_nonneg hP _) hx0 hx1 hlll (t + 1) j
end MoserTardos.Inst
