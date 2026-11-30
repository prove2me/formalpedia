-- Prove2me | solution 1 for MoserTardos.Inst.pProb_running_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:50:21.933549+00:00
-- url     : https://prove2.me/submissions/e3e95485-1625-46a3-a357-8a41bc0e5d26

module
public import Definitions.hex_c6.hex_57.Def_MoserTardos_LogTree
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Theorems.hex_c4.hex_a2.Thm_MoserTardos_Inst_expected_totalCount_le
public import Theorems.hex_2e.hex_d7.Thm_MoserTardos_Inst_totalCount_eq_of_running
public import Theorems.hex_18.hex_42.Thm_MoserTardos_Pseudorandom_pProb_ge_le_markov
public import Theorems.hex_e5.hex_11.Thm_MoserTardos_Pseudorandom_pProb_mono
public import Theorems.hex_be.hex_0d.Thm_MoserTardos_tableLaw_isPMF


set_option autoImplicit true
@[expose] public section
public section
open MoserTardos
open Finset Pseudorandom
open MoserTardos.Inst
variable {ι α : Type*} [DecidableEq ι] {n : ℕ} (I : Inst ι α n)
variable [Fintype ι] [Fintype α] {P : ι → α → ℝ} {x : Fin n → ℝ}
namespace MoserTardos.Inst
theorem _root_.solution (hP : IsPMF P) (a₀ : α) (hx0 : ∀ j, 0 ≤ x j)
    (hx1 : ∀ j, x j < 1) (hlll : ∀ j, pProb P (I.ev j) ≤ x j * ∏ k ∈ I.nbr j, (1 - x k))
    {t : ℕ} (ht : 0 < t) :
    pProb (tableLaw P t) (fun T => ∀ s < t, (I.logAt (extend a₀ T) s).isSome) ≤
      (∑ j, x j / (1 - x j)) / t := by
  have hPL := tableLaw_isPMF hP t
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  calc pProb (tableLaw P t) (fun T => ∀ s < t, (I.logAt (extend a₀ T) s).isSome)
      ≤ pProb (tableLaw P t) (fun T => (t : ℝ) ≤ (I.totalCount (extend a₀ T) t : ℝ)) :=
        _root_.Pseudorandom.pProb_mono hPL fun T h => by rw [I.totalCount_eq_of_running h]
    _ ≤ pE (tableLaw P t) (fun T => (I.totalCount (extend a₀ T) t : ℝ)) / t :=
        _root_.Pseudorandom.pProb_ge_le_markov hPL (fun T => Nat.cast_nonneg _) htR
    _ ≤ (∑ j, x j / (1 - x j)) / t :=
        div_le_div_of_nonneg_right (I.expected_totalCount_le hP a₀ hx0 hx1 hlll t) htR.le
end MoserTardos.Inst
