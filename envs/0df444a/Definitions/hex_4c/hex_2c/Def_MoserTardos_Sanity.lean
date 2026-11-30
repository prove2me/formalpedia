-- Prove2me | Definitions.hex_4c.hex_2c.Def_MoserTardos_Sanity
-- name    : MoserTardos_Sanity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:54:38.769431+00:00
-- url     : https://prove2.me/theorems/4c2ce1f6-d943-4a53-86f3-725255a064fb
-- title:
--   Sanity
-- statement:
--   Definitions and structural lemmas for Sanity, from Juan Pablo Traverso Gianini (jtraverso/moser-tardos; see pinned Apache-2.0 LICENSE and source headers)'s pinned The Moser-Tardos theorem (algorithmic Lovasz Local Lemma) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/moser-tardos/blob/5a3024a6d3eb442ac6925f9b3660b93c36cfb8b4/MoserTardos/Sanity.lean

module
public import Definitions.hex_62.hex_12.Def_MoserTardos_Main
public import Theorems.hex_b3.hex_30.Thm_MoserTardos_Inst_exists_avoiding
public import Theorems.hex_0d.hex_ab.Thm_MoserTardos_Inst_expected_count_le
public import Theorems.hex_90.hex_f8.Thm_MoserTardos_Inst_mem_nbr
public import Theorems.hex_8a.hex_1a.Thm_MoserTardos_Pseudorandom_pE_const
public import Theorems.hex_e6.hex_b6.Thm_MoserTardos_Pseudorandom_pProb_congr
public import Theorems.hex_20.hex_1c.Thm_MoserTardos_Pseudorandom_pProb_cylinder
public import Theorems.hex_c0.hex_be.Thm_MoserTardos_Pseudorandom_pProb_eq_pE

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MoserTardos.Sanity
open Finset _root_.Pseudorandom
def coin : Inst Unit Bool 1 where
  vbl _ := {()}
  ev _ ω := ω () = true
  dep _ ω ω' h := by simp [h () (mem_singleton_self _)]
noncomputable def fair : Unit → Bool → ℝ := fun _ _ => 1 / 2
theorem fair_isPMF : IsPMF fair :=
  ⟨fun _ _ => by norm_num [fair], fun _ => by simp [fair]⟩
theorem pProb_coin (j : Fin 1) : pProb fair (coin.ev j) = 1 / 2 := by
  rw [pProb_congr (S := coin.ev j) (T := fun ω => ∀ i ∈ (univ : Finset Unit), ω i = true)
    (fun ω => ⟨fun h i _ => h, fun h => h () (mem_univ _)⟩), pProb_cylinder fair_isPMF]
  simp [fair]
theorem nbr_coin (j : Fin 1) : coin.nbr j = ∅ := by
  ext k
  simp [coin.mem_nbr, Fin.fin_one_eq_zero k, Fin.fin_one_eq_zero j]
theorem lll_coin (j : Fin 1) :
    pProb fair (coin.ev j) ≤
      (fun _ => (1 : ℝ) / 2) j * ∏ k ∈ coin.nbr j, (1 - (fun _ => (1 : ℝ) / 2) k) := by
  rw [pProb_coin, nbr_coin]
  simp
example (t : ℕ) :
    pE (tableLaw fair t) (fun T => (coin.count (extend false T) 0 t : ℝ)) ≤ 1 := by
  have := coin.expected_count_le fair_isPMF false (x := fun _ => 1 / 2) (fun _ => by norm_num)
    (fun _ => by norm_num) lll_coin 0 t
  norm_num at this
  exact this
example : ∃ ω : Unit → Bool, ω () = false := by
  obtain ⟨ω, h⟩ := coin.exists_avoiding fair_isPMF false (x := fun _ => 1 / 2)
    (fun _ => by norm_num) (fun _ => by norm_num) lll_coin
  exact ⟨ω, by simpa [coin] using h 0⟩
example (x : Fin 1 → ℝ) (hx1 : ∀ j, x j < 1) :
    ¬ ∀ j, pProb fair (fun _ : Unit → Bool => True) ≤ x j * ∏ k ∈ coin.nbr j, (1 - x k) := by
  intro h
  have := h 0
  rw [nbr_coin, prod_empty, mul_one,
    pProb_eq_pE _ (fun _ => 1) (fun _ _ => rfl) (fun _ h => absurd trivial h),
    pE_const fair_isPMF] at this
  linarith [hx1 0]
end MoserTardos.Sanity


