-- Prove2me | solution 3 for SCCThm8.toAdd_psiP
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:49:28.131513+00:00
-- url     : https://prove2.me/submissions/1b0aaf37-aa3c-4601-90fb-7f7a1cb4f706

module
public import Definitions.hex_cb.hex_be.Def_SCCThm8_PowerRigidity
public import Definitions.hex_22.hex_f9.Def_SCCThm8_Counting
public import Definitions.hex_2c.hex_86.Def_SCCThm8_Degeneration
public import Definitions.hex_a6.hex_d0.Def_SCCThm8_PowerDegeneration
set_option autoImplicit true
@[expose] public section
public section
open SCCThm8
open Finset
theorem solution {m n : ℕ} (u : Fin m → Fin n → Multiplicative ℤ) (e : Fin m → Fin n → ℤ) :
    Multiplicative.toAdd (psiP u e) = ∑ j, ∑ i, e j i * Multiplicative.toAdd (u j i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Multiplicative.toAdd; try unfold psiP; first | rfl | omega | ring | norm_num | simp_all | grind)
