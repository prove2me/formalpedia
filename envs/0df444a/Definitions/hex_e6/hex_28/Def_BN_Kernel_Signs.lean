-- Prove2me | Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
-- name    : BN_Kernel_Signs
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:13:04.043324+00:00
-- url     : https://prove2.me/theorems/e628d7aa-24fd-50de-b495-5bae6d791dc0
-- title:
--   Signs
-- statement:
--   Definitions and structural lemmas for Signs, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Signs.lean

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
set_option autoImplicit true
namespace BN
open Finset
open scoped BigOperators
noncomputable section
variable {k : ℕ} (t q : Fin k → ℝ)
end
end BN


