-- Prove2me | Definitions.hex_7b.hex_d8.Def_BN_Kernel_SM
-- name    : BN_Kernel_SM
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:06:21.171707+00:00
-- url     : https://prove2.me/theorems/7bd8f304-2f2e-5e26-a806-b250ad35a89d
-- title:
--   SM
-- statement:
--   Definitions and structural lemmas for SM, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/SM.lean

import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
set_option autoImplicit true
namespace BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
end
end BN


