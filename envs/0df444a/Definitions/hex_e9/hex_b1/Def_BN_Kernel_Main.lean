-- Prove2me | Definitions.hex_e9.hex_b1.Def_BN_Kernel_Main
-- name    : BN_Kernel_Main
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:18:13.921175+00:00
-- url     : https://prove2.me/theorems/e9b16648-eec7-4fe1-9cec-7fb84e9d627d
-- title:
--   Main
-- statement:
--   Definitions and structural lemmas for Main, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/Kernel/Main.lean

import Definitions.hex_13.hex_bc.Def_BN_Kernel_Bilinear
import Definitions.hex_e6.hex_28.Def_BN_Kernel_Signs
import Definitions.hex_0f.hex_c1.Def_BN_Kernel_N
import Definitions.hex_a7.hex_b2.Def_BN_CP_Basic
set_option autoImplicit true
namespace BN
open Matrix
open scoped Matrix
noncomputable section
variable {k : ℕ} (t : Fin k → ℝ) (q : Fin k → ℝ)
def kernelCoeffN : ℝ :=
  1 / (Δ t q * D2 t q)
def kernelCoeffP : ℝ :=
  2 / (a0 t q * D2 t q)
def kernelCoeffZ (γ : ℝ) : ℝ :=
  1 / (γ * a0 t q * (γ + a0 t q))
end
end BN


