-- Prove2me | Definitions.hex_d5.hex_24.Def_BN_M_GammaZero
-- name    : BN_M_GammaZero
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:58:24.842114+00:00
-- url     : https://prove2.me/theorems/d5246adb-0c25-5364-8b55-8ec20d46c335
-- title:
--   Gamma Zero
-- statement:
--   Definitions and structural lemmas for Gamma Zero, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/M/GammaZero.lean

import Definitions.hex_ef.hex_98.Def_BN_CP_Closed
import Definitions.hex_d1.hex_4c.Def_BN_M_Schur
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Topology.Order.Basic
set_option autoImplicit true
namespace BN
open Matrix Finset Function Filter
open scoped Matrix Topology
variable {k p : ℕ}
set_option linter.unusedSectionVars false
noncomputable section
noncomputable def configXstar (t : Fin k → ℝ) : ℝ :=
  match k, t with
  | 0, _ => 0
  | _ + 1, t => univ.sup' univ_nonempty t + 1
def configExtendρ (ρ : Fin p → ℝ) (ε : ℝ) : Fin (p + 1) → ℝ :=
  Fin.snoc ρ ε
def configExtendx (x : Fin p → ℝ) (xstar : ℝ) : Fin (p + 1) → ℝ :=
  Fin.snoc x xstar
def configIdxEmbed {k p : ℕ} (α : ConfigIdx k p) : ConfigIdx k (p + 1) :=
  (configIdxEquiv k (p + 1)).symm <|
    match configIdxEquiv k p α with
    | Sum.inl o => Sum.inl o
    | Sum.inr j => Sum.inr j.castSucc
end
end BN


