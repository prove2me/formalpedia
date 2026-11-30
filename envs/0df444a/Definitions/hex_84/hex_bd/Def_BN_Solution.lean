-- Prove2me | Definitions.hex_84.hex_bd.Def_BN_Solution
-- name    : BN_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T15:07:10.076049+00:00
-- url     : https://prove2.me/theorems/84bd09c0-ec78-4f5b-87e7-39d11cee4453
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/Solution.lean

import Definitions.hex_02.hex_89.Def_BN_Main
import Definitions.hex_45.hex_44.Def_BN_M_Main
import Definitions.hex_cf.hex_1e.Def_BN_Spectral_Gram
import Definitions.hex_fa.hex_28.Def_BN_Spectral_Conic
import Theorems.hex_54.hex_1a.Thm_BN_SpectralSlice_gram
import Theorems.hex_28.hex_3b.Thm_BN_chiVec3_eq_cliqueNum
import Theorems.hex_e5.hex_be.Thm_BN_gram_le
import Theorems.hex_7a.hex_8a.Thm_BN_lambda1_sq_add_lambda2_sq_le
import Theorems.hex_68.hex_23.Thm_BN_matrix_theorem
import Theorems.hex_0c.hex_d9.Thm_BN_weighted

set_option autoImplicit true
namespace BN
open Matrix
open scoped Matrix
example {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nontrivial V] (hG : G ≠ ⊤) :
    lambda1 G ^ 2 + lambda2 G ^ 2 ≤
      2 * (1 - 1 / (G.cliqueNum : ℝ)) * (G.edgeFinset.card : ℝ) :=
  lambda1_sq_add_lambda2_sq_le G hG
example {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℝ} [Nontrivial n]
    {G : SimpleGraph n} [DecidableRel G.Adj]
    (hB : B.IsHermitian) (hnn : ∀ i j, 0 ≤ B i j)
    (hdiag : ∀ i, B i i = 0) (hsupp : ∀ i j, ¬ G.Adj i j → B i j = 0) :
    F hB ≤ turanFactor G * inner B B :=
  weighted hB hnn hdiag hsupp
example {n : Type*} [Fintype n] [DecidableEq n] [LinearOrder n]
    (z : n → Fin 2 → ℝ) {w : Fin 2 → ℝ} (hw : w ≠ 0) (hwz : ∀ i, 0 ≤ w ⬝ᵥ z i) :
    IsCompletelyPositive (M (gram z)) :=
  matrix_theorem z hw hwz
example {V : Type*} {G : SimpleGraph V} [DecidableRel G.Adj] [Fintype V] [DecidableEq V]
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (hr : X.rank ≤ 2) :
    ∑ i, ∑ j, G.adjMatrix ℝ i j * (posPart X i j) ^ 2 ≤ turanFactor G * inner X X :=
  gram_le hX hr
example {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] : chiVec3 G = G.cliqueNum :=
  chiVec3_eq_cliqueNum
end BN


