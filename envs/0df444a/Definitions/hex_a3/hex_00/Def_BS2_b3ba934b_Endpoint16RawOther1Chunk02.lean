-- Prove2me | Definitions.hex_a3.hex_00.Def_BS2_b3ba934b_Endpoint16RawOther1Chunk02
-- name    : BS2_b3ba934b_Endpoint16RawOther1Chunk02
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-27T20:30:49.181247+00:00
-- url     : https://prove2.me/theorems/a300b7f9-b6fc-4854-b4e6-dcb6300c9003
-- title:
--   Sensitivity separation: Endpoint16RawOther1Chunk02 (complete source module)
-- statement:
--   Complete Lean source module `Endpoint16RawOther1Chunk02` from the two verified sensitivity separation proofs. The module supplies the definitions, auxiliary lemmas, and exact finite certificates used by its dependent modules. All original declarations and proof bodies are retained; only local import module paths are changed for Prove2Me. The final campaign goals are published separately as theorems with submitted solutions.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint16RawOther1Chunk02.lean; original SHA-256 0db7feb87b4a4f973ad1808db0ceaae0108293dde059982c1d60b73fe44e74c6; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_fa.hex_03.Def_BS2_b3ba934b_Endpoint16RawData
import Definitions.hex_8b.hex_a4.Def_BS2_b3ba934b_MinmaxCoreBounds
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace ThreeBoundMinmaxNumeric.Endpoint16
open ThreeBoundNumeric ThreeBoundFullProfile

theorem ordinaryA_chunk_1_8 : ∀ j : Fin 16, (8 : Fin 16)≤j →
    ((recipe 1 j).tolerance=0 ∨ 3≤(recipe 1 j).tolerance) →
    (ThreeBoundMinmaxA.rawAExpr 16 caps records (recipe 1 8) (recipe 1 j)).eval profile1≤rawProfile1 (.a 8 j) := by
  decide +kernel

theorem other_chunk_1_8 :
    (∀ j : Fin 16, (8 : Fin 16)≤j →
      (rawBExpr 16 5003 (recipe 1 8) (recipe 1 j)).eval profile1≤rawProfile1 (.b 8 j)) ∧
    (∀ j : Fin 16, (8 : Fin 16)≤j → j.val+1<16 →
      (rawMExpr 16 5003 (recipe 1 8) (recipe 1 j) (recipe 1 (next j))).eval profile1≤rawProfile1 (.m 8 j)) ∧
    (∀ l : Fin 16, (8 : Fin 16)<l →
      pCore 16 caps.pcross profile1 (recipe 1 8) (recipe 1 (next 8)) (recipe 1 l)
        (rawProfile1 (.a (next 8) l))≤rawProfile1 (.p 8 l)) := by
  decide +kernel

theorem d_chunk_1_8 : ∀ j l : Fin 16, (8 : Fin 16)≤j → j<l →
    dCore 16 5003 profile1 (recipe 1 8) (recipe 1 j) (recipe 1 (next j)) (recipe 1 l)
      (rawProfile1 (.m 8 j)+rawProfile1 (.p j l))≤rawProfile1 (.d 8 j l) := by
  decide +kernel

theorem ordinaryA_chunk_1_9 : ∀ j : Fin 16, (9 : Fin 16)≤j →
    ((recipe 1 j).tolerance=0 ∨ 3≤(recipe 1 j).tolerance) →
    (ThreeBoundMinmaxA.rawAExpr 16 caps records (recipe 1 9) (recipe 1 j)).eval profile1≤rawProfile1 (.a 9 j) := by
  decide +kernel

theorem other_chunk_1_9 :
    (∀ j : Fin 16, (9 : Fin 16)≤j →
      (rawBExpr 16 5003 (recipe 1 9) (recipe 1 j)).eval profile1≤rawProfile1 (.b 9 j)) ∧
    (∀ j : Fin 16, (9 : Fin 16)≤j → j.val+1<16 →
      (rawMExpr 16 5003 (recipe 1 9) (recipe 1 j) (recipe 1 (next j))).eval profile1≤rawProfile1 (.m 9 j)) ∧
    (∀ l : Fin 16, (9 : Fin 16)<l →
      pCore 16 caps.pcross profile1 (recipe 1 9) (recipe 1 (next 9)) (recipe 1 l)
        (rawProfile1 (.a (next 9) l))≤rawProfile1 (.p 9 l)) := by
  decide +kernel

theorem d_chunk_1_9 : ∀ j l : Fin 16, (9 : Fin 16)≤j → j<l →
    dCore 16 5003 profile1 (recipe 1 9) (recipe 1 j) (recipe 1 (next j)) (recipe 1 l)
      (rawProfile1 (.m 9 j)+rawProfile1 (.p j l))≤rawProfile1 (.d 9 j l) := by
  decide +kernel

theorem ordinaryA_chunk_1_10 : ∀ j : Fin 16, (10 : Fin 16)≤j →
    ((recipe 1 j).tolerance=0 ∨ 3≤(recipe 1 j).tolerance) →
    (ThreeBoundMinmaxA.rawAExpr 16 caps records (recipe 1 10) (recipe 1 j)).eval profile1≤rawProfile1 (.a 10 j) := by
  decide +kernel

theorem other_chunk_1_10 :
    (∀ j : Fin 16, (10 : Fin 16)≤j →
      (rawBExpr 16 5003 (recipe 1 10) (recipe 1 j)).eval profile1≤rawProfile1 (.b 10 j)) ∧
    (∀ j : Fin 16, (10 : Fin 16)≤j → j.val+1<16 →
      (rawMExpr 16 5003 (recipe 1 10) (recipe 1 j) (recipe 1 (next j))).eval profile1≤rawProfile1 (.m 10 j)) ∧
    (∀ l : Fin 16, (10 : Fin 16)<l →
      pCore 16 caps.pcross profile1 (recipe 1 10) (recipe 1 (next 10)) (recipe 1 l)
        (rawProfile1 (.a (next 10) l))≤rawProfile1 (.p 10 l)) := by
  decide +kernel

theorem d_chunk_1_10 : ∀ j l : Fin 16, (10 : Fin 16)≤j → j<l →
    dCore 16 5003 profile1 (recipe 1 10) (recipe 1 j) (recipe 1 (next j)) (recipe 1 l)
      (rawProfile1 (.m 10 j)+rawProfile1 (.p j l))≤rawProfile1 (.d 10 j l) := by
  decide +kernel

theorem ordinaryA_chunk_1_11 : ∀ j : Fin 16, (11 : Fin 16)≤j →
    ((recipe 1 j).tolerance=0 ∨ 3≤(recipe 1 j).tolerance) →
    (ThreeBoundMinmaxA.rawAExpr 16 caps records (recipe 1 11) (recipe 1 j)).eval profile1≤rawProfile1 (.a 11 j) := by
  decide +kernel

theorem other_chunk_1_11 :
    (∀ j : Fin 16, (11 : Fin 16)≤j →
      (rawBExpr 16 5003 (recipe 1 11) (recipe 1 j)).eval profile1≤rawProfile1 (.b 11 j)) ∧
    (∀ j : Fin 16, (11 : Fin 16)≤j → j.val+1<16 →
      (rawMExpr 16 5003 (recipe 1 11) (recipe 1 j) (recipe 1 (next j))).eval profile1≤rawProfile1 (.m 11 j)) ∧
    (∀ l : Fin 16, (11 : Fin 16)<l →
      pCore 16 caps.pcross profile1 (recipe 1 11) (recipe 1 (next 11)) (recipe 1 l)
        (rawProfile1 (.a (next 11) l))≤rawProfile1 (.p 11 l)) := by
  decide +kernel

theorem d_chunk_1_11 : ∀ j l : Fin 16, (11 : Fin 16)≤j → j<l →
    dCore 16 5003 profile1 (recipe 1 11) (recipe 1 j) (recipe 1 (next j)) (recipe 1 l)
      (rawProfile1 (.m 11 j)+rawProfile1 (.p j l))≤rawProfile1 (.d 11 j l) := by
  decide +kernel

end ThreeBoundMinmaxNumeric.Endpoint16

#print axioms ThreeBoundMinmaxNumeric.Endpoint16.d_chunk_1_11


