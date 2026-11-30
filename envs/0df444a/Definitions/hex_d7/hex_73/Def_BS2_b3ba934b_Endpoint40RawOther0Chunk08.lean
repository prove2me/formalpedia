-- Prove2me | Definitions.hex_d7.hex_73.Def_BS2_b3ba934b_Endpoint40RawOther0Chunk08
-- name    : BS2_b3ba934b_Endpoint40RawOther0Chunk08
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T16:14:43.426763+00:00
-- url     : https://prove2.me/theorems/d77302fb-3d40-4787-aad4-f44126bcd760
-- title:
--   Sensitivity separation: Endpoint40RawOther0Chunk08 (complete source module)
-- statement:
--   Complete Lean source module `Endpoint40RawOther0Chunk08` from the two verified sensitivity separation proofs. The module supplies the definitions, auxiliary lemmas, and exact finite certificates used by its dependent modules. All original declarations and proof bodies are retained; only local import module paths are changed for Prove2Me. The final campaign goals are published separately as theorems with submitted solutions.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RawOther0Chunk08.lean; original SHA-256 4007c4c03b555051b0fa380193e54e2ad9d64e84730807a1013b98930d69ad42; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_d9.hex_f4.Def_BS2_b3ba934b_Endpoint40NumericData
import Definitions.hex_6c.hex_34.Def_BS2_b3ba934b_RawCoreBounds
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace ThreeBoundNumeric.Endpoint40
open ThreeBoundFullProfile

theorem ordinaryA_chunk_0_16 : ∀ j : Fin 40, (16 : Fin 40)≤j →
    ((recipe 0 j).tolerance=0 ∨ 3≤(recipe 0 j).tolerance) →
    rawAFast 40 profile0 caps records (recipe 0 16) (recipe 0 j)≤rawProfile0 (.a 16 j) := by
  decide +kernel

theorem other_chunk_0_16 :
    (∀ j : Fin 40, (16 : Fin 40)≤j →
      (rawBExpr 40 5003 (recipe 0 16) (recipe 0 j)).eval profile0≤rawProfile0 (.b 16 j)) ∧
    (∀ j : Fin 40, (16 : Fin 40)≤j → j.val+1<40 →
      (rawMExpr 40 5003 (recipe 0 16) (recipe 0 j) (recipe 0 (next j))).eval profile0≤rawProfile0 (.m 16 j)) ∧
    (∀ l : Fin 40, (16 : Fin 40)<l →
      pCore 40 profile0 caps (recipe 0 16) (recipe 0 (next 16)) (recipe 0 l)
        (rawProfile0 (.a (next 16) l))≤rawProfile0 (.p 16 l)) := by
  decide +kernel

theorem d_chunk_0_16 : ∀ j l : Fin 40, (16 : Fin 40)≤j → j<l →
    dCore 40 5003 profile0 (recipe 0 16) (recipe 0 j) (recipe 0 (next j)) (recipe 0 l)
      (rawProfile0 (.m 16 j)+rawProfile0 (.p j l))≤rawProfile0 (.d 16 j l) := by
  decide +kernel

theorem ordinaryA_chunk_0_17 : ∀ j : Fin 40, (17 : Fin 40)≤j →
    ((recipe 0 j).tolerance=0 ∨ 3≤(recipe 0 j).tolerance) →
    rawAFast 40 profile0 caps records (recipe 0 17) (recipe 0 j)≤rawProfile0 (.a 17 j) := by
  decide +kernel

theorem other_chunk_0_17 :
    (∀ j : Fin 40, (17 : Fin 40)≤j →
      (rawBExpr 40 5003 (recipe 0 17) (recipe 0 j)).eval profile0≤rawProfile0 (.b 17 j)) ∧
    (∀ j : Fin 40, (17 : Fin 40)≤j → j.val+1<40 →
      (rawMExpr 40 5003 (recipe 0 17) (recipe 0 j) (recipe 0 (next j))).eval profile0≤rawProfile0 (.m 17 j)) ∧
    (∀ l : Fin 40, (17 : Fin 40)<l →
      pCore 40 profile0 caps (recipe 0 17) (recipe 0 (next 17)) (recipe 0 l)
        (rawProfile0 (.a (next 17) l))≤rawProfile0 (.p 17 l)) := by
  decide +kernel

theorem d_chunk_0_17 : ∀ j l : Fin 40, (17 : Fin 40)≤j → j<l →
    dCore 40 5003 profile0 (recipe 0 17) (recipe 0 j) (recipe 0 (next j)) (recipe 0 l)
      (rawProfile0 (.m 17 j)+rawProfile0 (.p j l))≤rawProfile0 (.d 17 j l) := by
  decide +kernel

end ThreeBoundNumeric.Endpoint40

#print axioms ThreeBoundNumeric.Endpoint40.d_chunk_0_17


