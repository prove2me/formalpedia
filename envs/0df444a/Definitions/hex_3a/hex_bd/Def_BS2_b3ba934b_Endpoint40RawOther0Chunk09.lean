-- Prove2me | Definitions.hex_3a.hex_bd.Def_BS2_b3ba934b_Endpoint40RawOther0Chunk09
-- name    : BS2_b3ba934b_Endpoint40RawOther0Chunk09
-- status  : Definition
-- author  : @yousofy
-- created : 2026-10-26T16:15:30.78612+00:00
-- url     : https://prove2.me/theorems/3abd812c-4fc4-4faf-a82c-ad103c059967
-- title:
--   Sensitivity separation: Endpoint40RawOther0Chunk09 (complete source module)
-- statement:
--   Complete Lean source module `Endpoint40RawOther0Chunk09` from the two verified sensitivity separation proofs. The module supplies the definitions, auxiliary lemmas, and exact finite certificates used by its dependent modules. All original declarations and proof bodies are retained; only local import module paths are changed for Prove2Me. The final campaign goals are published separately as theorems with submitted solutions.
-- source:
--   Attached verified checkpoint block_sensitivity_three_bounds; lean_project/Endpoint40RawOther0Chunk09.lean; original SHA-256 37e3001c631e79704a1edf82506ad37f5179abe8f76d1a76b4bcd9d27f100f4b; campaign https://prove2.me/campaigns/block-sensitivity-vs-sensitivity

import Definitions.hex_d9.hex_f4.Def_BS2_b3ba934b_Endpoint40NumericData
import Definitions.hex_6c.hex_34.Def_BS2_b3ba934b_RawCoreBounds
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2000000
set_option maxHeartbeats 0

namespace ThreeBoundNumeric.Endpoint40
open ThreeBoundFullProfile

theorem ordinaryA_chunk_0_18 : ∀ j : Fin 40, (18 : Fin 40)≤j →
    ((recipe 0 j).tolerance=0 ∨ 3≤(recipe 0 j).tolerance) →
    rawAFast 40 profile0 caps records (recipe 0 18) (recipe 0 j)≤rawProfile0 (.a 18 j) := by
  decide +kernel

theorem other_chunk_0_18 :
    (∀ j : Fin 40, (18 : Fin 40)≤j →
      (rawBExpr 40 5003 (recipe 0 18) (recipe 0 j)).eval profile0≤rawProfile0 (.b 18 j)) ∧
    (∀ j : Fin 40, (18 : Fin 40)≤j → j.val+1<40 →
      (rawMExpr 40 5003 (recipe 0 18) (recipe 0 j) (recipe 0 (next j))).eval profile0≤rawProfile0 (.m 18 j)) ∧
    (∀ l : Fin 40, (18 : Fin 40)<l →
      pCore 40 profile0 caps (recipe 0 18) (recipe 0 (next 18)) (recipe 0 l)
        (rawProfile0 (.a (next 18) l))≤rawProfile0 (.p 18 l)) := by
  decide +kernel

theorem d_chunk_0_18 : ∀ j l : Fin 40, (18 : Fin 40)≤j → j<l →
    dCore 40 5003 profile0 (recipe 0 18) (recipe 0 j) (recipe 0 (next j)) (recipe 0 l)
      (rawProfile0 (.m 18 j)+rawProfile0 (.p j l))≤rawProfile0 (.d 18 j l) := by
  decide +kernel

theorem ordinaryA_chunk_0_19 : ∀ j : Fin 40, (19 : Fin 40)≤j →
    ((recipe 0 j).tolerance=0 ∨ 3≤(recipe 0 j).tolerance) →
    rawAFast 40 profile0 caps records (recipe 0 19) (recipe 0 j)≤rawProfile0 (.a 19 j) := by
  decide +kernel

theorem other_chunk_0_19 :
    (∀ j : Fin 40, (19 : Fin 40)≤j →
      (rawBExpr 40 5003 (recipe 0 19) (recipe 0 j)).eval profile0≤rawProfile0 (.b 19 j)) ∧
    (∀ j : Fin 40, (19 : Fin 40)≤j → j.val+1<40 →
      (rawMExpr 40 5003 (recipe 0 19) (recipe 0 j) (recipe 0 (next j))).eval profile0≤rawProfile0 (.m 19 j)) ∧
    (∀ l : Fin 40, (19 : Fin 40)<l →
      pCore 40 profile0 caps (recipe 0 19) (recipe 0 (next 19)) (recipe 0 l)
        (rawProfile0 (.a (next 19) l))≤rawProfile0 (.p 19 l)) := by
  decide +kernel

theorem d_chunk_0_19 : ∀ j l : Fin 40, (19 : Fin 40)≤j → j<l →
    dCore 40 5003 profile0 (recipe 0 19) (recipe 0 j) (recipe 0 (next j)) (recipe 0 l)
      (rawProfile0 (.m 19 j)+rawProfile0 (.p j l))≤rawProfile0 (.d 19 j l) := by
  decide +kernel

end ThreeBoundNumeric.Endpoint40

#print axioms ThreeBoundNumeric.Endpoint40.d_chunk_0_19


