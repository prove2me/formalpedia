-- Prove2me | solution 1 for OAI.C0Absorption.finiteEmbed_block_outside
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T22:43:02.42411+00:00
-- url     : https://prove2.me/submissions/f2b61cea-c89b-4d44-b2de-6e7081d9d762

import Mathlib
import Definitions.hex_74.hex_54.Def_C0Absorption
import Definitions.hex_49.hex_bc.Def_OAI_Analysis_C0Absorption_Molecules
import Definitions.hex_ab.hex_b1.Def_OAI_Analysis_C0Absorption_Norm
import Definitions.hex_0d.hex_fd.Def_OAI_Analysis_C0Absorption_Completion
import Definitions.hex_33.hex_13.Def_OAI_Analysis_C0Absorption_Signs
import Definitions.hex_61.hex_56.Def_OAI_Analysis_C0Absorption_Lists
import Definitions.hex_47.hex_a2.Def_OAI_Analysis_C0Absorption_Pairings
import Definitions.hex_86.hex_6d.Def_OAI_Analysis_C0Absorption_Localization
import Definitions.hex_d3.hex_aa.Def_OAI_Analysis_C0Absorption_Coordinates
import Definitions.hex_df.hex_79.Def_OAI_Analysis_C0Absorption_Triangular
import Definitions.hex_64.hex_1f.Def_OAI_Analysis_C0Absorption_Tests
import Definitions.hex_64.hex_71.Def_OAI_Analysis_C0Absorption_Duality
import Definitions.hex_22.hex_51.Def_OAI_Analysis_C0Absorption_Selection
import Definitions.hex_78.hex_64.Def_OAI_Analysis_C0Absorption_Supports
import Definitions.hex_f0.hex_f4.Def_OAI_Analysis_C0Absorption_Operations
import Definitions.hex_72.hex_62.Def_OAI_Analysis_C0Absorption_Detection
import Definitions.hex_15.hex_db.Def_OAI_Analysis_C0Absorption_Grid
import Definitions.hex_62.hex_4a.Def_OAI_Analysis_C0Absorption_Weights
import Definitions.hex_b8.hex_4d.Def_OAI_Analysis_C0Absorption_Angles
import Definitions.hex_5b.hex_f9.Def_OAI_Analysis_C0Absorption_Blocks
import Definitions.hex_d7.hex_8c.Def_OAI_Analysis_C0Absorption_Correction
import Definitions.hex_21.hex_88.Def_OAI_Analysis_C0Absorption_Frozen
import Definitions.hex_e6.hex_0a.Def_OAI_Analysis_C0Absorption_Tags
import Definitions.hex_f0.hex_92.Def_OAI_Analysis_C0Absorption_Operators
import Definitions.hex_ab.hex_ab.Def_OAI_Analysis_C0Absorption_Shift
import Definitions.hex_49.hex_da.Def_OAI_Analysis_C0Absorption_Space
import Definitions.hex_b9.hex_2f.Def_OAI_Analysis_C0Absorption_Finite

open OAI OAI.C0Absorption
open Set Filter Topology
open scoped NNReal BigOperators ZeroAtInfty
open NormedSpace
open Set Filter Topology NormedSpace
open scoped NNReal BigOperators ZeroAtInfty


theorem solution {N : ℕ} (x : FInput N) (γ : Label)
    (hγ : N < γ.level.1 ∨ N < γ.level.2) : finiteEmbed N x (labelIndex γ)=0 := by
  apply sparseC0_outside
  rintro ⟨a, ha⟩
  rcases a with i | δ
  · exact rowIndex_ne_labelIndex i.val γ ha
  · have he : fLabel δ = γ := labelIndex_injective ha
    have hl := congrArg Label.level he
    simp only [fLabel, blockLabel_level] at hl
    rw [← hl] at hγ
    rcases hγ with h | h
    · exact absurd h (by simp; omega)
    · exact absurd h (by simp; omega)

