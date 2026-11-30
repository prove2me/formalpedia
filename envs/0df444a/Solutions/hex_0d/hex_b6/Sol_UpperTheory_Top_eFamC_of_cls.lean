-- Prove2me | solution 1 for UpperTheory.Top.eFamC_of_cls
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:41:00.763516+00:00
-- url     : https://prove2.me/submissions/c92fa0f4-58c8-4610-b109-a616a1454f57

import Definitions.hex_41.hex_86.Def_Development_AutomorphicArithmetic_CharacterBoxes_Supply
import Definitions.hex_c7.hex_27.Def_Development_AutomorphicArithmetic_CharacterBoxes_DivinNOfHypV
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_23.hex_04.Def_Development_AutomorphicArithmetic_CharacterBoxes_ZeroFreeAllOfTopG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Top
open Formalism.BasicNotions Formalism.MainNotions Formalism.HC GlobalTheory.EX
namespace UpperTheory.Top
theorem _root_.solution (ψ : PChar) (la : ℝ) {eps : ℝ} (Fm : FamP eps) (h : (GChi ψ).cls la Fm) :
    EFamC (Level.cyc ψ) Fm.toFamCore := by
  refine ⟨4, Fm.x1 + 1, fun x hx i => ?_⟩
  have h1 := (h.2 x (by linarith) i).1
  rw [Fm.L_x x i (by linarith), Fm.L_eps x i] at h1
  exact h1
end UpperTheory.Top
