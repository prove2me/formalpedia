-- Prove2me | Definitions.hex_ef.hex_9f.Def_AdaptiveRefresh_Main_Reduction_InstructionBlocks
-- name    : AdaptiveRefresh_Main_Reduction_InstructionBlocks
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T20:51:37.449931+00:00
-- url     : https://prove2.me/theorems/ef9f43ad-c0fa-5cc1-ab3f-efe5d4687e81
-- title:
--   Instruction relocation and arithmetic blocks for the expander scheduler
-- statement:
--   Relocating an instruction block translates its branch destinations. The definitions also insert a core instruction block into an online program.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

set_option autoImplicit false

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

def relocateBranch (base : ℕ) : ArithmeticInstruction → ArithmeticInstruction
  | .natBranch x y a b => .natBranch x y (base + a) (base + b)
  | .realBranch x y a b => .realBranch x y (base + a) (base + b)
  | .jump t => .jump (base + t)
  | instruction => instruction

private def shiftPC (base : ℕ) (s : ArithmeticState) : ArithmeticState :=
  {s with pc := base + s.pc}

def embedCoreBlock (leading : OnlineProgram) (block : List ArithmeticInstruction)
    (trailing : OnlineProgram) : OnlineProgram :=
  leading ++ block.map (fun ins => .core (relocateBranch leading.length ins)) ++ trailing

def relocateOnline (base : ℕ) : OnlineInstruction → OnlineInstruction
  | .core op => .core (relocateBranch base op)
  | op => op

def relocateInteraction (base : ℕ) (s : InteractionState) : InteractionState :=
  {s with machine := shiftPC base s.machine}

private def eraseOnline : OnlineInstruction → ArithmeticInstruction
  | .core op => op
  | _ => .halt

end AdaptiveRefresh.Main.Reduction


