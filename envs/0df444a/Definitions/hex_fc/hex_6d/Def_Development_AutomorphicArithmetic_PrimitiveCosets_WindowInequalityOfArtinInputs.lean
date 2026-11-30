-- Prove2me | Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
-- name    : Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T20:09:28.262923+00:00
-- url     : https://prove2.me/theorems/fc6d3b7e-ff4e-5c69-af50-267dd68866d0
-- title:
--   Window Inequality Of Artin Inputs
-- statement:
--   Definitions and structural lemmas for Window Inequality Of Artin Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/WindowInequalityOfArtinInputs.lean

import Definitions.hex_58.hex_de.Def_Development_AutomorphicArithmetic_PrimitiveCosets_CoreGm
import Definitions.hex_b7.hex_4f.Def_Development_AutomorphicArithmetic_PrimitiveCosets_Imports
import Definitions.hex_af.hex_30.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_TopWin
import Theorems.hex_b0.hex_3f.Thm_Deduction_CharacterBalanceMoves_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions
def FamCoreConstantBounds {eps : ℝ} (Fm : FamCore eps) (eD eL K cHH eK x : ℝ) : Prop :=
  ∃ i : Fm.Ix x, CoreAtH (Fm.D x i).host.toHostRaw (Fm.D x i).host.TT eD eL K cHH eK eps x
variable {Fam : ℝ → Type 1} {core : ∀ {eps : ℝ}, Fam eps → FamCore eps}
  {Tied : ∀ {eps : ℝ}, Fam eps → (eD eL K cHH eK CL x : ℝ) → Prop}
end UpperTheory.Comparison₂
end


