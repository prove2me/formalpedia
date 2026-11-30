-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.convex_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:21:24.633043+00:00
-- url     : https://prove2.me/submissions/20b58943-2954-4a21-96f8-b3e6491b61f1

import Definitions.hex_e5.hex_19.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PadMHerm
import Definitions.hex_6e.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SimplexCompact

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
open ComplexOrder
namespace PositivityTheory.KB.BlockInvariants
theorem _root_.solution : Convex ℝ (Pos L N) := by
  intro x hx y hy a b ha hb hab
  simp only [Pos, Set.mem_setOf_eq] at *
  intro w
  have hm : mat (a • x + b • y) w = (a : ℂ) • mat x w + (b : ℂ) • mat y w := by simp [mat]
  rw [hm]
  rcases ha.lt_or_eq with ha' | ha'
  · exact (Matrix.PosDef.smul (hx w) (Complex.zero_lt_real.mpr ha')).add_posSemidef
      ((hy w).posSemidef.smul (Complex.zero_le_real.mpr hb))
  · subst ha'
    have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hy w
end PositivityTheory.KB.BlockInvariants
