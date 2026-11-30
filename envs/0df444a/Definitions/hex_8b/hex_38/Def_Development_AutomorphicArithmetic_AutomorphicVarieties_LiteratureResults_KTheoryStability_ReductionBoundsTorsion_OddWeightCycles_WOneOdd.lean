-- Prove2me | Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T16:17:22.922466+00:00
-- url     : https://prove2.me/theorems/8b3856f7-f179-41f7-ada1-0d4a1569d5ea
-- title:
--   WOne Odd
-- statement:
--   Definitions and structural lemmas for WOne Odd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/WOneOdd.lean

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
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
namespace PositivityTheory.KB.BlockEvaluationBounds
open BlockInvariants
def WOneOdd : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (N q : ℕ) (x : Pat L q), Odd q → ncyc x.1 = 1 →
    ∃ (r : ℝ) (w : InfinitePlace L), AT (N := N) x =
      r • (AT (N := N) ((finRotate q, fun _ => w, false) : Pat L q) +
        AT (N := N) ((finRotate q, fun _ => w, true) : Pat L q))
def WRot : Prop := ∀ q : ℕ, 0 < q → ncyc (finRotate q) = 1
end PositivityTheory.KB.BlockEvaluationBounds
end


