-- Prove2me | Definitions.hex_10.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_AevApply
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T16:26:22.288547+00:00
-- url     : https://prove2.me/theorems/1066a52c-541e-5bbd-81ac-e20d9e6e20bd
-- title:
--   Aev Apply
-- statement:
--   Definitions and structural lemmas for Aev Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/OddWeightCycles/AevApply.lean

import Definitions.hex_e5.hex_1c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_SinvOfSwt
import Definitions.hex_8b.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_OddWeightCycles_WOneOdd
import Definitions.hex_56.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_SBStarOdd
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
variable {L : Type} [Field L] [NumberField L]
def Aev (m : ℕ) {q : ℕ} (x : Pat L q) : Chn (Gm L m) q →ₗ[ℝ] ℝ :=
  evL (emb L m) (intP (ext (AT (N := m) x))) (one L m)
end PositivityTheory.KB.BlockEvaluationBounds
end


