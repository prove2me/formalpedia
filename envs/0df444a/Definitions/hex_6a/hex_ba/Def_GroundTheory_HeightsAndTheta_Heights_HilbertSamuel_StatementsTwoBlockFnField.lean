-- Prove2me | Definitions.hex_6a.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockFnField
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockFnField
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:17:25.494822+00:00
-- url     : https://prove2.me/theorems/6aba7515-3326-5973-95b7-2d5414c04f19
-- title:
--   Statements Two Block Fn Field
-- statement:
--   Definitions and structural lemmas for Statements Two Block Fn Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/StatementsTwoBlockFnField.lean

import Mathlib
import Definitions.hex_fd.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_TwoBlockModel
import Definitions.hex_08.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_GenericFibreKerTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
def TwoBlockFnField.Statement : Prop :=
  ∀ (Ω : Type) [Field Ω] [CharZero Ω] (κ : Type) [Fintype κ] (x : Ix κ → Ω) (B : Matrix (Ix κ) (Ix κ) ℚ),
    IsInvMat B →
      blockFnField (ι := FinTwoTypeFamily κ) (pair x (matAct B x)) = blockFnField (ι := GlobalTheory κ) x ∧
        blockFnField (ι := GlobalTheory κ) (matAct B x) = blockFnField (ι := GlobalTheory κ) x
end
end GroundTheory.Heights₂.Heights.HilbertSamuel


