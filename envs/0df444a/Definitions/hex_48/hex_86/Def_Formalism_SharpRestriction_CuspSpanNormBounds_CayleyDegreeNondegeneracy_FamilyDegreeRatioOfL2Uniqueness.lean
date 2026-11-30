-- Prove2me | Definitions.hex_48.hex_86.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyDegreeRatioOfL2Uniqueness
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_FamilyDegreeRatioOfL2Uniqueness
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:17.160499+00:00
-- url     : https://prove2.me/theorems/4886f92c-2c35-59a6-9597-d1f8d04bfa71
-- title:
--   Family Degree Ratio Of L2 Uniqueness
-- statement:
--   Definitions and structural lemmas for Family Degree Ratio Of L2 Uniqueness, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/FamilyDegreeRatioOfL2Uniqueness.lean

import Definitions.hex_17.hex_1b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_DegreeL2RangeHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.ThB Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma MeasureTheory
open scoped InnerProductSpace ENNReal
section Fam
variable {eps : ℝ} (Fm : FamP eps)
def deg_L2F (Cg cb Cu cT CT C0 : ℝ) : Prop :=
  ∀ Cn : ℝ, OwnEv Fm fun C' Cl x i => DegreeL2RangeHypothesis (Fm.D x i) (Fm.L x i) C' Cl Cg cb Cu cT CT C0 Cn
end Fam
end Formalism.MainNotions.BridgeLemma₂
end


