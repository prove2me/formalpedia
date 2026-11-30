-- Prove2me | Definitions.hex_00.hex_53.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:52:11.557259+00:00
-- url     : https://prove2.me/theorems/00530203-fc33-5ddd-bc4c-027c1f1ba673
-- title:
--   Logarithmic Sums
-- statement:
--   Definitions and structural lemmas for Logarithmic Sums, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums.lean

import Definitions.hex_fa.hex_85.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_RemainingCountingStatement
import Definitions.hex_59.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_GainBoundAllAddOneOfGainBoundAllRequired
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_3b.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_LatticeChainSuccOfPartial
import Definitions.hex_e6.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSumNumericFacts
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
import Definitions.hex_b7.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_StarFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf
def RestStar {eps : ℝ} (Fm : FamP eps) : Prop :=
  ∀ K : Consts, K.Nonneg → ∀ C31 Ce Cm : ℝ, 0 < C31 → ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ C ≥ C0,
    ∀ (X : ∀ x (i : Fm.Ix x), Inst (Fm.D x i) (Fm.L x i)) (Y : ∀ x (i : Fm.Ix x), LatInst (Fm.D x i)),
      AdmFam Fm K X Y C31 Ce Cm → ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
        StarAll (X x i) K C ((Fm.L x i).sc.b ^ (x ^ (-(eps / 2))))
end Formalism.MainNotions.AuxBlock8.Pf
end


