-- Prove2me | solution 1 for BookProof.NonnegSemigroup.isSelfAdjoint_approxS
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-25T15:08:30.290365+00:00
-- url     : https://prove2.me/submissions/a42c84e2-3259-4e0c-944c-88a571ac5924

-- Generated from ChapterNonnegSemigroup.lean — solution of BookProof.NonnegSemigroup.isSelfAdjoint_approxS
import Mathlib
import Definitions.hex_09.hex_a6.Def_ChapterNonnegSemigroup
import Theorems.hex_59.hex_59.Thm_BookProof_NonnegSemigroup_isSelfAdjoint_expNeg
import Definitions.hex_3c.hex_8f.Def_ChapterClosureUniqueness
import Definitions.hex_65.hex_91.Def_ChapterPositiveSquareRootUnique
import Definitions.hex_3e.hex_94.Def_ChapterNonnegResolvent
import Definitions.hex_30.hex_c1.Def_ChapterNonnegUnitaryGroup
open BookProof.NonnegSemigroup




open BookProof.ClosureUniqueness BookProof.PositiveSquareRoot BookProof.NonnegResolvent
open BookProof.NonnegUnitaryGroup
open Filter Topology NormedSpace
open scoped InnerProductSpace

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
variable {T : Submodule ℂ (F × F)}

set_option maxHeartbeats 1000000 in
theorem solution (hT : IsNonnegSelfAdjoint T) (n : ℕ) (t : ℝ) :
    IsSelfAdjoint (approxS hT n t) := isSelfAdjoint_expNeg (isSelfAdjoint_yosidaAt hT n) t
