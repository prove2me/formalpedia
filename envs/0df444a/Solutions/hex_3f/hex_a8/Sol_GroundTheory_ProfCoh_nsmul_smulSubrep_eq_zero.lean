-- Prove2me | solution 1 for GroundTheory.ProfCoh.nsmul_smulSubrep_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:26.419432+00:00
-- url     : https://prove2.me/submissions/6471e3ed-4673-4161-b056-61bf875b4815

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
import Theorems.hex_db.hex_2e.Thm_GroundTheory_ProfCoh_exists_eq_smul_of_smulSubrep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {M : Rep.{u} (ULift.{u} ℤ) G} {a b : ℕ}
    (hM : ∀ m : M, (a * b) • m = 0) (β : ℤ) (x : smulSubrep M ((β * b : ℤ) : ULift.{u} ℤ)) :
    a • x = 0 := by
  obtain ⟨m, hm⟩ := exists_eq_smul_of_smulSubrep M _ x
  refine Subtype.ext ?_
  change a • x.1 = 0
  rw [hm, smul_comm, Int.cast_smul_eq_zsmul, mul_zsmul, natCast_zsmul, ← mul_nsmul, hM, zsmul_zero]
end GroundTheory.ProfCoh
