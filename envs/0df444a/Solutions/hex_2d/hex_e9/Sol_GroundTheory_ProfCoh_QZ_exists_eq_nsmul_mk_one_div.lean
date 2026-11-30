-- Prove2me | solution 1 for GroundTheory.ProfCoh.QZ.exists_eq_nsmul_mk_one_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:28:45.274525+00:00
-- url     : https://prove2.me/submissions/472fcddd-6cfa-43ba-8e7f-eda2b1b10577

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Theorems.hex_66.hex_71.Thm_GroundTheory_ProfCoh_QZ_mk_nsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
open GroundTheory.ProfCoh.QZ
namespace GroundTheory.ProfCoh.QZ
theorem _root_.solution {n : ℕ} (hn : 0 < n) {x : QZ} (hx : n • x = 0) :
    ∃ m : ℕ, x = m • mk (1 / n) := by
  have : Fact ((0 : ℚ) < 1) := ⟨one_pos⟩
  obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (p := (1 : ℚ)) (u := x) hn).1 hx
  refine ⟨m, ?_⟩
  rw [← mk_nsmul, ← hm, nsmul_eq_mul, mul_one, mul_one_div]
  rfl
end GroundTheory.ProfCoh.QZ
