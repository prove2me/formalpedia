-- Prove2me | solution 1 for GroundTheory.ProfCoh.PoitouTateHypotheses.sha
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-19T00:09:55.235094+00:00
-- url     : https://prove2.me/submissions/3363ea3f-c6da-4106-97af-064167001d6e

import Mathlib
import Definitions.hex_29.hex_2e.Def_GroundTheory_ProfiniteCohomology_PoitouTate_PtCompactDualMapEqZeroOfPtCompactToGlobalEqZero
import Definitions.hex_ac.hex_dd.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Abstract
import Theorems.hex_6f.hex_48.Thm_GroundTheory_ProfCoh_bijective_flip_of_bijective_qz
import Theorems.hex_98.hex_c5.Thm_GroundTheory_ProfCoh_PoitouTateHypotheses_bijective_ptShaPairing
import Theorems.hex_53.hex_78.Thm_GroundTheory_ProfCoh_finite_of_nonempty_addEquiv
import Theorems.hex_4a.hex_da.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero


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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] [∀ v, CompactSpace (Hv v)] (φ : ∀ v, Hv v →ₜ* G) [Fintype ι]
  {n : ℕ} [NeZero n] (D : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  (t : compactCohomologyRes φ D 3 →+ ZMod n)
  (inv : ∀ v, cohomology (Rep.res (φ v).toMonoidHom D) 2 →+ QZ)
variable (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
open GroundTheory.ProfCoh.PoitouTateHypotheses
variable {φ D t inv} (P : PoitouTateHypotheses φ D t inv)
include P
namespace GroundTheory.ProfCoh.PoitouTateHypotheses
theorem _root_.solution (hM : ∀ m : M, n • m = 0) :
    Finite (ptSha φ M 1) ∧ Finite (ptSha φ (dualRep D M) 2) ∧
      Function.Bijective (ptShaPairing φ D M t) ∧ Function.Bijective (ptShaPairing φ D M t).flip := by
  obtain ⟨U₀, H⟩ := P.compactDuality
  have hnD := nsmul_eq_zero_of_nonempty_addEquiv H.nonempty_addEquiv
  have : Finite D := finite_of_nonempty_addEquiv H.nonempty_addEquiv
  have : Finite (dualRep D M) := finite_dualRep
  have := P.finite_cohomology M hM 1
  have := P.finite_cohomology (dualRep D M) (nsmul_dualRep_eq_zero hnD) 2
  have h1 : Finite (ptSha φ M 1) := Finite.of_injective _ Subtype.val_injective
  have h2 : Finite (ptSha φ (dualRep D M) 2) := Finite.of_injective _ Subtype.val_injective
  have hb := P.bijective_ptShaPairing M hM
  exact ⟨h1, h2, hb, bijective_flip_of_bijective_qz _ hb⟩
end GroundTheory.ProfCoh.PoitouTateHypotheses
