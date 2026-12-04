-- Prove2me | solution 1 for GroundTheory.ProfCoh.IsPrimePowGenerator.isZero_cohomology_of_primary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:19:30.395794+00:00
-- url     : https://prove2.me/submissions/1b01b605-20a1-48e6-8588-0d62e823b805

import Mathlib
import Definitions.hex_a2.hex_78.Def_GroundTheory_ProfiniteCohomology_Procyclic
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_5a.hex_22.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_HighProcyclic
import Theorems.hex_a1.hex_87.Thm_GroundTheory_ProfCoh_primary_coindCokernel_of_primary
import Theorems.hex_aa.hex_bb.Thm_GroundTheory_ProfCoh_IsPrimePowGenerator_isZero_cohomology_two
import Theorems.hex_6d.hex_f7.Thm_GroundTheory_GroupCoh_TateAcyclic_of_iso
import Theorems.hex_56.hex_af.Thm_GroundTheory_ProfCoh_IsZHatGenerator_isZero_cohomology_two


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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] {ℓ : ℕ} {σ : G}
namespace GroundTheory.ProfCoh
namespace IsPrimePowGenerator
theorem _root_.solution (hℓ : ℓ.Prime) (hσ : IsPrimePowGenerator ℓ σ)
    (A : Rep.{u} k G) [IsDiscreteRep A] (hA : ∀ a : A, ∃ e : ℕ, ℓ ^ e • a = 0) {n : ℕ} (hn : 2 ≤ n) :
    IsZero (cohomology A n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  clear hn
  induction m generalizing A with
  | zero => exact hσ.isZero_cohomology_two hℓ A hA
  | succ m ih =>
    exact (ih (coindCokernel A) (primary_coindCokernel_of_primary A hA)).of_iso
      (cohomologyCoindCokernelIso A (m + 1)).symm
end IsPrimePowGenerator
end GroundTheory.ProfCoh
