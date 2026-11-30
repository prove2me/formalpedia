-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.SteenPf.deg_aw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:28:29.074533+00:00
-- url     : https://prove2.me/submissions/9a5862db-2751-474c-97be-491c65ed97cc

import Definitions.hex_83.hex_82.Def_Development_EtaleCohomology_TateTwists_PrismAlexanderWhitneySwapChainHomotopy
import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.SteenPf
namespace LateralTheory.EtaleFoundations.SteenPf
theorem _root_.solution (N : ℕ) : Pr.Deg N (Pr.aw N) := by
  intro z hz
  unfold Pr.aw at hz
  obtain ⟨p, -, hp⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hz)
  have := Finsupp.support_single_subset hp
  rw [Finset.mem_singleton] at this
  subst this
  have := p.isLt
  show (p : ℕ) + (N - p) = N
  omega
end LateralTheory.EtaleFoundations.SteenPf
