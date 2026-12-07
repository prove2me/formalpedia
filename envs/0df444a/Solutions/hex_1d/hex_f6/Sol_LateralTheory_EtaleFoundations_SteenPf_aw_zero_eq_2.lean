-- Prove2me | solution 2 for LateralTheory.EtaleFoundations.SteenPf.aw_zero_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:12.940577+00:00
-- url     : https://prove2.me/submissions/0366b444-0cd5-40de-baf1-21d4c2dee1c0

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
theorem solution : Pr.aw 0 = Pr.wa 0 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
