-- Prove2me | solution 1 for GlobalTheory.T.semiFib_lie_lattice_full
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:06:38.698126+00:00
-- url     : https://prove2.me/submissions/ab1d2f07-f7e4-442e-a238-f1766b41ebe1

import Mathlib
import Definitions.hex_77.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFull
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_75.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiFibLieLatticeFullStatement
import Theorems.hex_f4.hex_ff.Thm_GlobalTheory_LieHt_SemiFib_full_lieLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K), Full F.lieLat := by
  first | exact @GlobalTheory.LieHt.SemiFib.full_lieLat | exact GlobalTheory.LieHt.SemiFib.full_lieLat | (intros; apply GlobalTheory.LieHt.SemiFib.full_lieLat <;> assumption)
end _root_.GlobalTheory.T
