-- Prove2me | solution 3 for GlobalTheory.IndefiniteRowSideFullHecke.PerfectPairings.mulNat_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:11:33.826944+00:00
-- url     : https://prove2.me/submissions/647fdef9-cc36-415e-adc6-80d1bbbd9777

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_84.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_PerfectPairings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PerfectPairings
theorem solution {R : Type} [CommRing R] {d : ℕ} (G : FGLaw R d) (n : ℕ) :
    mulNat G (n + 1) = G.add (mulNat G n) (pt R d 0) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold mulNat; try unfold G.add; first | rfl | omega | ring | norm_num | simp_all | grind)
