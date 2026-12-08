-- Prove2me | solution 3 for LateralTheory.EWeil.ContinCut.evk_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:39:10.920776+00:00
-- url     : https://prove2.me/submissions/b488a370-93b9-4e84-9024-01898fc669aa

import Definitions.hex_5a.hex_0a.Def_Development_EtaleCohomology_WeilConjectures_CurveCut
import Definitions.hex_4d.hex_c6.Def_Development_EtaleCohomology_WeilConjectures_ContinCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.ContinCut
universe u v
theorem solution (l : ℕ) [Fact l.Prime] (E : Spc) (n i : ℤ) (k : ℕ) (x : Hl l E n i) : evk l E n i k x = x.1 k := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold evk; first | rfl | simp_all | ring | omega | grind | aesop)
