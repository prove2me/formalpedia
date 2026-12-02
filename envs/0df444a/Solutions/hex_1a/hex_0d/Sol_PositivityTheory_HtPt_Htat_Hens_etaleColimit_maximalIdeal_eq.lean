-- Prove2me | solution 1 for PositivityTheory.HtPt.Htat.Hens.etaleColimit.maximalIdeal_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T09:39:50.976517+00:00
-- url     : https://prove2.me/submissions/139de7ce-b7c1-4788-b2e2-9b9158bbaddd

import Mathlib
import Definitions.hex_0e.hex_71.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HtatHensA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Htat PositivityTheory.HtPt.Htat.Hens
open CategoryTheory Limits Polynomial IsLocalRing TensorProduct
universe u v w
variable (R : Type u) [CommRing R] (K : Type u) [Field K] [Algebra R K]
open PointedEtale
open PositivityTheory.HtPt.Htat.Hens.etaleColimit
variable {R K}
namespace PositivityTheory.HtPt.Htat.Hens.etaleColimit
theorem _root_.solution : maximalIdeal (etaleColimit R K) = RingHom.ker toK := by
  ext y
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_toK_ne_zero, not_not, RingHom.mem_ker]
end PositivityTheory.HtPt.Htat.Hens.etaleColimit
