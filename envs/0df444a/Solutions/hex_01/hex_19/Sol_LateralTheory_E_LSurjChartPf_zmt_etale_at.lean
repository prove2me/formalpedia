-- Prove2me | solution 1 for LateralTheory.E.LSurjChartPf.zmt_etale_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:32.520153+00:00
-- url     : https://prove2.me/submissions/6a1e9740-2434-4e41-a637-538a06dee572

import Definitions.hex_96.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LChartPf
import Mathlib
import Definitions.hex_55.hex_cd.Def_Development_EtaleCohomology_EtaleSheaves_SurjectiveCharts

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LSurjChartPf
namespace LateralTheory.E.LSurjChartPf
theorem _root_.solution (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] [Algebra.Etale A A']
    (q : Ideal A') [q.IsPrime] :
    ∃ S' : Subalgebra A A', S'.toSubmodule.FG ∧ ∃ r : S',
      r.1 ∉ q ∧ Function.Bijective (Localization.awayMap S'.val.toRingHom r) :=
  (Algebra.ZariskisMainProperty.of_finiteType q).exists_fg_and_exists_notMem_and_awayMap_bijective _
end LateralTheory.E.LSurjChartPf
