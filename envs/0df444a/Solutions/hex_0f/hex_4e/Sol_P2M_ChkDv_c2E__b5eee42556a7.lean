-- Prove2me | solution 1 for P2M_ChkDv_c2E__b5eee42556a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:01:22.430136+00:00
-- url     : https://prove2.me/submissions/00f1d046-7bd5-4358-a5f3-ca0926445999

import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_c2.hex_f1.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_DvConv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ChkDv
open Formalism.BasicNotions
namespace ChkDv
theorem _root_.solution : PI.Dv.ProjA → PI.Dv.ProjB → PI.Dv.ProjC → Formalism.MainNotions.PrimeDegreeVariant.projection_lemma_base_level :=
  fun a b c K _ _ _ _ A e n h => ⟨a K A e n h, b K A e n h, c K A e n h⟩
end ChkDv
