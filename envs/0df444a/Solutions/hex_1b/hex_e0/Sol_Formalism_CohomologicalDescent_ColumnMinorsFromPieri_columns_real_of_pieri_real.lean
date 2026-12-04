-- Prove2me | solution 1 for Formalism.CohomologicalDescent.ColumnMinorsFromPieri.columns_real_of_pieri_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:37:00.074846+00:00
-- url     : https://prove2.me/submissions/eea12f50-35ab-481a-a0d9-b88e8771bf42

import Definitions.hex_7b.hex_d6.Def_Formalism_PieriBlockIdeals_LemmaDGradedOfPieriReal
import Definitions.hex_c7.hex_32.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LemmaDSkeletonFour
import Definitions.hex_f9.hex_93.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_PieriGenerated
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
import Theorems.hex_cb.hex_7a.Thm_Formalism_CohomologicalDescent_LC_columns_from_pieri
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.ColumnMinorsFromPieri
open Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample
namespace Formalism.CohomologicalDescent.ColumnMinorsFromPieri
theorem _root_.solution : ColumnsRealOfPieriReal := by
  intro hP p q w lam2 hanti hle n tau hcol z hz
  exact Formalism.CohomologicalDescent.LC.columns_from_pieri ℚ (Fin p) _ q _ n lam2 (hP p q w lam2 hanti hle n) tau
    (by simpa using hcol) z hz
end Formalism.CohomologicalDescent.ColumnMinorsFromPieri
