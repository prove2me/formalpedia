-- Prove2me | solution 1 for UpperTheory.Esk.MinkowskiBoundLemmas.cst_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T17:54:05.730644+00:00
-- url     : https://prove2.me/submissions/cf7eb2aa-c8a2-4655-a93f-3c3282934dab

import Mathlib
import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_e9.hex_3d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_AMinkP
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Module Finset
open UpperTheory UpperTheory.Esk UpperTheory.Esk.MinkowskiBoundLemmas
open scoped Classical
namespace UpperTheory.Esk.MinkowskiBoundLemmas
theorem _root_.solution (F : Type) [Field F] [NumberField F] [IsTotallyReal F] : 0 < cst F := by
  unfold cst; exact Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
end UpperTheory.Esk.MinkowskiBoundLemmas
