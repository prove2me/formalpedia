-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.expSet_eq_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:41:01.938025+00:00
-- url     : https://prove2.me/submissions/507dd985-804b-4313-be83-ad124f2d1c40

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_ad.hex_e4.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_MemUnitaryGroupIffMulConjTranspose
import Definitions.hex_2b.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SGauge
import Theorems.hex_66.hex_df.Thm_Formalism_MainNotions_S_Gauge_uMat_expG
import Theorems.hex_db.hex_79.Thm_Formalism_MainNotions_S_Gauge_uMat_inj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open MeasureTheory Filter Topology
open scoped ENNReal Kronecker Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (A : Set (gLie ε)) : expSet ε A = expG ε '' A := by
  ext g
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨x, hx, uMat_inj ((uMat_expG ε x).trans e.symm)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, uMat_expG ε x⟩
end Formalism.MainNotions.S.Gauge
