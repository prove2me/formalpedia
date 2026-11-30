-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.projectiveLineCoord_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T05:24:00.558967+00:00
-- url     : https://prove2.me/submissions/37f97968-2ae0-4aa6-95fb-180a322b1a11

import Definitions.hex_4d.hex_41.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineMultihomogClassify
import Definitions.hex_0f.hex_2f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineHomogeneousLift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial OnePoint
noncomputable section
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (x : OnePoint ℂ) : projLineAffineCoordinate 0 x = fun _ => x.elim 0 id := by
  funext l
  simp [projLineAffineCoordinate]
end ReciprocityTheory.AnForm.R
