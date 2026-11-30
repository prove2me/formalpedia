-- Prove2me | solution 1 for P2M_ReciprocityTheory_AnForm_R_AffPres_isAffineOpen_V__9cca420f009a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:59:55.236382+00:00
-- url     : https://prove2.me/submissions/b8bc44c7-576a-495e-88e1-5fbde468fe1b

import Definitions.hex_ab.hex_96.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_MemBasicOpenSecHomIff
import Definitions.hex_01.hex_44.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BijOnClosedPointsOfIsIso
import Definitions.hex_83.hex_ca.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjDehom
import Definitions.hex_6d.hex_4f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_EvalValChartCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
open ReciprocityTheory.AnForm.R.AffPres
variable {W : Scheme.{0}} {s : W ⟶ Spec (.of ℂ)} (P : AffPres s)
namespace ReciprocityTheory.AnForm.R.AffPres
theorem _root_.solution : IsAffineOpen P.V := by
  have : IsAffine P.V.toScheme := IsAffine.of_isIso P.iso.hom
  exact this
end ReciprocityTheory.AnForm.R.AffPres
