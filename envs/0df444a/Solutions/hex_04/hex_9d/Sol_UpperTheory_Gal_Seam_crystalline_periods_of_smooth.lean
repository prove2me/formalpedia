-- Prove2me | solution 1 for UpperTheory.Gal.Seam.crystalline_periods_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:25:06.873847+00:00
-- url     : https://prove2.me/submissions/d05eb5d7-a9fb-4f04-8ff9-ee97b7aa3b71

import Definitions.hex_7e.hex_5d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_SemistableModelSemistable
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmDOne
import Definitions.hex_f1.hex_ec.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_Bridge
import Definitions.hex_ad.hex_fe.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AinfMapSurjective
import Definitions.hex_ce.hex_bf.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_CrystallineTowers_CrystallinePeriodsOfSmooth
import Theorems.hex_cb.hex_f1.Thm_UpperTheory_Gal_Seam_isAdmP_of_isAdm
import Theorems.hex_21.hex_2d.Thm_UpperTheory_Gal_Seam_isAdmD_of_isAdmP
import Theorems.hex_aa.hex_76.Thm_UpperTheory_Lit_Cmp_locTied6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Formalism Formalism.BasicNotions DeRhamPotentiallySemistable.DRPst CrystallineSemistableComparison
open scoped Formalism.Per
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Seam
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace UpperTheory.Gal.Seam
theorem _root_.solution (h : SmoothModelCrystalline) : CrystallinePeriodMatrices := fun l _ P AI T K _ M hM hs n a b =>
  (UpperTheory.Lit.Cmp.locTied6 l P AI ⟨T⟩).elim fun FreeQuotientRank => isAdmD_of_isAdmP T (isAdmP_of_isAdm FreeQuotientRank (h l K M hM hs n a b))
end UpperTheory.Gal.Seam
