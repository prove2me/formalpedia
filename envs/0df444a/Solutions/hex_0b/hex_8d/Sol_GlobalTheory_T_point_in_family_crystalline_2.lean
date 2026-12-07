-- Prove2me | solution 2 for GlobalTheory.T.point_in_family_crystalline
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:59:06.300538+00:00
-- url     : https://prove2.me/submissions/1ba36e30-92f7-4112-ae45-7afdf3b004d9

import Mathlib
import Definitions.hex_0d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointInFamilyCrystalline
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_69.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThickLetterWordLatticeSurjectionHypotheses
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_f8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PointInFamilyCrystallineStatement
import Theorems.hex_bf.hex_81.Thm_GlobalTheory_pointInputAwayFromTypePrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.FontaineBcris → ∀ (D : D7) (X : KillingConditions.HubData D), GlobalTheory.PtCore.PtFam D X.r X.ρ → AdmissibleParameterJ.DeRhamFamilyAway D → ∀ i : D.nd.Loc, D.nd.l i ∉ TwistedPlaces.gset D → ∀ π ∈ D.nd.Zgood i, GlobalTheory.HTW.RecS.PtIn i (X.r i) (X.ρ i) π := by
  first | exact @GlobalTheory.pointInputAwayFromTypePrimes | exact GlobalTheory.pointInputAwayFromTypePrimes | (intros; apply GlobalTheory.pointInputAwayFromTypePrimes <;> assumption)
end _root_.GlobalTheory.T
