-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln17.arc_gamma_lift_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:37:01.864816+00:00
-- url     : https://prove2.me/submissions/71d1b0df-c69b-40e7-8020-46ddbecf1501

import Definitions.hex_33.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsGaloisExtendingAlgHom
import Definitions.hex_6c.hex_64.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_GammaLiftAlongArc
import Definitions.hex_92.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_SectionInIdealOfLevels
import Definitions.hex_5f.hex_b5.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LetterWindowBoundedBelow
import Theorems.hex_92.hex_aa.Thm_Formalism_MainNotions_N_Ln17_arc_gamma_lift
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln17
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module TensorProduct Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.UnivF
variable (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F)
namespace Formalism.MainNotions.N.Ln17
theorem _root_.solution {CR CA CB CK : ℝ} (hU : AdmBoundsB D HW F Cm CR CA CB CK)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (hG : Good K 1 LL) (hK : CaseA K LL)
    (hFL : Formalism.MainNotions.N.FrobeniusPowerSeries.ArcFilLowCore ((HW l).W K 1 LL hG)) :
    Formalism.MainNotions.N.FrobeniusPowerSeries.ArcGamLiftCore ((HW l).W K 1 LL hG) := by
  intro hCA h5
  have hpl : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have h5' : 5 ≤ l := hpl ▸ h5
  have hFD : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  exact arc_gamma_lift _ Subtype.val_injective (hU.a12 l K LL hG hK h5').1 (hU.p9 l K 1 LL hG) hFL
    hCA h5
end Formalism.MainNotions.N.Ln17
