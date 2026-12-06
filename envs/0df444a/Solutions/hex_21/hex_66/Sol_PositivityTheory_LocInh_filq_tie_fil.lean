-- Prove2me | solution 1 for PositivityTheory.LocInh.filq_tie_fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:15:33.615861+00:00
-- url     : https://prove2.me/submissions/3953b38d-b728-4a63-9733-dd5f72ab2940

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9d.hex_83.Thm_PositivityTheory_LocInh_fil_nat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace PositivityTheory.LocInh
theorem _root_.solution (T : LocTied6 l P AI) (K : FinExt l) (n : ℕ) {x : P.R.BdR} {y : Per6.BdRp l}
    (h : T.eD x = algebraMap (Per6.BdRp l) (Per6.BdR l) y) :
    x ∈ (P.PD K).Fil (n : ℤ) ↔ y ∈ RingHom.ker (Per6.θD l) ^ n := by
  rw [T.fil, h, fil_nat]
end PositivityTheory.LocInh
