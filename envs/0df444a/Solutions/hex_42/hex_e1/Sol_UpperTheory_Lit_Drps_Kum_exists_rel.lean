-- Prove2me | solution 1 for UpperTheory.Lit.Drps.Kum.exists_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:30:06.679574+00:00
-- url     : https://prove2.me/submissions/20dba222-63c6-47b6-9d58-523a2432628f

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat
import Theorems.hex_ad.hex_0d.Thm_UpperTheory_Lit_Drps_Kum_tiltMap_eps
import Theorems.hex_aa.hex_ca.Thm_UpperTheory_Lit_Drps_Kum_exists_lFlat_eq
import Theorems.hex_20.hex_2a.Thm_UpperTheory_Lit_Drps_Kum_exists_epsT_eq
import Theorems.hex_55.hex_cf.Thm_UpperTheory_Lit_Drps_Kum_kummer_rel
import Theorems.hex_0d.hex_e5.Thm_P2M_UpperTheory_Lit_Drps_Kum_fontaineT_congr__481241561a8c
import Theorems.hex_3a.hex_27.Thm_GroundTheory_PAdicHodge_fontaineT_epsPow
import Theorems.hex_87.hex_9b.Thm_GroundTheory_PAdicHodge_untilt_frobeniusEquiv_symm_epsilon_ne_one
import Theorems.hex_83.hex_91.Thm_PositivityTheory_LocInh_tie_t


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Drps UpperTheory.Lit.Drps.Kum
variable {l : ℕ} [Fact l.Prime]
local notation "𝒪" => normInteger ℂ_[l]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[l]) l
local notation "φi" => RingEquiv.symm (_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l)
variable {P : Formalism.BasicNotions.LocPrime l} (AI : Formalism.BasicNotions.LocAinf l P)
local notation "ε₀" => epsilon l
namespace UpperTheory.Lit.Drps.Kum
theorem _root_.solution (T : Formalism.BasicNotions.LocTied6 l P AI) : ∃ a b : ℤ_[l],
    T.eD (P.ιB P.tB) = algebraMap (Formalism.Per6.BdRp l) (Formalism.Per6.BdR l)
      (algebraMap ℚ_[l] (Formalism.Per6.BdRp l) (a : ℚ_[l]) * fontaineT (epsilon l) untilt_epsilon) ∧
    ∀ g : Formalism.BasicNotions.Loc.GQ l,
      kummerC untilt_epsilon untilt_frobeniusEquiv_symm_epsilon_ne_one (Formalism.Per6.toBot g) +
        (cycloChar ⊥ (Formalism.Per6.toBot g) : ℤ_[l]) * b = b + a * GlobalTheory.Pst.kummer P g := by
  obtain ⟨a, ha⟩ := exists_epsT_eq AI
  obtain ⟨b, hb⟩ := exists_lFlat_eq (l := l)
  refine ⟨a, b, ?_, kummer_rel AI ha hb⟩
  rw [PositivityTheory.LocInh.tie_t T, ← fontaineT_epsPow,
    fontaineT_congr' ((tiltMap_eps AI).trans ha.symm) _ (untilt_epsPow _ a)]
end UpperTheory.Lit.Drps.Kum
