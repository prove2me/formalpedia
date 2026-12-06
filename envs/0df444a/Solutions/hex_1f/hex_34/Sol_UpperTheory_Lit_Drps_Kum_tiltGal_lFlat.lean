-- Prove2me | solution 1 for UpperTheory.Lit.Drps.Kum.tiltGal_lFlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:21:26.248863+00:00
-- url     : https://prove2.me/submissions/9b6c6ae6-e0c5-4b2d-b7f9-1c8c205d27e8

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat
import Theorems.hex_3f.hex_e1.Thm_UpperTheory_Lit_Drps_Kum_coe_untilt_iterate_lFlat
import Theorems.hex_18.hex_7d.Thm_UpperTheory_Lit_Drps_Kum_iterate_mul
import Theorems.hex_fd.hex_e4.Thm_UpperTheory_Lit_Drps_Kum_coe_untilt_mul
import Theorems.hex_53.hex_c5.Thm_UpperTheory_Lit_Drps_Kum_coe_untilt_iterate_epsT
import Theorems.hex_58.hex_3d.Thm_GroundTheory_PAdicHodge_coe_untilt_iterate_tiltGal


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
namespace UpperTheory.Lit.Drps.Kum
theorem _root_.solution (g : Formalism.BasicNotions.Loc.GQ l) :
    tiltGal (Formalism.Per6.toBot g) (lFlat l) = lFlat l * epsPow (untilt_epsT AI) (GlobalTheory.Pst.kummer P g) := by
  refine tilt_ext_untilt fun n => Subtype.ext ?_
  show ((PreTilt.untilt (φi^[n] (tiltGal (Formalism.Per6.toBot g) (lFlat l))) : 𝒪) : ℂ_[l]) =
    ((PreTilt.untilt (φi^[n] (lFlat l * epsPow (untilt_epsT AI) (GlobalTheory.Pst.kummer P g))) : 𝒪) : ℂ_[l])
  rw [coe_untilt_iterate_tiltGal, coe_untilt_iterate_lFlat, iterate_mul, coe_untilt_mul, coe_untilt_iterate_lFlat,
    untilt_iterate_epsPow, SubmonoidClass.coe_pow, coe_untilt_iterate_epsT, gal_smul_coe]
  show (((g (GlobalTheory.Pst.lRoot l n) : PadicAlgCl l)) : ℂ_[l]) = _
  rw [GlobalTheory.Pst.isKummer_kummer P g n, mul_comm]
  push_cast [coe_pow']
  rfl
end UpperTheory.Lit.Drps.Kum
