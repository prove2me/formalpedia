-- Prove2me | solution 1 for UpperTheory.Lit.Drps.Kum.epsPow_epsPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:22:14.180486+00:00
-- url     : https://prove2.me/submissions/7715613c-f649-40bd-9eaa-3860b00f644b

import Definitions.hex_07.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LocalPrimeGaloisActionPeriodT
import Definitions.hex_74.hex_ee.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_MaximalIdealEqSpanT
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_1a.hex_d1.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_TiltedDrinfeld_CoeUntiltIterateLFlat
import Theorems.hex_05.hex_b0.Thm_UpperTheory_Lit_Drps_Kum_pow_mod_of_pow_eq_one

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
theorem _root_.solution {a : ℤ_[l]} (ha : epsPow untilt_epsilon a = epsT AI) (c : ℤ_[l]) :
    epsPow (untilt_epsT AI) c = epsPow untilt_epsilon (a * c) := by
  refine tilt_ext_untilt fun n => ?_
  have e1 : PreTilt.untilt (φi^[n] (epsT AI)) =
      PreTilt.untilt (φi^[n] (ε₀)) ^ (PadicInt.toZModPow n a).val := by
    rw [← ha]; exact untilt_iterate_epsPow _ a n
  haveI : NeZero (l ^ n) := ⟨pow_ne_zero _ (Fact.out : l.Prime).ne_zero⟩
  have e2 : (PadicInt.toZModPow n (a * c)).val = (PadicInt.toZModPow n a).val * (PadicInt.toZModPow n c).val % (l ^ n) := by
    rw [map_mul, ZMod.val_mul]
  have L := untilt_iterate_epsPow (untilt_epsT AI) c n
  have R := untilt_iterate_epsPow (untilt_epsilon (p := l)) (a * c) n
  rw [L, R, e1, ← pow_mul, e2, pow_mod_of_pow_eq_one (untilt_iterate_pow_eq_one (untilt_epsilon (p := l)) n)]
end UpperTheory.Lit.Drps.Kum
