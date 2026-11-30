-- Prove2me | solution 1 for ThreeSum.BandPrimeScales.physicalMass_eq_score
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:49:22.698608+00:00
-- url     : https://prove2.me/submissions/161581ae-9115-4ac9-8348-734bd366cc37

import Definitions.hex_45.hex_76.Def_Submission_ThreeSum_LightBandPrimeConstruction
import Definitions.hex_e8.hex_c0.Def_Submission_ThreeSum_BandRawAScore
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_5a.hex_f0.Def_Submission_ThreeSum_BandPrimeScales
import Theorems.hex_d9.hex_36.Thm_ThreeSum_BandRawA_all_weightedFalseCount


set_option autoImplicit false
open ThreeSum ThreeSum.BandPrimeScales
open BandCandidateRows Scales BandScales CostLedger
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
namespace ThreeSum.BandPrimeScales
theorem _root_.solution (n q nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) :
    physicalMass n q nA nB nC A B C rs=score n q nA nB nC A B C rs :=
  BandRawA.all_weightedFalseCount _ _ _ _ _ _ _ _ _ _ _
end ThreeSum.BandPrimeScales
