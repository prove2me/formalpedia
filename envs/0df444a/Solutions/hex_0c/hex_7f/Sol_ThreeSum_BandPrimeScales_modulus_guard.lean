-- Prove2me | solution 1 for ThreeSum.BandPrimeScales.modulus_guard
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:31:31.84343+00:00
-- url     : https://prove2.me/submissions/edaac521-d282-484e-90bb-7d9a184f69bb

import Definitions.hex_45.hex_76.Def_Submission_ThreeSum_LightBandPrimeConstruction
import Definitions.hex_e8.hex_c0.Def_Submission_ThreeSum_BandRawAScore
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_5a.hex_f0.Def_Submission_ThreeSum_BandPrimeScales
import Theorems.hex_26.hex_02.Thm_ThreeSum_BandPrimeScales_modulus_bounds
import Theorems.hex_b9.hex_db.Thm_ThreeSum_BandPrimeChoice_modulus_bounds
import Theorems.hex_61.hex_ee.Thm_ThreeSum_LightBandPrimeConstruction_modulus_bounds
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightPrimeChain_modulus_bounds
import Theorems.hex_8a.hex_42.Thm_ThreeSum_PrimeChain_modulus_bounds
import Theorems.hex_74.hex_5e.Thm_ThreeSum_Scales_primeDepth_upper


set_option autoImplicit false
open ThreeSum ThreeSum.BandPrimeScales
open BandCandidateRows Scales BandScales CostLedger
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
namespace ThreeSum.BandPrimeScales
theorem _root_.solution {n nA nB nC : ℕ} (A B C : ℕ → ℤ) (rs : List Record)
    (hR : 4 ≤ radix n) : 4*modulus n nA nB nC A B C rs ≤ radix n :=
  (Nat.mul_le_mul_left 4 (modulus_bounds n nA nB nC A B C rs).2).trans
    (primeDepth_upper radix hR)
end ThreeSum.BandPrimeScales
