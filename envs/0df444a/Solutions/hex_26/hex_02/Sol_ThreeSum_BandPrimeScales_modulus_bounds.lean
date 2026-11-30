-- Prove2me | solution 1 for ThreeSum.BandPrimeScales.modulus_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:27:01.994216+00:00
-- url     : https://prove2.me/submissions/969f9312-e56e-4920-9a76-b590116fbecf

import Definitions.hex_45.hex_76.Def_Submission_ThreeSum_LightBandPrimeConstruction
import Definitions.hex_e8.hex_c0.Def_Submission_ThreeSum_BandRawAScore
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_5a.hex_f0.Def_Submission_ThreeSum_BandPrimeScales
import Theorems.hex_b9.hex_db.Thm_ThreeSum_BandPrimeChoice_modulus_bounds
import Theorems.hex_61.hex_ee.Thm_ThreeSum_LightBandPrimeConstruction_modulus_bounds
import Theorems.hex_e2.hex_ad.Thm_ThreeSum_LightPrimeChain_modulus_bounds
import Theorems.hex_8a.hex_42.Thm_ThreeSum_PrimeChain_modulus_bounds
import Theorems.hex_35.hex_51.Thm_ThreeSum_Scales_primeWindow_ge_two


set_option autoImplicit false
open ThreeSum ThreeSum.BandPrimeScales
open BandCandidateRows Scales BandScales CostLedger
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
namespace ThreeSum.BandPrimeScales
theorem _root_.solution (n nA nB nC : ℕ) (A B C : ℕ → ℤ) (rs : List Record) :
    primeWindow n^primeDepth radix n ≤ modulus n nA nB nC A B C rs ∧
      modulus n nA nB nC A B C rs ≤ (4*primeWindow n)^primeDepth radix n :=
  LightBandPrimeConstruction.modulus_bounds A B C rs _ (by have := primeWindow_ge_two n; omega)
end ThreeSum.BandPrimeScales
