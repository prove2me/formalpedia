-- Prove2me | solution 2 for MazurProof.RationalPointsN25QuotientKummerThreeF81.f81KummerA25_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:55:24.372773+00:00
-- url     : https://prove2.me/submissions/ef5c6b63-0496-48cf-9202-a6187ab2f15e

import Definitions.hex_0e.hex_23.Def_N25_ExplicitF81Field
import Definitions.hex_15.hex_7a.Def_N25_ExplicitKummerThree
import Definitions.hex_0c.hex_68.Def_N25_ExplicitKummerThreeF81

open MazurProof
open MazurProof.RationalPointsN25QuotientKummerThreeF81
open MazurProof.RationalPointsN25QuotientWeilThree
open MazurProof.RationalPointsN25QuotientKummerThree
open scoped BigOperators
attribute [local instance] Fintype.decidableForallFintype
  Fintype.decidableExistsFintype
theorem solution :
    segreCoefficientA25Three f81FifthRoot25 = f81KummerA25 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
