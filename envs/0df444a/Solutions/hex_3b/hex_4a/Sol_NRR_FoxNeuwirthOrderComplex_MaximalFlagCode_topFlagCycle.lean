-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.MaximalFlagCode.topFlagCycle
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:00:35.235947+00:00
-- url     : https://prove2.me/submissions/dbb80e1e-8b6c-4b21-b9d3-77f9e20f452b

import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_e1.hex_ba.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagSourceCancellation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_4e.hex_dd.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagEncodingStepTwo
import Theorems.hex_11.hex_81.Thm_NRR_FoxNeuwirthOrderComplex_MaximalFlagCode_topFlagCycle_of_completeEncoding


set_option autoImplicit true
open NRR
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
open TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
theorem _root_.solution :
    ∀ {p : Nat} (hp : Nat.Prime p), TopFlagSubdivision.boundary hp = 0 :=
  topFlagCycle_of_completeEncoding completeEncoding
end NRR.FoxNeuwirthOrderComplex.MaximalFlagCode
