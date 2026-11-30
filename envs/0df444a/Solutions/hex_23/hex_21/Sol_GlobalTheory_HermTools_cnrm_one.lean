-- Prove2me | solution 1 for GlobalTheory.HermTools.cnrm_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:30.052065+00:00
-- url     : https://prove2.me/submissions/fb363a47-e9fc-4376-a72b-1076655dd18b

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermTools
open ReciprocityTheory.GeometryOfNumbersTheory Matrix NumberField
open scoped ComplexOrder ComplexConjugate
variable {K E : Type*} [Field K] [Field E] {V V' : Type*} [AddCommGroup V] [Module K V]
variable (h : HermFam K V) (σ : K →+* ℂ) {ι : Type*} [Fintype ι]
namespace GlobalTheory.HermTools
theorem _root_.solution (x : V) : cnrm h σ (fun _ : Unit => 1) (fun _ => x) = h.nrm σ x := by
  simp [cnrm, csq, HermFam.nrm]
end GlobalTheory.HermTools
