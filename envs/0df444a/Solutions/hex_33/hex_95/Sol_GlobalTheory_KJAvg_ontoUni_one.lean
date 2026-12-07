-- Prove2me | solution 1 for GlobalTheory.KJAvg.ontoUni_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:12:31.017065+00:00
-- url     : https://prove2.me/submissions/fb9fba4c-e14d-4c6e-9284-99d7e4c394c7

import Mathlib
import Definitions.hex_43.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EvalAtOneExtremalMul
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FockSubstitutionIdentitiesStatement
import Definitions.hex_13.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HoweSpanFamiliesOfPlacesStatement
import Definitions.hex_18.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MvZOneEqMapUnivSubst
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms Formalism.L2.Ker GlobalTheory.KJInf MeasureTheory
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KJAvg
variable {ι : Type} [Fintype ι] {a : ℕ} {K : Type} [Group K] [TopologicalSpace K]
  {r : K → ι → Matrix (Fin a) (Fin a) ℂ}
namespace GlobalTheory.KJAvg
theorem _root_.solution (hr : OntoUni r) (τ : ι) : r 1 τ = 1 := by
  have hm : r 1 τ * r 1 τ = r 1 τ := by rw [← hr.mul, one_mul]
  have hu : star (r 1 τ) * r 1 τ = 1 := (Matrix.mem_unitaryGroup_iff'.mp (hr.uni 1 τ))
  calc r 1 τ = (star (r 1 τ) * r 1 τ) * r 1 τ := by rw [hu, one_mul]
    _ = star (r 1 τ) * (r 1 τ * r 1 τ) := by rw [mul_assoc]
    _ = 1 := by rw [hm, hu]
end GlobalTheory.KJAvg
