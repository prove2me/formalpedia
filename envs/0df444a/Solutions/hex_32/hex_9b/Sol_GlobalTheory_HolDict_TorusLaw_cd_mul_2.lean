-- Prove2me | solution 2 for GlobalTheory.HolDict.TorusLaw.cd_mul
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-03T18:10:32.591158+00:00
-- url     : https://prove2.me/submissions/e9793f72-3c77-4861-9589-06336b8eff7d

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.TorusLaw
variable {n : ℕ}
theorem solution {x : Mt n} (hx : IsUnit x.det) (v v' : Fin n → ℂ) : cd x v * cd x v' = cd x (v * v') := by
  unfold cd
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc x⁻¹ x, Matrix.nonsing_inv_mul x hx, Matrix.one_mul, ← Matrix.mul_assoc (diagonal v),
    Matrix.diagonal_mul_diagonal]
  rfl
