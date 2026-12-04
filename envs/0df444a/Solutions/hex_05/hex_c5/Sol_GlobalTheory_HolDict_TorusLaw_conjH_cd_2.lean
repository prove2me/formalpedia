-- Prove2me | solution 2 for GlobalTheory.HolDict.TorusLaw.conjH_cd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:18:04.338669+00:00
-- url     : https://prove2.me/submissions/6666a033-55e0-4671-b9c9-b3c303b18046

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Theorems.hex_8b.hex_1c.Thm_GlobalTheory_HolDict_TorusLaw_units_of_orth
import Theorems.hex_70.hex_95.Thm_GlobalTheory_HolDict_TorusLaw_cd_adj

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
namespace GlobalTheory.HolDict.TorusLaw
theorem _root_.solution {H x : Mt n} {q : ℕ} (h : OrthFr H q x) (v : Fin n → ℂ) :
    conjH H (cd x v) = -cd x (star v) := by
  have hH : IsUnit H.det := (units_of_orth h).2
  unfold conjH
  rw [Matrix.mul_assoc, cd_adj h, ← Matrix.mul_assoc, nonsing_inv_mul H hH, Matrix.one_mul]
end GlobalTheory.HolDict.TorusLaw
