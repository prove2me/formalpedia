-- Prove2me | solution 1 for PI.IwaMeasEx.AfT.crd_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:26.977532+00:00
-- url     : https://prove2.me/submissions/ae6299e5-24e3-4479-9bcb-750c65bded05

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Theorems.hex_fd.hex_dd.Thm_PI_IwaMeasEx_AfT_crd_tmul
import Theorems.hex_35.hex_97.Thm_PI_IwaMeasEx_AfT_algebraMap_mem_intAd
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)
namespace PI.IwaMeasEx.AfT
theorem _root_.solution {ι : Type} [Fintype ι] (b : Module.Basis ι I.F I.E) {D : ℕ} (hD : ∀ o : 𝓞 I.E, ∀ j : ι,
    ∃ r : 𝓞 I.F, (D : I.F) * b.repr (o : I.E) j = algebraMap (𝓞 I.F) I.F r)
    {x : AEf I} (hx : x ∈ sumsInt I) (j : ι) :
    (D : Af I.F) * crd I b j x ∈ Formalism.UG.intAd I.F := by
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨o, ⟨o', rfl⟩, a, ha, rfl⟩ := hx
    obtain ⟨r, hr⟩ := hD o' j
    rw [crd_tmul, Algebra.smul_def, ← mul_assoc, ← map_natCast (algebraMap I.F _) D, ← map_mul]
    have e : (algebraMap (𝓞 I.E) I.E o') = (o' : I.E) := rfl
    rw [e, hr]
    exact mul_mem (algebraMap_mem_intAd I r) ha
  | zero => rw [map_zero, mul_zero]; exact zero_mem _
  | add x y _ _ h h' => rw [map_add, mul_add]; exact add_mem h h'
  | neg x _ h => rw [map_neg, mul_neg]; exact neg_mem h
end PI.IwaMeasEx.AfT
