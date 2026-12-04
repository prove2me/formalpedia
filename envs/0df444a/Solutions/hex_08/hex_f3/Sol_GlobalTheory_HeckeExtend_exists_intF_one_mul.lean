-- Prove2me | solution 1 for GlobalTheory.HeckeExtend.exists_intF_one_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T06:36:27.46449+00:00
-- url     : https://prove2.me/submissions/195f69df-f907-4a7e-a2bd-4fd8f14a6220

import Mathlib
import Definitions.hex_05.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntFOneMul
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_a2.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenIntegralTensorAdeleMultiples
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF GlobalTheory.HeckeExtend
noncomputable section
open GlobalTheory GlobalTheory.HeckeExtend
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.HeckeExtend
theorem _root_.solution (M : ℕ) (hM : 0 < M) {x : AF F} (hx : x ∈ intF F M) :
    ∃ s ∈ intF F 1, (M : AF F) * s = x := by
  obtain ⟨c, hc, e⟩ := hx
  have hM' : (M : F) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  refine ⟨algebraMap F (AF F) ((M : F)⁻¹) * x, ⟨c, hc, ?_⟩, ?_⟩
  · show (algebraMap F (AF F) ((M : F)⁻¹)).2 * x.2 = 1 • c
    rw [e, one_smul, nsmul_eq_mul]
    have h2 : (algebraMap F (AF F) ((M : F)⁻¹)).2 = algebraMap F (Af F) ((M : F)⁻¹) := rfl
    rw [h2, ← mul_assoc, ← map_natCast (algebraMap F (Af F)) M, ← map_mul, inv_mul_cancel₀ hM', map_one, one_mul]
  · rw [← mul_assoc, ← map_natCast (algebraMap F (AF F)) M, ← map_mul, mul_inv_cancel₀ hM', map_one, one_mul]
end GlobalTheory.HeckeExtend
