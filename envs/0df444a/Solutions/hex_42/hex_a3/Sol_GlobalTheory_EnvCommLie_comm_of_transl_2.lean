-- Prove2me | solution 2 for GlobalTheory.EnvCommLie.comm_of_transl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:40:12.069278+00:00
-- url     : https://prove2.me/submissions/fb9393c8-f1f4-46ef-8ad0-bbe5c5b5497c

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Theorems.hex_26.hex_3a.Thm_GlobalTheory_EnvCommLie_expMap_zero
import Theorems.hex_4e.hex_a6.Thm_GlobalTheory_EnvCommLie_sm_transl
import Theorems.hex_43.hex_36.Thm_GlobalTheory_EnvCommLie_jointSm_transl
import Theorems.hex_cf.hex_13.Thm_GlobalTheory_EnvCommLie_hasDerivAt_transl
import Theorems.hex_73.hex_c1.Thm_GlobalTheory_EnvCommLie_goodOp_of_mem
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_89.hex_a6.Thm_Formalism_IndefR_Lift_IsAdjOf_unique
import Theorems.hex_20.hex_f5.Thm_Formalism_IndefR_Lift_IsBu_unique
import Theorems.hex_f3.hex_37.Thm_Formalism_IndefR_Lift_IsIo_unique
import Theorems.hex_67.hex_a5.Thm_Formalism_IndefR_Lift_IsKap_unique
import Theorems.hex_2c.hex_cd.Thm_Formalism_IndefR_Lift_IsLamP_unique
import Theorems.hex_f3.hex_0f.Thm_Formalism_IndefR_Lift_IsThetaP_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_Dec_IsFdegG_unique
import Theorems.hex_cf.hex_0b.Thm_GlobalTheory_Dec_IsOpOf_unique
import Theorems.hex_d2.hex_90.Thm_GlobalTheory_Grow_IsQuotIntL1_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_fe.hex_08.Thm_GlobalTheory_Orb_IsCharFn_unique
import Theorems.hex_8b.hex_6c.Thm_GlobalTheory_Orb_IsQuotMeasure_unique
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_RestrMeas_IsHaarProd_unique
import Theorems.hex_4a.hex_99.Thm_GlobalTheory_SmoothForms_Bracket_exp_unitary
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_SmoothForms_DerLinear_exp_unitary
import Theorems.hex_25.hex_59.Thm_GlobalTheory_SmoothForms_SecondKind_exp_unitary
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ContDiff Topology TensorProduct
open GlobalTheory GlobalTheory.EnvCommLie
open GlobalTheory.SmoothForms
variable {𝔸 L G : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup L]
  [NormedSpace ℝ L] [Group G] {σ : 𝔸 →ₗ[ℝ] 𝔸} {j : L →ₗ[ℝ] 𝔸} {s : 𝔸 → G}
namespace GlobalTheory.EnvCommLie
theorem _root_.solution (H : IsLieData σ j s) (hl : HasLog σ j) (X : L) {A : Module.End ℂ (smSub (expMap j s))}
    (hA : A ∈ Algebra.adjoin ℂ (Set.range (derOp H hl)))
    (htr : ∀ (t : ℝ) (φ : smSub (expMap j s)) (h : (fun x => φ.1 (x * expMap j s (t • X))) ∈ smSub (expMap j s)),
      (A ⟨_, h⟩).1 = fun x => (A φ).1 (x * expMap j s (t • X))) :
    derOp H hl X * A = A * derOp H hl X := by
  have hG : GoodOp σ j s A := goodOp_of_mem H hl hA
  refine LinearMap.ext fun φ => Subtype.ext (funext fun g => ?_)
  have mem : ∀ (ψ : smSub (expMap j s)) (t : ℝ), (fun x => ψ.1 (x * expMap j s (t • X))) ∈ smSub (expMap j s) :=
    fun ψ t => sm_transl H hl ψ.2 (DerLinear.exp_unitary H (t • X))
  let Ψ : ℝ → smSub (expMap j s) := fun t => ⟨_, mem φ t⟩
  let Ψ' : ℝ → smSub (expMap j s) := fun t => ⟨_, mem (derOp H hl X φ) t⟩
  have hd : ∀ t x, HasDerivAt (fun t => (Ψ t).1 x) ((Ψ' t).1 x) t := fun t x => hasDerivAt_transl H φ.2 X t x
  obtain ⟨-, -, h3⟩ := hG Ψ Ψ' (jointSm_transl H hl φ.2 X) (jointSm_transl H hl (derOp H hl X φ).2 X) hd
  have h4 := h3 0 g
  have e0 : Ψ' 0 = derOp H hl X φ := Subtype.ext (funext fun x => by
    change (derOp H hl X φ).1 (x * expMap j s ((0 : ℝ) • X)) = _
    rw [zero_smul, expMap_zero H, mul_one])
  rw [e0] at h4
  have h5 : (fun t => (A (Ψ t)).1 g) = fun t => (A φ).1 (g * expMap j s (t • X)) :=
    funext fun t => congrFun (htr t φ (mem φ t)) g
  rw [h5] at h4
  have h6 : HasDerivAt (fun t : ℝ => (A φ).1 (g * expMap j s (t • X))) ((derOp H hl X (A φ)).1 g) 0 :=
    (Sm.differentiableAt (A φ).2 g X).hasDerivAt
  exact h6.unique h4
end GlobalTheory.EnvCommLie
