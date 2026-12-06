-- Prove2me | solution 1 for GlobalTheory.EnvCommLie.comm_of_transl
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:33:08.65303+00:00
-- url     : https://prove2.me/submissions/e21cdea0-9a4b-47df-90ab-a624d39af45d

import Mathlib
import Definitions.hex_5d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvRepAllEnvIncl
import Definitions.hex_8a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RightDerivativeAlongLieSmoothAndLinear
import Definitions.hex_8b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EnvelopingActionCommutesTranslation
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Theorems.hex_26.hex_3a.Thm_GlobalTheory_EnvCommLie_expMap_zero
import Theorems.hex_73.hex_c1.Thm_GlobalTheory_EnvCommLie_goodOp_of_mem
import Theorems.hex_cf.hex_13.Thm_GlobalTheory_EnvCommLie_hasDerivAt_transl
import Theorems.hex_43.hex_36.Thm_GlobalTheory_EnvCommLie_jointSm_transl
import Theorems.hex_4e.hex_a6.Thm_GlobalTheory_EnvCommLie_sm_transl
import Theorems.hex_9a.hex_e5.Thm_GlobalTheory_SmoothForms_DerLinear_exp_unitary
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
theorem solution (H : IsLieData σ j s) (hl : HasLog σ j) (X : L) {A : Module.End ℂ (smSub (expMap j s))}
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
