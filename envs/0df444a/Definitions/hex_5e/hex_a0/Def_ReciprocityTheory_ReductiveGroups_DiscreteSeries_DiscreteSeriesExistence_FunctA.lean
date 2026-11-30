-- Prove2me | Definitions.hex_5e.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FunctA
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T15:54:00.308697+00:00
-- url     : https://prove2.me/theorems/5ea0cff6-3eca-5ead-8985-831ccceb07a8
-- title:
--   Funct A
-- statement:
--   Definitions and structural lemmas for Funct A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/FunctA.lean

import Definitions.hex_61.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DatumEmbeddingMemHlam
import Definitions.hex_f2.hex_e5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_ClosGenStable
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
import Theorems.hex_28.hex_70.Thm_ReciprocityTheory_ChartRestriction_DS_CompactHaarProbability_cont_op
import Theorems.hex_2b.hex_57.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_smul
import Theorems.hex_bd.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_S7_continuous_toM
import Theorems.hex_20.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_rreg_isURepOn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open CompactHaarProbability
variable {n : ℕ}
section Schur
variable {ε : Fin n → Bool} {Λ : Fin n → ℝ}
theorem fct_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : S7.KG ε → E}
    (hf : Continuous f) : Integrable f (S7.muK ε) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end Schur
section Theta
variable {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
  {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
theorem fct_toMK_mem (k : S7.KG ε) : S7.toMK k ∈ UJset ε := k.1.2
theorem fct_cont_toMK : Continuous fun k : S7.KG ε => S7.toMK k :=
  (S7.continuous_toM ε).comp continuous_subtype_val
theorem fct_cont_R (r : L2 ε) : Continuous fun k : S7.KG ε => rreg ε (S7.toMK k) r :=
  ((rreg_isURepOn ε).2.2 r).comp_continuous fct_cont_toMK fct_toMK_mem
def fctTheta (T : S7.KType ε (lowK ε lam)) (r : L2 ε) (e p : T.V) : L2 ε :=
  ∫ k, ⟪T.op k e, p⟫_ℂ • rreg ε (S7.toMK k) r ∂(S7.muK ε)
theorem fct_cont_integrand (r : L2 ε) (e p : T.V) :
    Continuous fun k : S7.KG ε => ⟪T.op k e, p⟫_ℂ • rreg ε (S7.toMK k) r :=
  by
    have h1 : Continuous fun k : S7.KG ε => ⟪T.op k e, p⟫_ℂ :=
      ((cont_op T).clm_apply continuous_const).inner continuous_const
    exact h1.smul (fct_cont_R r)
theorem fct_theta_add (r : L2 ε) (e p q : T.V) :
    fctTheta T r e (p + q) = fctTheta T r e p + fctTheta T r e q := by
  unfold fctTheta
  rw [← integral_add (fct_integrable (fct_cont_integrand r e p)) (fct_integrable (fct_cont_integrand r e q))]
  congr 1
  funext k
  rw [inner_add_right, add_smul]
theorem fct_theta_smul (r : L2 ε) (e : T.V) (c : ℂ) (p : T.V) :
    fctTheta T r e (c • p) = c • fctTheta T r e p := by
  unfold fctTheta
  rw [← integral_smul]
  congr 1
  funext k
  rw [inner_smul_right, mul_smul]
def fctThetaLin (T : S7.KType ε (lowK ε lam)) (r : L2 ε) (e : T.V) : T.V →ₗ[ℂ] L2 ε where
  toFun := fctTheta T r e
  map_add' := fct_theta_add r e
  map_smul' := fct_theta_smul r e
end Theta
end ReciprocityTheory.ChartRestriction.DS


