-- Prove2me | solution 1 for Formalism.L2.Col.coefficient_map_height_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:02:39.320328+00:00
-- url     : https://prove2.me/submissions/1ece2946-66c3-456f-884a-9058d4869eff

import Mathlib
import Definitions.hex_19.hex_78.Def_Formalism_LocalToGlobal_Columns_StandardDeltaIntegralCoeffs
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_e5.hex_cf.Def_Formalism_LocalToGlobal_LatticeGeometry_OperatorNormFibers_PDescentCutA
import Definitions.hex_e4.hex_bb.Def_Formalism_LocalToGlobal_Columns_CoefficientMapHeightBound
import Theorems.hex_c4.hex_54.Thm_Formalism_L2_Col_tensor_pairing_pos_def
import Theorems.hex_a2.hex_59.Thm_Formalism_L2_Col_monD_det
import Theorems.hex_43.hex_75.Thm_Formalism_L2_Col_coefficient_map_norm_bound
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_82.hex_5c.Thm_Formalism_HN_PlaceOperatorNorms_opNormAt_pos
import Theorems.hex_f6.hex_2c.Thm_Formalism_L2_Col_formH_spec
import Theorems.hex_f4.hex_57.Thm_Formalism_L2_Geo_ExtensionFiltration_opNormAt_le_of_points
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1e.hex_12.Thm_Reformulated_AutPerF_Acris_log_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module MvPolynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory Formalism.HN Formalism.L2.Forms
variable (K : Type) [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n)
variable [IsTotallyComplex K]
namespace Formalism.L2.Col
theorem _root_.solution (hS : FockSubNorm) (g : ι → GL (Fin n) K) (M : ι → Submodule (𝓞 K) (Fin n → K)) (hne : cfMap lam g ≠ 0)
    (hpos : ∀ v τ, 0 < gN K g v τ) :
    htMap (tenH K lam M).b (tenH K lam M).X (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) (cfMap lam g) ≤
      ∑ τ, (dW (lam τ) : ℝ) * ((1 / (nPl K : ℝ)) * ∑ v, Real.log (gN K g v τ)) := by
  have hX : ∀ v, IsUnit ((tenH K lam M).X v).det :=
    (formH_spec (bVV K lam) (pairK lam fun _ => 1) (tensor_pairing_pos_def K lam) (delK lam M)).1
  have hX' : ∀ v : InfinitePlace K, IsUnit ((monD lam)⁻¹).det := fun _ => Matrix.isUnit_nonsing_inv_det _ (monD_det lam)
  have hP : ∀ v, 0 < ∏ τ, gN K g v τ ^ dW (lam τ) := fun v => Finset.prod_pos fun τ _ => pow_pos (hpos v τ) _
  have h1 : ∀ v, opNormAt (tenH K lam M).b (tenH K lam M).X (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) v (cfMap lam g) ≤
      Real.sqrt (∏ τ, gN K g v τ ^ dW (lam τ)) := by
    intro v
    refine Formalism.L2.Geo.ExtensionFiltration.opNormAt_le_of_points _ _ _ _ hX _ v _ (Real.sqrt_nonneg _) fun x => ?_
    refine (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
    rw [mul_pow, Real.sq_sqrt (hP v).le]
    exact coefficient_map_norm_bound K lam hS g M v x
  have h2 : ∀ v, Real.log (opNormAt (tenH K lam M).b (tenH K lam M).X (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) v
      (cfMap lam g) ^ 2) ≤ ∑ τ, (dW (lam τ) : ℝ) * Real.log (gN K g v τ) := by
    intro v
    have h0 := Formalism.HN.PlaceOperatorNorms.opNormAt_pos (tenH K lam M).b (tenH K lam M).X (Pi.basisFun K (MonI lam))
      (fun _ => (monD lam)⁻¹) hX hX' v (cfMap lam g) hne
    have h3 : opNormAt (tenH K lam M).b (tenH K lam M).X (Pi.basisFun K (MonI lam)) (fun _ => (monD lam)⁻¹) v (cfMap lam g) ^ 2 ≤
        ∏ τ, gN K g v τ ^ dW (lam τ) := by
      rw [← Real.sq_sqrt (hP v).le]
      exact pow_le_pow_left₀ h0.le (h1 v) 2
    refine (Real.log_le_log (by positivity) h3).trans (le_of_eq ?_)
    rw [Real.log_prod (fun τ _ => (pow_pos (hpos v τ) _).ne')]
    exact Finset.sum_congr rfl fun τ _ => Real.log_pow _ _
  unfold htMap
  have hf : (0 : ℝ) ≤ 1 / (nPl K : ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => h2 v) hf).trans (le_of_eq ?_)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← Finset.mul_sum]
  ring
end Formalism.L2.Col
