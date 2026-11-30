-- Prove2me | solution 1 for Auto.aux_packedCMLM_sharp_endpoint_sq_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:26:10.378763+00:00
-- url     : https://prove2.me/submissions/fe1061f7-6bdb-400b-8480-4ac19bd7d1a5

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic
public import Theorems.hex_4e.hex_92.Thm_Auto_aux_packed_endpoint_schwartz_sq_bound
public import Theorems.hex_8e.hex_11.Thm_Auto_aux_schwartz_sq_bound


set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution
    {n J : ℕ} (hn : 2 ≤ n) (hJ : 0 < J)
    (t : Fin (J + 1) → ℝ) (htpos : ∀ j, 0 < t j)
    (p : Fin n → ENNReal) [∀ i, Fact (1 ≤ p i)]
    (hp_top : ∀ i, p i ≠ ∞)
    (π : Equiv.Perm (Fin n))
    (hp : p = fun i ↦ mainEndpointExponent n (π i))
    (B : ContinuousMultilinearMap ℂ
      (fun i ↦ Lp ℂ (p i) (volume : Measure (rteRealVector n)))
      (Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
        (volume : Measure (rteRealVector n)))))
    (hpacked : ∀ f : Fin n → SchwartzMap (rteRealVector n) ℂ,
      eLpNorm ((B (fun i ↦ (f i).toLp (p i) volume) :
        Lp ℂ 2 ((Measure.count : Measure (Fin J)).prod
          (volume : Measure (rteRealVector n)))) : Fin J × rteRealVector n → ℂ) 2
          ((Measure.count : Measure (Fin J)).prod volume) ^ 2 =
        complexEndpointEnergy J t unitIntervalKernel (fun i x ↦ f i x))
    (hreal : ∀ g : Fin n → SchwartzMap (rteRealVector n) ℝ,
      endpointEnergy J t unitIntervalKernel (fun i x ↦ g i x) ≤
        ENNReal.ofReal ((2 : ℝ) ^ 666) * ENNReal.ofReal (jumpGrowth n J) *
          ∏ i, eLpNorm (g i) (mainEndpointExponent n (π i)) volume ^ 2) :
    ∀ g : (i : Fin n) → Lp ℂ (p i) (volume : Measure (rteRealVector n)),
      ‖B g‖ ^ 2 ≤
        (C_interpolated_real_variable_estimate n * jumpGrowth n J) *
          ∏ i, ‖g i‖ ^ 2 := by
  subst p
  apply Auto.aux_schwartz_sq_bound
    (fun i ↦ mainEndpointExponent n (π i)) hp_top B
    (C_interpolated_real_variable_estimate n * jumpGrowth n J)
  intro f
  exact aux_packed_endpoint_schwartz_sq_bound hn hJ t htpos π B hpacked hreal f
end Auto
