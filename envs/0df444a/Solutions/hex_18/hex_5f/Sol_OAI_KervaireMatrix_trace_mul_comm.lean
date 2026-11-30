-- Prove2me | solution 1 for OAI.KervaireMatrix.trace_mul_comm
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-18T18:23:10.877806+00:00
-- url     : https://prove2.me/submissions/257c4a4d-5060-422d-8066-4d31d096b80b

import Mathlib
import Definitions.hex_99.hex_e0.Def_Kervaire
import Definitions.hex_0f.hex_79.Def_OAI_GroupTheory_Kervaire_Reductions
import Definitions.hex_ba.hex_3e.Def_OAI_GroupTheory_Kervaire_PermutationCycles
import Definitions.hex_f1.hex_d5.Def_OAI_GroupTheory_Kervaire_Components
import Definitions.hex_ae.hex_92.Def_OAI_GroupTheory_Kervaire_Suppression
import Definitions.hex_9c.hex_f3.Def_OAI_GroupTheory_Kervaire_ComponentFibers
import Definitions.hex_37.hex_a0.Def_OAI_GroupTheory_Kervaire_StrongLimits
import Definitions.hex_a0.hex_98.Def_OAI_GroupTheory_Kervaire_SpectralMeasures
import Definitions.hex_ea.hex_34.Def_OAI_GroupTheory_Kervaire_SpectralLogarithm
import Definitions.hex_40.hex_aa.Def_OAI_GroupTheory_Kervaire_ScalarPhase
import Definitions.hex_83.hex_eb.Def_OAI_GroupTheory_Kervaire_TraceCalculus
import Definitions.hex_a5.hex_bd.Def_OAI_GroupTheory_Kervaire_SpectralApproximation
import Definitions.hex_e8.hex_5f.Def_OAI_GroupTheory_Kervaire_PhaseSubadditivity
import Definitions.hex_f8.hex_a0.Def_OAI_GroupTheory_Kervaire_PhaseNaturality
import Definitions.hex_3f.hex_e9.Def_OAI_GroupTheory_Kervaire_PhaseGrids
import Definitions.hex_89.hex_08.Def_OAI_GroupTheory_Kervaire_RegularOperators
import Definitions.hex_91.hex_da.Def_OAI_GroupTheory_Kervaire_MatrixTrace

open OAI OAI.KervaireMatrix
open Filter
open scoped Topology
open scoped CompactlySupported ComplexOrder
open MeasureTheory Filter
open scoped Topology
open Filter
open scoped Topology
open scoped ComplexOrder
open scoped lp ComplexConjugate
open KervaireRegular
variable {D A : Type*} [Group A]
variable [Fintype D]
theorem km_formula {S T : Operator D A} (hS : InCommutant S) :
    trace (S*T) = ∑ i : D, ∑ j : D, ∑' x : A,
      S (delta (j,1)) (i,x⁻¹) * T (delta (i,1)) (j,x) := by
  classical
  rw [KervaireMatrix.trace_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  set f : Space D A := T (delta (i,1))
  have hs := lp.hasSum_single (E := fun _ : D × A => ℂ) (p := 2) (by norm_num) f
  have h2 := (hs.mapL S).mapL (innerSL ℂ (delta (i,(1:A))))
  have hterm : ∀ q : D × A, (innerSL ℂ (delta (i,(1:A)))) (S (lp.single 2 q (f q))) =
      S (delta (q.1,1)) (i, q.2⁻¹) * f q := by
    rintro ⟨j, x⟩
    have hsd : lp.single 2 (j,x) (f (j,x)) = f (j,x) • delta (j,x) := by
      ext q
      simp only [lp.coeFn_smul, Pi.smul_apply, delta, lp.single_apply, Pi.single_apply]
      split_ifs <;> simp
    have hdx : delta (j,x) = (KervaireMatrix.right (D := D) x⁻¹ : Space D A ≃ₗᵢ[ℂ] Space D A) (delta (j,1)) := by
      rw [KervaireMatrix.right_delta]; simp
    have hc := congrArg (fun R : Operator D A => R (delta (j,1))) (hS x⁻¹).eq
    simp only [ContinuousLinearMap.mul_apply] at hc
    rw [hsd, map_smul, map_smul, hdx]
    change f (j,x) • inner ℂ (delta (i,(1:A))) (S ((KervaireMatrix.right (D := D) x⁻¹ : Operator D A) (delta (j,1)))) = _
    rw [hc, inner_delta_left]
    change f (j,x) * (KervaireMatrix.right (D := D) x⁻¹ (S (delta (j,1)))) (i,1) = _
    rw [KervaireMatrix.right_apply]
    simp only [one_mul]
    exact mul_comm _ _
  simp only [hterm] at h2
  change HasSum _ (inner ℂ (delta (i,(1:A))) (S f)) at h2
  rw [ContinuousLinearMap.mul_apply]
  have hsum := h2.summable
  have hfib : ∀ j : D, HasSum (fun x : A => S (delta (j,1)) (i, x⁻¹) * f (j,x))
      (∑' x : A, S (delta (j,1)) (i, x⁻¹) * f (j,x)) := fun j => (hsum.prod_factor j).hasSum
  exact (h2.prod_fiberwise hfib).unique (hasSum_fintype _)

theorem solution {S T : Operator D A} (hS : InCommutant S) (hT : InCommutant T) :
    trace (S*T) = trace (T*S) := by
  rw [km_formula hS, km_formula hT, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [← (Equiv.inv A).tsum_eq]
  refine tsum_congr (fun x => ?_)
  simp only [Equiv.inv_apply, inv_inv]
  ring
