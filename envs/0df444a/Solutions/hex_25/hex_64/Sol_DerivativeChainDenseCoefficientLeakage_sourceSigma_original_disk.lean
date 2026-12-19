-- Prove2me | solution 1 for DerivativeChainDenseCoefficientLeakage.sourceSigma_original_disk
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-19T06:56:12.504677+00:00
-- url     : https://prove2.me/submissions/93bcbdbd-e9c2-45f4-b46a-70d239a05450

import Mathlib
import Definitions.hex_1f.hex_80.Def_DerivativeChainAnalytic_DenseCoefficientStatements
import Definitions.hex_51.hex_7e.Def_DerivativeChainContinuation_CenteredSource
import Definitions.hex_e1.hex_5d.Def_DerivativeChainContinuation_RowCovariance
import Definitions.hex_57.hex_47.Def_DerivativeChainGini_DivisorAnchorFunctional
import Definitions.hex_b9.hex_7c.Def_DerivativeChainPrivate_hermite_closed
import Theorems.hex_e6.hex_83.Thm_DerivativeChainContinuation_finite_weighted_variance
set_option autoImplicit false
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainDenseCoefficientLeakage
end DerivativeChainDenseCoefficientLeakage
namespace DerivativeChainDivisorAnchor
end DerivativeChainDivisorAnchor
namespace DerivativeChainGiniFamily
end DerivativeChainGiniFamily
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate

section
set_option autoImplicit false
open scoped BigOperators
open Polynomial DerivativeChainGiniFamily
namespace DerivativeChainDivisorAnchor
noncomputable section
attribute [local instance] Classical.propDecidable

theorem rootSum_coe (P : ℂ[X]) (f : ℂ → ℝ) : rootSum P f = ∑ i : P.roots, f (i:ℂ) := by
  symm
  change ((Finset.univ : Finset P.roots).val.map (fun i : P.roots => f (i:ℂ))).sum = _
  rw [Multiset.map_univ]
  rfl

theorem root_card (P : ℂ[X]) : Fintype.card P.roots = P.natDegree := by
  rw [Multiset.card_coe, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]

end
end DerivativeChainDivisorAnchor

end

section
set_option autoImplicit false
namespace DerivativeChainContinuation
open Polynomial

theorem centeredSource_roots (p : Polynomial ℂ) :
    (centeredSource p).roots = p.roots.map (fun z => z-rootCentroid p) := by
  simpa [centeredSource] using
    (roots_comp_C_mul_X_add_C p 1 (rootCentroid p) isUnit_one)

theorem centeredSource_natDegree (p : Polynomial ℂ) :
    (centeredSource p).natDegree = p.natDegree := by
  rw [centeredSource, natDegree_comp, natDegree_X_add_C, mul_one]

end DerivativeChainContinuation

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix DerivativeChainContinuation
namespace DerivativeChainPrefixLaws
noncomputable section

theorem finite_variance_disk {ι : Type} [Fintype ι]
    (w : ι → ℝ) (z : ι → ℂ) (hw : ∀ i,0 ≤ w i) (hs : ∑ i,w i=1)
    (u o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hm : ∑ i,(w i:ℂ)*z i=u)
    (hz : ∀ i,‖z i-o‖ ≤ R) :
    (∑ i,w i*‖z i-u‖^2) ≤ R^2-‖u-o‖^2 := by
  have hv := finite_weighted_variance w z u o hs hm
  have hb : (∑ i,w i*‖z i-o‖^2) ≤ R^2 := by
    calc
      _ ≤ ∑ i,w i*R^2 := Finset.sum_le_sum (fun i _ =>
        mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hR).2 (hz i)) (hw i))
      _ = _ := by rw [← Finset.sum_mul,hs,one_mul]
  linarith

end
end DerivativeChainPrefixLaws

end

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws DerivativeChainDivisorAnchor
namespace DerivativeChainDenseCoefficientLeakage
noncomputable section

theorem source_variance_original_slots (p : ℂ[X]) :
    rootVariance (centeredSource p)=∑ i : p.roots,(p.natDegree:ℝ)⁻¹*‖(i:ℂ)-rootCentroid p‖^2 := by
  rw [rootVariance,centeredSource_roots,centeredSource_natDegree]
  simp only [Multiset.map_map,Function.comp_def,Complex.normSq_eq_norm_sq]
  change rootSum p (fun z => ‖z-rootCentroid p‖^2)/(p.natDegree:ℝ)=_
  rw [rootSum_coe,← Finset.mul_sum]
  ring

theorem root_uniform_mass (p : ℂ[X]) (hd : 0<p.natDegree) :
    (∑ _ : p.roots,(p.natDegree:ℝ)⁻¹)=1 := by
  simp only [Finset.sum_const,Finset.card_univ,root_card,nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hd))

theorem root_uniform_mean (p : ℂ[X]) :
    (∑ i : p.roots,(↑((p.natDegree:ℝ)⁻¹):ℂ)*(i:ℂ))=rootCentroid p := by
  rw [← Finset.mul_sum,← Multiset.sum_eq_sum_coe]
  unfold rootCentroid
  push_cast
  ring

theorem source_variance_original_disk (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ z : ℂ,p.eval z=0 → ‖z-o‖ ≤ R) :
    rootVariance (centeredSource p) ≤ R^2-‖rootCentroid p-o‖^2 := by
  have H := finite_variance_disk (fun _ : p.roots => (p.natDegree:ℝ)⁻¹) (fun i => (i:ℂ))
    (fun i => by positivity) (root_uniform_mass p hd) (rootCentroid p) o R hR (root_uniform_mean p)
    (fun i => hbound i ((mem_roots hp.ne_zero).mp (Multiset.coe_mem (x:=i))))
  rwa [← source_variance_original_slots p] at H

theorem sourceSigma_original_disk (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ z : ℂ,p.eval z=0 → ‖z-o‖ ≤ R) :
    sourceSigma p ≤ Real.sqrt (R^2-‖rootCentroid p-o‖^2) :=
  Real.sqrt_le_sqrt (source_variance_original_disk p hp hd o R hR hbound)

end
end DerivativeChainDenseCoefficientLeakage

end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate DerivativeChainContinuation DerivativeChainPrefixLaws DerivativeChainDivisorAnchor
open DerivativeChainDenseCoefficientLeakage

theorem solution (p : ℂ[X]) (hp : p.Monic) (hd : 0<p.natDegree)
    (o : ℂ) (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ z : ℂ,p.eval z=0 → ‖z-o‖ ≤ R) :
    sourceSigma p ≤ Real.sqrt (R^2-‖rootCentroid p-o‖^2) := by
  exact DerivativeChainDenseCoefficientLeakage.sourceSigma_original_disk p hp hd o R hR hbound
