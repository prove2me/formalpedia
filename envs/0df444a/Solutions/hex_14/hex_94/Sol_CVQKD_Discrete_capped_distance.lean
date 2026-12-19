-- Prove2me | solution 1 for CVQKD.Discrete.capped_distance
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:28:07.826002+00:00
-- url     : https://prove2.me/submissions/c3cfeb8c-5d44-44b0-b629-49c8b76e149f

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_6d.hex_f6.Def_CVQKD_Discrete_Projection_Pair
import Definitions.hex_44.hex_7a.Def_CVQKD_Discrete_Projection_Shrink
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_17.hex_94.Thm_CVQKD_Discrete_Compatible_polar
import Theorems.hex_bc.hex_c9.Thm_CVQKD_Discrete_pair_trace
import Theorems.hex_6a.hex_36.Thm_CVQKD_Discrete_shrink_cost
import Theorems.hex_0e.hex_63.Thm_CVQKD_Energy_scalar_geometricMean_bound

noncomputable section

section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
namespace CVQKD.Discrete

variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

open CVQKD.Energy

variable {x y d : X → HermitianTC H}

private theorem pair_integral (hx : Integrable x μ) (hy : Integrable y μ) (hd : Integrable d μ)
    (a b : ℝ) :
    let f := fun z => realTrace (pairForm (x z) (y z) (d z) a b)
    Integrable f μ ∧ (∫ z, f z ∂μ) =
      a*b*totalTrace μ d + a*(a-b)*totalTrace μ x + b*(b-a)*totalTrace μ y := by
  have hi : Integrable (fun z => a*b*realTrace (d z)) μ := (traceCLM.integrable_comp hd).const_mul (a*b)
  have hj : Integrable (fun z => a*(a-b)*realTrace (x z)) μ := (traceCLM.integrable_comp hx).const_mul (a*(a-b))
  have hk : Integrable (fun z => b*(b-a)*realTrace (y z)) μ := (traceCLM.integrable_comp hy).const_mul (b*(b-a))
  simp only [pair_trace,totalTrace]
  exact ⟨(hi.add hj).add hk,by
    have hm : Integrable (fun z => a*b*realTrace (d z) + a*(a-b)*realTrace (x z)) μ := hi.add hj
    rw [integral_add hm hk,integral_add hi hj]
    simp only [integral_const_mul]⟩
end CVQKD.Discrete
end

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}
open CVQKD.Energy
variable {x y d : X → HermitianTC H}

theorem solution (hx : Integrable x μ) (hy : Integrable y μ) (hd : Integrable d μ)
    (h : ∀ z, Compatible (x z) (y z) (d z))
    {δ : ℝ} (he : totalTrace μ d ≤ δ) :
    (∫ z, ‖capped μ x z - capped μ y z‖ ∂μ) ≤ 2 * Real.sqrt δ := by
  let a := shrink (totalTrace μ x)
  let b := shrink (totalTrace μ y)
  let f := fun z => realTrace (pairForm (x z) (y z) (d z) a b)
  let g := fun z => 2 * (a^2 * realTrace (x z) + b^2 * realTrace (y z))
  have hi : Integrable (fun z => a^2 * realTrace (x z)) μ := (traceCLM.integrable_comp hx).const_mul _
  have hj : Integrable (fun z => b^2 * realTrace (y z)) μ := (traceCLM.integrable_comp hy).const_mul _
  have hg : Integrable g μ := (hi.add hj).const_mul _
  have hg' : (∫ z, g z ∂μ) ≤ 4 := by
    unfold g
    rw [integral_const_mul,integral_add hi hj,integral_const_mul,integral_const_mul]
    change 2 * (a^2 * totalTrace μ x + b^2 * totalTrace μ y) ≤ 4
    dsimp only [a,b]
    linarith [shrink_mass (totalTrace μ x),shrink_mass (totalTrace μ y)]
  have hn : 0 ≤ totalTrace μ d :=
    integral_nonneg (fun z => (h z).gap.trace_nonneg)
  obtain ⟨hf,hh⟩ := pair_integral hx hy hd a b
  have hf' : (∫ z, f z ∂μ) ≤ δ := hh.le.trans ((shrink_cost hn).trans he)
  let p := fun z => ‖capped μ x z - capped μ y z‖
  have hp : Integrable p μ := ((capped_integrable hx).sub (capped_integrable hy)).norm
  have hout : 2 * (∫ z, p z ∂μ) ≤ 2 * Real.sqrt (4 * δ) := by
    apply scalar_geometricMean_bound (by norm_num) (hn.trans he)
    intro t ht
    calc
      _ = ∫ z, 2 * p z ∂μ := (integral_const_mul _ _).symm
      _ ≤ ∫ z, (t * g z + t⁻¹ * f z) ∂μ :=
        integral_mono (hp.const_mul 2) ((hg.const_mul t).add (hf.const_mul t⁻¹))
          (fun z => (h z).polar a b ht)
      _ ≤ _ := by
        rw [integral_add (hg.const_mul t) (hf.const_mul t⁻¹),
          integral_const_mul t g,integral_const_mul t⁻¹ f]
        exact add_le_add (mul_le_mul_of_nonneg_left hg' ht.le)
          (mul_le_mul_of_nonneg_left hf' (by positivity))
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show Real.sqrt 4 = 2 by norm_num] at hout
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 2)).mp hout
