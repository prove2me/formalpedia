-- Prove2me | solution 1 for RefractedLevy2010.Bridges.hyperExponentialResidueExpansion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:48:02.739185+00:00
-- url     : https://prove2.me/submissions/f9de6b9e-2af3-4a04-a1e4-f3b9681cd11c

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_79.hex_9a.Thm_RefractedLevy2010_Bridges_hyperExponentialReducedRoots
import Theorems.hex_18.hex_e3.Thm_RefractedLevy2010_Bridges_hyperExponentialRootSimple
import Theorems.hex_91.hex_49.Thm_RefractedLevy2010_Bridges_positiveRationalRootsToResidues

open Filter Set RefractedLevy2010
open scoped BigOperators Topology
noncomputable section

theorem solution {n : ℕ} (c l q : ℝ) (A α : Fin (n+1) → ℝ)
    (hc : 0 < c) (hl : 0 < l) (hq : 0 < q)
    (hA : ∀ i, 0 < A i) (hα : ∀ i, 0 < α i) (hsum : ∑ i,A i=1)
    (θ : Fin (n+2) → ℝ) (hθ : Function.Injective θ)
    (hRoot : ∀ i, (∀ j, θ i ≠ -α j) ∧ hyperExponent c l A α (θ i)=q) :
    let ψ := hyperExponent c l A α
    ∀ t, (∀ j,t ≠ -α j) → (∀ i,t ≠ θ i) →
    (ψ t-q)⁻¹=∑ i,(deriv ψ (θ i))⁻¹/(t-θ i) := by
  intro ψ
  let a : Fin (n+2) → ℝ := Fin.cases 0 (fun j => -α j)
  let B : Fin (n+2) → ℝ := Fin.cases q (fun j => l*A j)
  have hForm (t : ℝ) (ht : ∀ j,t ≠ a j) : ψ t-q=t*(c-∑ j,B j/(t-a j)) := by
    have H := (Bridges.hyperExponentialReducedRoots c l q A α hA hl hq hsum t
      (ht 0) (fun j => ht j.succ)).1
    rw [Fin.sum_univ_succ]
    simp only [a,B,Fin.cases_zero,Fin.cases_succ,sub_zero,sub_neg_eq_add]
    have hC : (∑ i : Fin (n+1),l*A i/(t+α i)) = l*∑ i,A i/(α i+t) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [add_comm t,← mul_div_assoc]
    rw [hC]
    convert H using 1 <;> ring
  have hDiff (t : ℝ) (ht : ∀ j,t ≠ -α j) : DifferentiableAt ℝ ψ t := by
    have hpd (j : Fin (n+1)) : α j+t ≠ 0 := by
      intro h
      exact ht j (by linarith)
    change DifferentiableAt ℝ (fun z => c*z-l+l*∑ j,A j*α j/(α j+z)) t
    apply DifferentiableAt.add (by fun_prop)
    apply DifferentiableAt.const_mul
    apply DifferentiableAt.fun_sum
    intro j hj
    exact DifferentiableAt.fun_div (by fun_prop) (by fun_prop) (hpd j)
  have hRoots (i : Fin (n+2)) :
      (∀ j,θ i ≠ a j) ∧ ψ (θ i)=q ∧ DifferentiableAt ℝ ψ (θ i) := by
    obtain ⟨ha,hq'⟩ := hRoot i
    have h0 := (Bridges.hyperExponentialRootSimple c l q A α hA hα hl hq hsum
      (θ i) ha hq').1
    exact ⟨Fin.cases h0 ha,hq',hDiff _ ha⟩
  have hNz (t : ℝ) (h0 : t ≠ 0) (ha : ∀ j,t ≠ -α j) (hθ' : ∀ i,t ≠ θ i) :=
    Bridges.positiveRationalRootsToResidues a B θ hθ 0 rfl c q hc.ne' ψ
      hForm hRoots t (Fin.cases h0 ha) hθ'
  intro t ht htθ
  by_cases ht0 : t=0
  · subst t
    have hψ0 : ψ 0 = 0 := by
      change hyperExponent c l A α 0 = 0
      simp only [hyperExponent,mul_zero,zero_sub,add_zero]
      have hA' (i : Fin (n+1)) : A i*α i/α i=A i := mul_div_cancel_right₀ _ (hα i).ne'
      simp_rw [hA',hsum,mul_one,neg_add_cancel]
    have Hc : ContinuousAt (fun t => (ψ t-q)⁻¹) 0 :=
      ((hDiff 0 ht).continuousAt.sub continuousAt_const).inv₀ (by
        change ψ 0-q≠0
        rw [hψ0,zero_sub]; exact neg_ne_zero.mpr hq.ne')
    have Hd : ContinuousAt (fun t => ∑ i,(deriv ψ (θ i))⁻¹/(t-θ i)) 0 := by
      apply tendsto_finsetSum
      intro i hi
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr (htθ i))
    have he : (fun t => (ψ t-q)⁻¹) =ᶠ[𝓝[>] (0:ℝ)]
        (fun t => ∑ i,(deriv ψ (θ i))⁻¹/(t-θ i)) := by
      have hp : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := eventually_mem_nhdsWithin
      have hpoles : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ j,t ≠ -α j :=
        (eventually_all.mpr (fun j => eventually_ne_nhds (ht j))).filter_mono nhdsWithin_le_nhds
      have Hroots : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ i,t ≠ θ i :=
        (eventually_all.mpr (fun i => eventually_ne_nhds (htθ i))).filter_mono nhdsWithin_le_nhds
      filter_upwards [hp,hpoles,Hroots] with t hh hp hr
      exact hNz t hh.ne' hp hr
    exact tendsto_nhds_unique ((Hc.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
      (Hd.tendsto.mono_left nhdsWithin_le_nhds)
  · exact hNz t ht0 ht htθ
