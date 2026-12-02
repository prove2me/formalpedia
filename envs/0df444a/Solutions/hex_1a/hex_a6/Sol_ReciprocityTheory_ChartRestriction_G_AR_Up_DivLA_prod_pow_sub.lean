-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.DivLA.prod_pow_sub
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T01:11:09.928817+00:00
-- url     : https://prove2.me/submissions/8a832b53-0074-410e-8421-b53d38e824df

import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_08.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLB
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Asymptotics Filter in
theorem aux_sum {α ι : Type*} {l : Filter α} (g : α → ℝ) (s : Finset ι) (f : ι → α → ℂ)
    (h : ∀ i ∈ s, f i =O[l] g) : (fun z => ∑ i ∈ s, f i z) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Asymptotics.isBigO_zero g l)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

open Asymptotics Filter in
theorem aux_pow_sub {α : Type*} {l : Filter α} (g : α → ℝ) (u v : α → ℂ) (e : ℕ)
    (hu : u =O[l] g) (hv : v =O[l] g) (huv : (fun z => u z - v z) =O[l] fun z => g z ^ 2) :
    (fun z => u z ^ e - v z ^ e) =O[l] fun z => g z ^ (e + 1) := by
  cases e with
  | zero =>
    have : (fun z => u z ^ 0 - v z ^ 0) = fun _ => (0:ℂ) := by funext z; simp
    rw [this]; exact Asymptotics.isBigO_zero _ _
  | succ e =>
    have hsum : (fun z => ∑ i ∈ Finset.range (e+1), u z ^ i * v z ^ (e + 1 - 1 - i)) =O[l] fun z => g z ^ e := by
      refine aux_sum _ _ _ (fun i hi => ?_)
      have hi' : i ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h1 := (hu.pow i).mul (hv.pow (e + 1 - 1 - i))
      have heq : (fun x => g x ^ i * g x ^ (e + 1 - 1 - i)) = fun x => g x ^ e := by
        funext x; rw [← pow_add]; congr 1 <;> omega
      rw [heq] at h1
      exact h1
    have h3 := hsum.mul huv
    have heq1 : (fun z => u z ^ (e+1) - v z ^ (e+1)) =
        fun z => (∑ i ∈ Finset.range (e+1), u z ^ i * v z ^ (e + 1 - 1 - i)) * (u z - v z) := by
      funext z; exact ((Commute.all (u z) (v z)).geom_sum₂_mul (e+1)).symm
    have heq2 : (fun z => g z ^ e * g z ^ 2) = fun z => g z ^ (e+1+1) := by
      funext z; rw [← pow_add]
    rw [heq1]; rw [heq2] at h3; exact h3

open Asymptotics Filter in
theorem aux_prod_bound {α ι : Type*} {l : Filter α} (g : α → ℝ) (s : Finset ι) (v : ι → α → ℂ) (e : ι → ℕ)
    (hv : ∀ i, v i =O[l] g) :
    (fun z => ∏ i ∈ s, v i z ^ e i) =O[l] fun z => g z ^ (∑ i ∈ s, e i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Asymptotics.isBigO_refl (fun _ : α => (1:ℝ)) l)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact ((hv a).pow (e a)).mul ih

open Asymptotics Filter in
theorem aux_prod_sub {α ι : Type*} {l : Filter α} (g : α → ℝ) (s : Finset ι) (u v : ι → α → ℂ) (e : ι → ℕ)
    (hu : ∀ i, u i =O[l] g) (hv : ∀ i, v i =O[l] g)
    (huv : ∀ i, (fun z => u i z - v i z) =O[l] fun z => g z ^ 2) :
    (fun z => ∏ i ∈ s, u i z ^ e i - ∏ i ∈ s, v i z ^ e i) =O[l] fun z => g z ^ (∑ i ∈ s, e i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, sub_self, Finset.sum_empty, zero_add]
    exact Asymptotics.isBigO_zero _ _
  | insert a s ha ih =>
    have h1 := ((hu a).pow (e a)).mul ih
    have h2 := (aux_pow_sub g (u a) (v a) (e a) (hu a) (hv a) (huv a)).mul (aux_prod_bound g s v e hv)
    have heq : (fun z => ∏ i ∈ insert a s, u i z ^ e i - ∏ i ∈ insert a s, v i z ^ e i) =
        fun z => u a z ^ e a * (∏ i ∈ s, u i z ^ e i - ∏ i ∈ s, v i z ^ e i) +
          (u a z ^ e a - v a z ^ e a) * ∏ i ∈ s, v i z ^ e i := by
      funext z; rw [Finset.prod_insert ha, Finset.prod_insert ha]; ring
    have e1 : (fun z => g z ^ e a * g z ^ (∑ i ∈ s, e i + 1)) = fun z => g z ^ (∑ i ∈ insert a s, e i + 1) := by
      funext z; rw [Finset.sum_insert ha, ← pow_add]; congr 1 <;> omega
    have e2 : (fun z => g z ^ (e a + 1) * g z ^ (∑ i ∈ s, e i)) = fun z => g z ^ (∑ i ∈ insert a s, e i + 1) := by
      funext z; rw [Finset.sum_insert ha, ← pow_add]; congr 1 <;> omega
    rw [heq]
    rw [e1] at h1
    rw [e2] at h2
    exact h1.add h2
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.DivLA
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter Asymptotics
noncomputable section
variable {n : ℕ}
theorem _root_.solution {ι : Type*} (s : Finset ι) (u v : ι → V n → ℂ) (e : ι → ℕ)
    (hu : ∀ i, u i =O[𝓝 0] fun z => ‖z‖) (hv : ∀ i, v i =O[𝓝 0] fun z => ‖z‖)
    (huv : ∀ i, (fun z => u i z - v i z) =O[𝓝 0] fun z => ‖z‖ ^ 2) :
    (fun z => ∏ i ∈ s, u i z ^ e i - ∏ i ∈ s, v i z ^ e i) =O[𝓝 0]
      fun z => ‖z‖ ^ (∑ i ∈ s, e i + 1)  := by
  exact aux_prod_sub (fun z : V n => ‖z‖) s u v e hu hv huv

