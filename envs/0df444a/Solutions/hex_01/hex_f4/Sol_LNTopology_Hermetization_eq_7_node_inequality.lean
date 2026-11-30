-- Prove2me | solution 1 for LNTopology.Hermetization.eq_7_node_inequality
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:31:49.114692+00:00
-- url     : https://prove2.me/submissions/0802323d-5b28-4973-936d-1d1a778fea38

import Definitions.hex_28.hex_94.Def_LNTopology_Hermetization_IsLN
import Definitions.hex_8d.hex_f7.Def_LNTopology_Hermetization_CostAxioms
import Definitions.hex_3d.hex_5b.Def_LNTopology_Hermetization_degIn
import Definitions.hex_14.hex_5d.Def_LNTopology_Hermetization_sIn
import Definitions.hex_35.hex_48.Def_LNTopology_Hermetization_SIn__3548ff
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open LNTopology.Hermetization Finset

theorem solution {V : Type*} (c g : ℝ → ℝ) (lam : V → V → ℝ) (hLN : IsLN lam)
    (hc : CostAxioms c g) (U : Finset V) (i : V) (hdeg : 0 < degIn lam U i)
    (hcond : 2 * c (SIn lam U i) ≤ g (degIn lam U i) * c (sIn lam U i)) :
    c (∑ j ∈ U, lam i j) < (1 / 2) * ∑ j ∈ U, c (lam i j) := by
  classical
  let E := U.filter (fun j => lam i j ≠ 0)
  let d := degIn lam U i
  let lo := sIn lam U i
  let hi := SIn lam U i
  have cardE : E.card = d := rfl
  have posd : (0 : ℝ) < d := Nat.cast_pos.mpr hdeg
  have Epos : 0 < E.card := by rwa [cardE]
  obtain ⟨j₀, hj₀⟩ := card_pos.mp Epos
  have h₀ := mem_filter.mp hj₀
  letI : Nonempty {j : V // j ∈ U ∧ lam i j ≠ 0} := ⟨⟨j₀,h₀⟩⟩
  have lower : 0 ≤ lo := le_ciInf (fun j => abs_nonneg (lam i j.val))
  have above (j : V) (hj : j ∈ U) : |lam i j| ≤ hi :=
    le_ciSup (f := fun w : {w : V // w ∈ U} => |lam i w|)
      (Set.finite_range _).bddAbove ⟨j,hj⟩
  have below (j : V) (hj : j ∈ E) : lo ≤ |lam i j| := by
    apply ciInf_le (f := fun w : {w : V // w ∈ U ∧ lam i w ≠ 0} => |lam i w|)
      (show BddBelow _ from ⟨0, by rintro _ ⟨w,rfl⟩; exact abs_nonneg _⟩) ⟨j,mem_filter.mp hj⟩
  have poshi : 0 < hi := lt_of_lt_of_le (abs_pos.mpr h₀.2) (above j₀ h₀.1)
  have mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : c x ≤ c y := by
    rcases hxy.eq_or_lt with eq | lt
    · rw [eq]
    · exact (hc.mono y x hx lt).le
  have costabs (x : ℝ) : c |x| = c x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,hc.symm]
  have restrictSum (F : V → ℝ) (zero : ∀ j ∈ U, lam i j = 0 → F j = 0) :
      ∑ j ∈ E, F j = ∑ j ∈ U, F j := by
    apply sum_subset (filter_subset _ _)
    intro j hj he
    apply zero j hj
    by_contra hn
    exact he (mem_filter.mpr ⟨hj,hn⟩)
  have mass : |∑ j ∈ U, lam i j| ≤ d * hi := by
    rw [← restrictSum (lam i) (fun _ _ h => h)]
    calc
      _ ≤ ∑ j ∈ E, |lam i j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ E, hi := sum_le_sum (fun j hj => above j (mem_filter.mp hj).1)
      _ = _ := by simp [cardE]
  have totalcost : (d : ℝ) * c lo ≤ ∑ j ∈ U, c (lam i j) := by
    rw [← restrictSum (fun j => c (lam i j)) (fun _ _ h => h ▸ hc.zero)]
    calc
      _ = ∑ _j ∈ E, c lo := by simp [cardE]
      _ ≤ ∑ j ∈ E, c (lam i j) := by
        apply sum_le_sum
        intro j hj
        simpa only [costabs] using mono lower (below j hj)
  have strict := hc.subadd_plus d hdeg hi poshi
  have cmulpos : 0 < c ((d : ℝ) * hi) := hc.zero ▸ hc.mono _ 0 le_rfl (mul_pos posd poshi)
  have chipos : 0 < c hi := hc.zero ▸ hc.mono _ 0 le_rfl poshi
  have gpos : 0 < g d := by
    by_contra! hg
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonneg_of_nonpos posd.le hg) chipos.le)) (cmulpos.trans strict)
  have rb : (d : ℝ) / g d * c hi ≤ d * c lo / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ gpos]
    have hlocal : 2 * c hi ≤ g d * c lo := hcond
    linarith only [mul_le_mul_of_nonneg_left hlocal posd.le]
  calc
    c (∑ j ∈ U, lam i j) = c |∑ j ∈ U, lam i j| := (costabs _).symm
    _ ≤ c ((d : ℝ) * hi) := mono (abs_nonneg _) mass
    _ < (d : ℝ) / g d * c hi := strict
    _ ≤ d * c lo / 2 := rb
    _ ≤ (1/2) * ∑ j ∈ U, c (lam i j) := by linarith only [totalcost]
