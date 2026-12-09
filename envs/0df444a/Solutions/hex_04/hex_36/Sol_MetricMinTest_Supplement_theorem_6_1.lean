-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T23:38:01.92269+00:00
-- url     : https://prove2.me/submissions/33f6a102-e762-4ce2-848b-ab25374ac5d1

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
import Definitions.hex_47.hex_66.Def_MetricMinTest_centerProfile
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_cf.hex_84.Def_MetricMinTest_distProfile
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Sort
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

namespace CoverSteps

end CoverSteps

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem compact_cover_minimum_rows {ι κ : Type} [Fintype ι] (a : κ → ι → ℝ)
    (w0 : ι → ℝ) (h0 : ∀ j, 0≤w0 j) (hf : ∀ i, 1≤∑ j,w0 j*a i j) :
    ∃ w : ι → ℝ, (∀ j, 0≤w j) ∧ (∀ i, 1≤∑ j,w j*a i j) ∧
      ∑ j,w j = sInf {y : ℝ | ∃ u : ι → ℝ, (∀ j, 0≤u j) ∧ (∑ j,u j)=y ∧
        ∀ i, 1≤∑ j,u j*a i j} := by
  classical
  let X := ι → ℝ
  let cost (w : X) := ∑ j,w j
  let feasible (w : X) : Prop := (∀ j, 0≤w j) ∧ ∀ i, 1≤∑ j,w j*a i j
  let F : Set X := {w | feasible w}
  let K : Set X := Icc (fun _ => 0) (fun _ => cost w0) ∩ F
  have B (w : X) (hw : ∀ j, 0≤w j) (j : ι) : w j ≤ cost w :=
    Finset.single_le_sum (fun k _ => hw k) (Finset.mem_univ j)
  have K0 : w0 ∈ K := ⟨⟨h0,B w0 h0⟩,h0,hf⟩
  have closedF : IsClosed F := by
    have E : F = (⋂ j : ι, {w : X | 0 ≤ w j}) ∩ (⋂ i : κ, {w : X | 1 ≤ ∑ j,w j*a i j}) := by
      ext w
      simp [F,feasible]
    rw [E]
    refine (isClosed_iInter fun j => isClosed_le continuous_const (continuous_apply j)).inter
      (isClosed_iInter fun i => isClosed_le continuous_const ?_)
    exact continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const
  have compactK : IsCompact K := isCompact_Icc.inter_right closedF
  have C : Continuous cost := continuous_finset_sum _ fun j _ => continuous_apply j
  obtain ⟨v,hv,hmin⟩ := compactK.exists_isMinOn ⟨w0,K0⟩ C.continuousOn
  have v0 : ∀ j, 0≤v j := hv.2.1
  have vf : ∀ i, 1≤∑ j,v j*a i j := hv.2.2
  have LB (w : X) (hw : feasible w) : cost v ≤ cost w := by
    by_cases H : cost w ≤ cost w0
    · exact hmin ⟨⟨hw.1,fun j => (B w hw.1 j).trans H⟩,hw⟩
    · exact (hmin K0).trans (le_of_not_ge H)
  let A : Set ℝ := {y | ∃ u : X, (∀ j, 0≤u j) ∧ cost u=y ∧ ∀ i, 1≤∑ j,u j*a i j}
  have vA : cost v ∈ A := ⟨v,v0,rfl,vf⟩
  have bdd : BddBelow A := ⟨cost v, by
    rintro y ⟨u,hu,rfl,hfu⟩
    exact LB u ⟨hu,hfu⟩⟩
  refine ⟨v,v0,vf,?_⟩
  change cost v = sInf A
  exact le_antisymm (le_csInf ⟨_,vA⟩ (by rintro _ ⟨u,hu,rfl,hfu⟩; exact LB u ⟨hu,hfu⟩)) (csInf_le bdd vA)


end MetricMinTest.Supplement

open scoped BigOperators
namespace CoverSteps
noncomputable def eval (f : ℝ → ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => q.2 * f q.1 + eval f qs

theorem eval_congr {f g : ℝ → ℝ} (l : List (ℝ × ℝ))
    (h : ∀ q ∈ l, f q.1 = g q.1) : eval f l = eval g l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp [eval, h q (by simp), ih (fun r hr => h r (List.mem_cons_of_mem q hr))]

theorem eval_mono (l : List (ℝ × ℝ)) {f g : ℝ → ℝ}
    (h0 : ∀ q ∈ l, 0 ≤ q.2) (h : ∀ q ∈ l, f q.1 ≤ g q.1) :
    eval f l ≤ eval g l := by
  induction l with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h q (by simp)) (h0 q (by simp)))
      (ih (fun r hr => h0 r (List.mem_cons_of_mem q hr))
        (fun r hr => h r (List.mem_cons_of_mem q hr)))

theorem eval_nonneg (l : List (ℝ × ℝ)) {f : ℝ → ℝ}
    (h0 : ∀ q ∈ l, 0 ≤ q.2) (hf : ∀ q ∈ l, 0 ≤ f q.1) : 0 ≤ eval f l := by
  induction l with
  | nil => exact le_rfl
  | cons q qs ih =>
    exact add_nonneg (mul_nonneg (h0 q (by simp)) (hf q (by simp)))
      (ih (fun r hr => h0 r (List.mem_cons_of_mem q hr))
        (fun r hr => hf r (List.mem_cons_of_mem q hr)))

noncomputable def aggregate {ι : Type} [DecidableEq ι] (choose : ℝ → ι)
    (l : List (ℝ × ℝ)) (i : ι) : ℝ := eval (fun x => if choose x = i then 1 else 0) l

theorem sum_aggregate {ι : Type} [DecidableEq ι] [Fintype ι] (choose : ℝ → ι)
    (l : List (ℝ × ℝ)) (v : ι → ℝ) :
    ∑ i, aggregate choose l i * v i = eval (v ∘ choose) l := by
  induction l with
  | nil => simp [aggregate,eval]
  | cons q qs ih =>
    simp only [aggregate,eval, add_mul,Finset.sum_add_distrib, Function.comp_apply] at *
    rw [ih]
    simp only [mul_assoc, ← Finset.mul_sum]
    congr 1
    simp [ite_mul, Finset.sum_ite_eq']

end CoverSteps

open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def gap {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (j i : ι) :=
  (max (γ - d j i) 0)^2

theorem info_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (hγ : 0 < γ) (hd : IsPseudometric d) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = infoWorkload d γ ∧
      ∀ i, 1 ≤ ∑ j, w j * gap d γ j i := by
  classical
  have H (i : ι) : 1 ≤ ∑ j, (γ^2)⁻¹ * gap d γ j i := by
    have X : (γ^2)⁻¹ * gap d γ i i = 1 := by
      simp [gap,hd.1,hγ.le,hγ.ne']
    rw [← X]
    exact Finset.single_le_sum (f := fun j => (γ^2)⁻¹ * gap d γ j i)
      (fun j _ => by unfold gap; positivity) (Finset.mem_univ _)
  have E (w : ι → ℝ) (i : ι) :
      ∑ j,w j * gap d γ j i = ∑ j, w j*(max (γ-d i j) 0)^2 := by
    simp only [gap]
    exact Finset.sum_congr rfl fun j _ => by rw [hd.2.1 j i]
  obtain ⟨w, hw, hf, he⟩ := compact_cover_minimum_rows (fun i j => gap d γ j i)
    (fun _ => (γ^2)⁻¹) (fun _ => by positivity) H
  refine ⟨w,hw,?_,hf⟩
  rw [he]
  unfold infoWorkload
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq,E]

theorem gap_le_gamma_sq {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d)
    {γ : ℝ} (hγ : 0 ≤ γ) (i j : ι) : gap d γ i j ≤ γ^2 := by
  have hn := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at hn
  unfold gap
  have H : max (γ - d i j) 0 ≤ γ := max_le (by linarith) hγ
  exact pow_le_pow_left₀ (le_max_right _ _) H _

theorem cert_cost_bddBelow {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y : ι × ι → ℝ, (∀ p, 0 ≤ y p) ∧
    (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹) = C ∧
    ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p} := by
  classical
  refine ⟨0, ?_⟩
  rintro C ⟨y,hy,rfl,_⟩
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hy p) (by positivity)

theorem cert_le_candidate {ι : Type} [Fintype ι] {d : ι → ι → ℝ} {γ : ℝ}
    (y : ι × ι → ℝ) (hy : ∀ p, 0 ≤ y p)
    (hc : ∀ i, 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
      d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p) :
    certWorkload d γ ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
      y p * ((γ - d p.1 p.2) ^ 2)⁻¹ := by
  classical
  exact csInf_le (cert_cost_bddBelow d γ) ⟨y,hy,rfl,hc⟩

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def coverCoeff {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2 then (γ - d q.1 q.2)^2 else 0
noncomputable def coverMass {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (z : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then z q * (γ - d q.1 q.2)^2 else 0
noncomputable def coverPrice {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (y : ι × ι → ℝ) (q : ι × ι) : ℝ :=
  if d q.1 q.2 < γ then y q * ((γ - d q.1 q.2)^2)⁻¹ else 0

theorem coverMass_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (z : ι × ι → ℝ) (i : ι) :
    (∑ q, z q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        coverMass d γ z q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverMass,h,h.1]
  · simp [coverCoeff,h]

theorem coverPrice_rows {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ)
    (y : ι × ι → ℝ) (i : ι) :
    (∑ q, coverPrice d γ y q * coverCoeff d γ i q) =
      ∑ q ∈ Finset.univ.filter (fun q : ι × ι => d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2),
        y q := by
  classical
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro q _
  by_cases h : d q.1 q.2 < γ ∧ d i q.1 ≤ d q.1 q.2
  · simp [coverCoeff,coverPrice,h,h.1,mul_assoc,(sub_pos.mpr h.1).ne']
  · simp [coverCoeff,h]

theorem cover_attains {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : ι × ι → ℝ, IsBallCover d γ y ∧
      ballCoverCost d γ y = certWorkload d γ := by
  classical
  let z₀ (_ : ι × ι) := (γ^2)⁻¹
  have hf (i : ι) : 1 ≤ ∑ q, z₀ q * coverCoeff d γ i q := by
    have H : z₀ (i,i) * coverCoeff d γ i (i,i) = 1 := by
      simp [coverCoeff,z₀,hd.1,hγ,hγ.ne']
    rw [← H]
    exact Finset.single_le_sum (f := fun q => z₀ q * coverCoeff d γ i q)
      (fun q _ => by unfold coverCoeff z₀; split <;> positivity) (Finset.mem_univ _)
  obtain ⟨z,hz,hf,hm⟩ := compact_cover_minimum_rows (coverCoeff d γ) z₀
    (by intro; dsimp [z₀]; positivity) hf
  let y := coverMass d γ z
  have hy : IsBallCover d γ y := by
    refine ⟨?_,?_⟩
    · intro q
      unfold y coverMass
      split
      · exact mul_nonneg (hz q) (sq_nonneg _)
      · exact le_rfl
    · intro i
      rw [← coverMass_rows d γ z i]
      exact hf i
  have zcost (u : ι × ι → ℝ) (hu : ∀ q, 0 ≤ u q) :
      ballCoverCost d γ (coverMass d γ u) ≤ ∑ q,u q := by
    unfold ballCoverCost
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum ?_
    intro q _
    by_cases h : d q.1 q.2 < γ
    · simp [coverMass,h,mul_assoc,(sub_pos.mpr h).ne']
    · simpa [h] using hu q
  let A : Set ℝ := {v | ∃ u : ι × ι → ℝ, (∀ q, 0 ≤ u q) ∧ (∑ q,u q)=v ∧
        ∀ i, 1 ≤ ∑ q,u q * coverCoeff d γ i q}
  have zA : (∑ q,z q) ∈ A := ⟨z,hz,rfl,hf⟩
  have hB : BddBelow A := by
    refine ⟨0,?_⟩
    intro x hx
    obtain ⟨u,hu,rfl,_⟩ := hx
    exact Finset.sum_nonneg fun q _ => hu q
  have FLB : ∑ q,z q ≤ certWorkload d γ := by
    unfold certWorkload
    apply le_csInf
    · exact ⟨ballCoverCost d γ y, y,hy.1,rfl,hy.2⟩
    · rintro C ⟨u,hu,rfl,hcov⟩
      change ∑ q,z q ≤ ballCoverCost d γ u
      rw [show ballCoverCost d γ u = ∑ q, coverPrice d γ u q by
        unfold ballCoverCost coverPrice; exact Finset.sum_filter _ _]
      rw [hm]
      exact csInf_le hB ⟨coverPrice d γ u, (fun q => by
        unfold coverPrice
        split
        · exact mul_nonneg (hu q) (by positivity)
        · exact le_rfl),rfl,fun i => (coverPrice_rows d γ u i).symm ▸ hcov i⟩
  exact ⟨y,hy,le_antisymm ((zcost z hz).trans FLB) (cert_le_candidate y hy.1 hy.2)⟩

theorem information_le_certificate {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    infoWorkload d γ ≤ certWorkload d γ := by
  classical
  obtain ⟨y,hy,he⟩ := cover_attains d hd hγ
  let w (j : ι) := ∑ k, coverPrice d γ y (j,k)
  have w0 (j : ι) : 0 ≤ w j := by
    apply Finset.sum_nonneg
    intro k _
    unfold coverPrice
    split
    · exact mul_nonneg (hy.1 _) (by positivity)
    · exact le_rfl
  have hcost : ∑ j,w j = certWorkload d γ := by
    rw [← he]
    unfold ballCoverCost
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  have hrows (i : ι) : 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2 := by
    have H := hy.2 i
    rw [← coverPrice_rows d γ y i, Fintype.sum_prod_type] at H
    refine H.trans ?_
    apply Finset.sum_le_sum
    intro j _
    unfold w
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left
    · unfold coverCoeff
      split
      next h =>
        refine pow_le_pow_left₀ (sub_pos.mpr h.1).le ?_ _
        exact le_trans (by linarith [h.2]) (le_max_left _ _)
      · positivity
    · unfold coverPrice
      split
      · exact mul_nonneg (hy.1 _) (by positivity)
      · exact le_rfl
  unfold infoWorkload
  refine csInf_le ⟨0,?_⟩ ⟨w,w0,hcost,hrows⟩
  rintro a ⟨x,hx,rfl,_⟩
  exact Finset.sum_nonneg fun j _ => hx j
end MetricMinTest.Supplement

open scoped BigOperators
namespace CoverSteps
noncomputable def radgap (γ r : ℝ) : ℝ := (γ-r)^2
noncomputable def firstGap (γ : ℝ) : List ℝ → ℝ
  | [] => 0
  | r :: _ => radgap γ r
noncomputable def radIncrements (γ : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | r :: rs => (r,radgap γ r - firstGap γ rs) :: radIncrements γ rs

theorem radgap_pos {γ r : ℝ} (h : r < γ) : 0 < radgap γ r :=
  pow_pos (sub_pos.mpr h) _
theorem radgap_mono {γ r s : ℝ} (hrs : r ≤ s) (h : s < γ) :
    radgap γ s ≤ radgap γ r :=
  pow_le_pow_left₀ (sub_pos.mpr h).le (sub_le_sub_left hrs γ) _

theorem radii_nonneg (γ : ℝ) (l : List ℝ) (hs : l.Pairwise (· < ·))
    (hγ : ∀ r ∈ l, r < γ) : ∀ q ∈ radIncrements γ l, 0 ≤ q.2 := by
  induction l with
  | nil => simp [radIncrements]
  | cons r rs ih =>
    rw [List.pairwise_cons] at hs
    intro q hq
    simp only [radIncrements,List.mem_cons] at hq
    rcases hq with rfl | hq
    · apply sub_nonneg.mpr
      cases rs with
      | nil => exact (radgap_pos (hγ r (by simp))).le
      | cons s ss =>
        exact radgap_mono (hs.1 s (by simp)).le (hγ s (by simp))
    · exact ih hs.2 (fun s h => hγ s (by simp [h])) q hq

theorem rad_mem {γ : ℝ} {l : List ℝ} {q : ℝ × ℝ} (h : q ∈ radIncrements γ l) :
    q.1 ∈ l := by
  induction l with
  | nil => simp [radIncrements] at h
  | cons r rs ih =>
    simp only [radIncrements,List.mem_cons] at h
    rcases h with rfl | ht
    · simp
    · exact List.mem_cons_of_mem _ (ih ht)

theorem rad_mass (γ : ℝ) (l : List ℝ) :
    eval (fun _ => 1) (radIncrements γ l) = firstGap γ l := by
  induction l with
  | nil => rfl
  | cons r rs ih => simp [radIncrements, eval, firstGap, ih]

theorem rad_visible_all {γ t : ℝ} (l : List ℝ) (h : ∀ r ∈ l, t ≤ r) :
    eval (fun r => if t ≤ r then 1 else 0) (radIncrements γ l) = firstGap γ l := by
  rw [← rad_mass]
  apply eval_congr
  intro q hq
  simp [h q.1 (rad_mem hq)]

theorem rad_visible_exact {γ t : ℝ} (l : List ℝ) (hs : l.Pairwise (· < ·))
    (ht : t ∈ l) :
    eval (fun r => if t ≤ r then 1 else 0) (radIncrements γ l) = radgap γ t := by
  induction l with
  | nil => simp at ht
  | cons r rs ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp ht with rfl | ht
    · exact rad_visible_all (t :: rs) (fun u hu => by
        rcases List.mem_cons.mp hu with rfl | hu
        · exact le_rfl
        · exact (hs.1 u hu).le)
    · have hrt : ¬ t ≤ r := not_le_of_gt (hs.1 t ht)
      simp [radIncrements,eval,hrt,ih hs.2 ht]

noncomputable def radCost (γ : ℝ) (l : List ℝ) : ℝ :=
  eval (fun r => (radgap γ r)⁻¹) (radIncrements γ l)

theorem rad_cost_step (γ r : ℝ) (l : List ℝ) (hr : r < γ) :
    radCost γ (r :: l) = (1 - firstGap γ l / radgap γ r) + radCost γ l := by
  unfold radCost
  simp only [radIncrements,eval,sub_mul,mul_inv_cancel₀ (radgap_pos hr).ne',div_eq_mul_inv]

theorem rad_cost_card (γ : ℝ) (l : List ℝ) (hγ : ∀ r ∈ l, r < γ) :
    radCost γ l ≤ (l.length : ℝ) := by
  induction l with
  | nil => simp [radCost,radIncrements,eval]
  | cons r rs ih =>
    rw [rad_cost_step γ r rs (hγ r (by simp))]
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    have H := ih fun u hu => hγ u (by simp [hu])
    have Z : 0 ≤ firstGap γ rs := by
      cases rs with
      | nil => exact le_rfl
      | cons s ss => exact sq_nonneg (γ-s)
    have K := div_nonneg Z (radgap_pos (hγ r (by simp))).le
    linarith

theorem rad_cost_log {γ R r : ℝ} (rs : List ℝ) (hR : R < γ)
    (hb : ∀ s ∈ r :: rs, s ≤ R) :
    radCost γ (r :: rs) ≤ 1 + (Real.log (radgap γ r) - Real.log (radgap γ R)) := by
  induction rs generalizing r with
  | nil =>
    have hr := (hb r (by simp)).trans_lt hR
    rw [rad_cost_step γ r [] hr]
    simp only [firstGap, zero_div, sub_zero, radCost,radIncrements,eval,add_zero]
    have H := Real.log_le_log (radgap_pos hR) (radgap_mono (hb r (by simp)) hR)
    linarith
  | cons s ss ih =>
    have hr := (hb r (by simp)).trans_lt hR
    have hS (x : ℝ) (hx : x ∈ s :: ss) : x ≤ R := hb x (List.mem_cons_of_mem r hx)
    have hsf := (hS s (by simp)).trans_lt hR
    have H := ih (r := s) hS
    have K := Real.log_le_sub_one_of_pos (div_pos (radgap_pos hsf) (radgap_pos hr))
    rw [Real.log_div (radgap_pos hsf).ne' (radgap_pos hr).ne'] at K
    rw [rad_cost_step γ r _ hr]
    change 1 - radgap γ s / radgap γ r + radCost γ (s :: ss) ≤ _
    linarith

theorem rad_cost_zip (γ : ℝ) (l : List ℝ) (hγ : ∀ r ∈ l, r < γ) :
    radCost γ l =
      let gaps := l.map (fun r => γ-r) ++ [0]
      (List.zipWith (fun a a' => 1 - a'^2/a^2) gaps gaps.tail).sum := by
  induction l with
  | nil => simp [radCost,radIncrements,eval]
  | cons r rs ih =>
    have h := hγ r (by simp)
    rw [rad_cost_step γ r rs h]
    rw [ih (fun s hs => hγ s (by simp [hs]))]
    cases rs with
    | nil => simp [firstGap,radgap]
    | cons s ss => rfl

end CoverSteps

open scoped BigOperators
open CoverSteps
namespace MetricMinTest.Supplement
noncomputable def eligibleRadii {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) (j : ι) :
    Finset ℝ := ((Finset.univ.image (fun i => d j i)).filter (· < γ))

theorem mem_eligible_radii {ι : Type} [Fintype ι] {d : ι → ι → ℝ} {γ : ℝ} {j : ι} {r : ℝ} :
    r ∈ eligibleRadii d γ j ↔ r < γ ∧ ∃ i, d j i = r := by
  simp [eligibleRadii,and_comm]

theorem center_profile_eq_rad_cost {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ : ℝ) (j : ι) :
    centerProfile d γ j = radCost γ (eligibleRadii d γ j).sort := by
  symm
  exact rad_cost_zip γ _ fun r hr => (mem_eligible_radii.1 ((Finset.mem_sort (· ≤ · : ℝ → ℝ → Prop)).1 hr)).1

theorem profile_local_cover {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) (j : ι) :
    ∃ v : ι → ℝ, (∀ k, 0 ≤ v k) ∧
      (∀ i, ∑ k, (if d j k < γ ∧ d i j ≤ d j k then v k else 0) = gap d γ j i) ∧
      (∑ k, (if d j k < γ then v k * (radgap γ (d j k))⁻¹ else 0)) = centerProfile d γ j := by
  classical
  let l := (eligibleRadii d γ j).sort
  let L := radIncrements γ l
  have hl (r : ℝ) : r ∈ l ↔ r < γ ∧ ∃ i, d j i = r :=
    (Finset.mem_sort (· ≤ · : ℝ → ℝ → Prop)).trans mem_eligible_radii
  have hs : l.Pairwise (· < ·) := (Finset.sortedLT_sort (eligibleRadii d γ j)).pairwise
  let choose (r : ℝ) : ι := if h : r ∈ l then Classical.choose ((hl r).1 h).2 else j
  have choose_eq (q : ℝ × ℝ) (hq : q ∈ L) : d j (choose q.1) = q.1 := by
    have H := rad_mem hq
    unfold choose
    rw [dif_pos H]
    exact Classical.choose_spec ((hl q.1).1 H).2
  have hL (q : ℝ × ℝ) (hq : q ∈ L) : q.1 < γ := ((hl q.1).1 (rad_mem hq)).1
  have hnon := radii_nonneg γ l hs (fun r hr => ((hl r).1 hr).1)
  let v := aggregate choose L
  refine ⟨v,fun k => eval_nonneg L hnon (fun q hq => by split <;> norm_num),?_,?_⟩
  · intro i
    have E :
        (∑ k, if d j k < γ ∧ d i j ≤ d j k then v k else 0) =
        eval (fun r => if d j i ≤ r then 1 else 0) L := by
      calc
        _ = ∑ k, v k * (if d j k < γ ∧ d i j ≤ d j k then 1 else 0) := by
          apply Finset.sum_congr rfl
          intro k _
          split <;> simp
        _ = _ := by
          rw [sum_aggregate]
          apply eval_congr
          intro q hq
          simp [choose_eq q hq,hL q hq,hd.2.1 i j]
    rw [E]
    by_cases h : d j i < γ
    · have hmem := (hl (d j i)).2 ⟨h,i,rfl⟩
      change eval (fun r => if d j i ≤ r then 1 else 0) (radIncrements γ l) = _
      rw [rad_visible_exact l hs hmem]
      simp [radgap,gap,(sub_pos.mpr h).le]
    · have H : eval (fun r => if d j i ≤ r then 1 else 0) L = eval (fun _ => 0) L := by
        apply eval_congr
        intro q hq
        have hq0 : ¬ d j i ≤ q.1 := fun hh => h (hh.trans_lt (hL q hq))
        simp [hq0]
      rw [H]
      have E0 : eval (fun _ => 0) L = 0 := by
        generalize L = T
        induction T with
        | nil => rfl
        | cons a t ih => simp [eval,ih]
      simp [E0,gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  · rw [center_profile_eq_rad_cost]
    calc
      _ = ∑ k, v k * (if d j k < γ then (radgap γ (d j k))⁻¹ else 0) := by
        apply Finset.sum_congr rfl
        intro k _
        split <;> simp
      _ = radCost γ l := by
        rw [sum_aggregate]
        apply eval_congr
        intro q hq
        simp [choose_eq q hq,hL q hq]

theorem center_profile_card_upper {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ : ℝ) (j : ι) :
    centerProfile d γ j ≤ ((eligibleRadii d γ j).card : ℝ) := by
  rw [center_profile_eq_rad_cost, ← Finset.length_sort (s := eligibleRadii d γ j) (· ≤ ·)]
  exact rad_cost_card γ _ fun r hr => (mem_eligible_radii.1 ((Finset.mem_sort (· ≤ · : ℝ → ℝ → Prop)).1 hr)).1

theorem center_profile_log_upper {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) (j : ι) :
    centerProfile d γ j ≤ 1 + 2 * Real.log (γ / (γ - sSup (↑(eligibleRadii d γ j) : Set ℝ))) := by
  let S := eligibleRadii d γ j
  let l := S.sort
  have H0 : 0 ∈ S := mem_eligible_radii.2 ⟨hγ,j,hd.1 j⟩
  let R := S.max' ⟨0,H0⟩
  have hRmem : R ∈ S := Finset.max'_mem _ _
  have hR := (mem_eligible_radii.1 hRmem).1
  have eqR : sSup (↑S : Set ℝ) = R := Finset.Nonempty.csSup_eq_max' ⟨0,H0⟩
  have hJ (r : ℝ) (hr : r ∈ S) : 0 ≤ r := by
    obtain ⟨_,i,rfl⟩ := mem_eligible_radii.1 hr
    have hb := hd.2.2 j i j
    rw [hd.1 j, hd.2.1 i j] at hb
    linarith
  rw [center_profile_eq_rad_cost, eqR]
  change radCost γ l ≤ _
  cases hl : l with
  | nil =>
    have H : 0 ∈ l := (Finset.mem_sort (· ≤ · : ℝ → ℝ → Prop)).2 H0
    simp [hl] at H
  | cons r rs =>
    have hr : r ∈ S := (Finset.mem_sort (· ≤ · : ℝ → ℝ → Prop)).1 (by change r ∈ l; simp [hl])
    have hn : 0 ≤ r := hJ r hr
    have Hr : (γ-r)^2 ≤ γ^2 := by
      refine pow_le_pow_left₀ (sub_pos.mpr (mem_eligible_radii.1 hr).1).le ?_ _
      linarith
    have HB (s : ℝ) (hs : s ∈ r :: rs) : s ≤ R :=
      Finset.le_max' _ s ((Finset.mem_sort (· ≤ · : ℝ → ℝ → Prop)).1 (show s ∈ l from hl ▸ hs))
    have L := rad_cost_log rs hR HB
    have Hb := Real.log_le_log (radgap_pos (mem_eligible_radii.1 hr).1) Hr
    unfold radgap at L Hb
    have eqL : 2*Real.log (γ/(γ-R)) = Real.log (γ^2) - Real.log ((γ-R)^2) := by
      rw [Real.log_div hγ.ne' (sub_pos.mpr hR).ne',Real.log_pow,Real.log_pow]
      norm_num
      ring
    rw [eqL]
    linarith
end MetricMinTest.Supplement

open scoped BigOperators
open CoverSteps
namespace MetricMinTest.Supplement
theorem profile_cover_to_info {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (y : ι × ι → ℝ) (hy : IsBallCover d γ y) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ i, 1 ≤ ∑ j, w j * (max (γ - d i j) 0) ^ 2) ∧
        ∑ j, w j = ballCoverCost d γ y := by
  classical
  let w (j : ι) := ∑ k, coverPrice d γ y (j,k)
  have w0 (j : ι) : 0 ≤ w j := by
    apply Finset.sum_nonneg
    intro k _
    unfold coverPrice
    split
    · exact mul_nonneg (hy.1 _) (by positivity)
    · exact le_rfl
  have hcost : ∑ j,w j = ballCoverCost d γ y := by
    unfold ballCoverCost
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    rfl
  have hrows (i : ι) : 1 ≤ ∑ j,w j*(max (γ-d i j) 0)^2 := by
    have H := hy.2 i
    rw [← coverPrice_rows d γ y i, Fintype.sum_prod_type] at H
    refine H.trans ?_
    apply Finset.sum_le_sum
    intro j _
    unfold w
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left
    · unfold coverCoeff
      split
      next h =>
        refine pow_le_pow_left₀ (sub_pos.mpr h.1).le ?_ _
        exact le_trans (by linarith [h.2]) (le_max_left _ _)
      · positivity
    · unfold coverPrice
      split
      · exact mul_nonneg (hy.1 _) (by positivity)
      · exact le_rfl
  exact ⟨w,w0,hrows,hcost⟩

theorem profile_info_to_cover {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) (w : ι → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hf : ∀ i, 1 ≤ ∑ j, w j * (max (γ - d i j) 0)^2) :
    ∃ y : ι × ι → ℝ, IsBallCover d γ y ∧
      ballCoverCost d γ y = ∑ j, w j * centerProfile d γ j := by
  classical
  choose v hv hrow hcost using fun j : ι => profile_local_cover d hd hγ j
  let y (p : ι × ι) := w p.1*v p.1 p.2
  refine ⟨y,⟨fun p => mul_nonneg (hw p.1) (hv p.1 p.2),?_⟩,?_⟩
  · intro i
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have eq (j : ι) : (∑ k, if d j k < γ ∧ d i j ≤ d j k then y (j,k) else 0) =
        w j*(max (γ-d i j) 0)^2 := by
      rw [← show gap d γ j i = (max (γ-d i j) 0)^2 by rw [gap,hd.2.1 j i],
        ← hrow j i, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      split <;> simp [y]
    simpa only [eq] using hf i
  · unfold ballCoverCost
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [← hcost j,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp [y,radgap,mul_assoc]

theorem profile_dist_comparison {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    certWorkload d γ ≤ distProfile d γ * infoWorkload d γ := by
  obtain ⟨w, hw, hs, hf⟩ := info_attains d γ hγ hd
  obtain ⟨y, hy, he⟩ := profile_info_to_cover d hd hγ w hw (fun i => by
    simpa only [gap,hd.2.1 i] using hf i)
  apply (cert_le_candidate y hy.1 hy.2).trans
  change ballCoverCost d γ y ≤ _
  rw [he,← hs,mul_comm (distProfile d γ), Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove j) (hw j)

end MetricMinTest.Supplement

open scoped BigOperators
open MetricMinTest MetricMinTest.Supplement
theorem solution {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4)) :
    infoWorkload d γ ≤ certWorkload d γ ∧
    certWorkload d γ ≤ distProfile d γ * infoWorkload d γ ∧
    (∀ y : ι × ι → ℝ, IsBallCover d γ y →
      ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∀ i, 1 ≤ ∑ j, w j * (max (γ - d i j) 0) ^ 2) ∧
        ∑ j, w j = ballCoverCost d γ y) ∧
    (∀ w : ι → ℝ, (∀ j, 0 ≤ w j) → (∀ i, 1 ≤ ∑ j, w j * (max (γ - d i j) 0) ^ 2) →
      ∃ y : ι × ι → ℝ, IsBallCover d γ y ∧ ballCoverCost d γ y = ∑ j, w j * centerProfile d γ j) ∧
    (∀ j, centerProfile d γ j ≤
      (((Finset.univ.image (fun i => d j i)).filter (· < γ)).card : ℝ)) ∧
    (∀ j, centerProfile d γ j ≤ 1 + 2 * Real.log (γ /
      (γ - sSup (((Finset.univ.image (fun i => d j i)).filter (· < γ) : Finset ℝ) : Set ℝ)))) := by
  refine ⟨information_le_certificate d hd hγ.1, profile_dist_comparison d hd hγ.1,
    fun y hy => profile_cover_to_info d hd y hy,
    fun w hw hf => profile_info_to_cover d hd hγ.1 w hw hf, ?_, ?_⟩
  · intro j
    exact center_profile_card_upper d γ j
  · intro j
    exact center_profile_log_upper d hd hγ.1 j
#print axioms solution
