-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_D
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T23:32:14.134083+00:00
-- url     : https://prove2.me/submissions/cd73a77d-d7ad-49cc-8c5b-f52da827858f

import Definitions.hex_9d.hex_36.Def_MetricMinTest_Bstar
import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_33.hex_5d.Def_MetricMinTest_Supplement_IsBallCover
import Definitions.hex_e4.hex_fa.Def_MetricMinTest_Supplement_ballCoverCost
import Definitions.hex_94.hex_cf.Def_MetricMinTest_certWorkload
import Definitions.hex_04.hex_d1.Def_MetricMinTest_dm
import Definitions.hex_bc.hex_1c.Def_MetricMinTest_infoWorkload
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Sort
import Mathlib.Data.Real.ENatENNReal
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact
import Theorems.hex_3b.hex_11.Thm_MetricMinTest_Supplement_theorem_D_3
import Theorems.hex_5b.hex_c0.Thm_MetricMinTest_theorem_4_2

namespace CoverSteps
noncomputable def increments (a : ℝ) : List ℝ → List (ℝ × ℝ)
  | [] => []
  | b :: bs => (b,b-a) :: increments b bs
noncomputable def covered (t : ℝ) : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => (if q.1 ≤ t then q.2 else 0) + covered t qs
noncomputable def cost : List (ℝ × ℝ) → ℝ
  | [] => 0
  | q :: qs => q.2 / q.1 + cost qs

theorem increments_nonneg (a : ℝ) (l : List ℝ) (hs : l.Pairwise (· < ·))
    (ha : ∀ b ∈ l, a ≤ b) :
    ∀ q ∈ increments a l, 0 ≤ q.2 := by
  induction l generalizing a with
  | nil => simp [increments]
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    intro q hq
    simp only [increments, List.mem_cons] at hq
    rcases hq with rfl | hq
    · exact sub_nonneg.mpr (ha b (by simp))
    · exact ih b hs.2 (fun t ht => (hs.1 t ht).le) q hq

theorem covered_before (a t : ℝ) (l : List ℝ) (ht : ∀ b ∈ l, t < b) :
    covered t (increments a l) = 0 := by
  induction l generalizing a with
  | nil => rfl
  | cons b bs ih =>
    have hbt : ¬ b ≤ t := not_le_of_gt (ht b (by simp))
    simp [increments, covered, hbt, ih b (fun c hc => ht c (by simp [hc]))]

theorem covered_exact (a t : ℝ) (l : List ℝ) (hs : l.Pairwise (· < ·))
    (ht : t ∈ l) : covered t (increments a l) = t-a := by
  induction l generalizing a with
  | nil => simp at ht
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    rcases List.mem_cons.mp ht with rfl | ht
    · simp [increments, covered, covered_before t t bs (hs.1)]
    · have hbt := (hs.1 t ht).le
      simp only [increments, covered, hbt, if_true, ih b hs.2 ht]
      ring

theorem cost_tail (a G : ℝ) (l : List ℝ) (ha : 0 < a) (haG : a ≤ G)
    (hs : l.Pairwise (· < ·)) (hab : ∀ b ∈ l, a ≤ b)
    (hG : ∀ b ∈ l, b ≤ G) :
    cost (increments a l) ≤ Real.log G - Real.log a := by
  induction l generalizing a with
  | nil =>
    simp only [increments, cost]
    exact sub_nonneg.mpr (Real.log_le_log ha haG)
  | cons b bs ih =>
    rw [List.pairwise_cons] at hs
    have hbp : 0 < b := ha.trans_le (hab b (by simp))
    have hbG := hG b (by simp)
    have htail := ih b hbp hbG hs.2 (fun c hc => (hs.1 c hc).le)
      (fun c hc => hG c (by simp [hc]))
    have hstep := Real.log_le_sub_one_of_pos (div_pos ha hbp)
    rw [Real.log_div ha.ne' hbp.ne'] at hstep
    simp only [increments, cost, sub_div, div_self hbp.ne']
    linarith

theorem cost_first (b G : ℝ) (bs : List ℝ) (hb : 0 < b)
    (hs : (b :: bs).Pairwise (· < ·)) (hG : ∀ c ∈ b :: bs, c ≤ G) :
    cost (increments 0 (b :: bs)) ≤ 1 + Real.log G - Real.log b := by
  rw [List.pairwise_cons] at hs
  have hh := cost_tail b G bs hb (hG b (by simp)) hs.2 (fun c hc => (hs.1 c hc).le)
    (fun c hc => hG c (by simp [hc]))
  simp only [increments, cost, sub_zero, div_self hb.ne']
  linarith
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

theorem eval_covered (t : ℝ) (l : List (ℝ × ℝ)) :
    eval (fun a => if a ≤ t then 1 else 0) l = covered t l := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [eval, covered, ih]
    split <;> simp_all

theorem eval_cost (l : List (ℝ × ℝ)) :
    eval (fun a => a⁻¹) l = cost l := by
  induction l with
  | nil => rfl
  | cons q qs ih => simp [eval, cost, ih, div_eq_mul_inv]

theorem increment_mem {a : ℝ} {l : List ℝ} {q : ℝ × ℝ}
    (h : q ∈ increments a l) : q.1 ∈ l := by
  induction l generalizing a with
  | nil => simp [increments] at h
  | cons b bs ih =>
    simp only [increments, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact List.mem_cons_of_mem _ (ih h)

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

open scoped BigOperators
namespace CoverSteps
theorem one_center_offset {ι : Type} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {b G : ℝ} (hb : 0 < b) (hG : ∀ i, a i ≤ G) (hsrc : ∃ i, b ≤ a i) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, a i < b → v i = 0) ∧
    (∀ i, b ≤ a i → ∑ k, v k * (if a k ≤ a i then 1 else 0) = a i - b) ∧
    ∑ k, v k * (a k)⁻¹ ≤ Real.log G - Real.log b := by
  classical
  let S := (Finset.univ.filter (fun i => b ≤ a i)).image a
  let l := S.sort (· ≤ ·)
  have hl (x : ℝ) : x ∈ l ↔ ∃ i, b ≤ a i ∧ a i = x := by simp [l,S]
  have hls : l.Pairwise (· < ·) := (Finset.sortedLT_sort S).pairwise
  let choose (x : ℝ) : ι := if h : x ∈ l then Classical.choose ((hl x).1 h)
    else Classical.choose hsrc
  have hc {x : ℝ} (h : x ∈ l) : b ≤ a (choose x) ∧ a (choose x) = x := by
    dsimp [choose]
    rw [dif_pos h]
    exact Classical.choose_spec ((hl x).1 h)
  let L := increments b l
  have h0 : ∀ q ∈ L, 0 ≤ q.2 :=
    increments_nonneg b l hls (fun x hx => by
      obtain ⟨i,hi,rfl⟩ := (hl x).1 hx
      exact hi)
  have hk (q : ℝ × ℝ) (hq : q ∈ L) := hc (increment_mem hq)
  refine ⟨aggregate choose L, fun i => eval_nonneg L h0 (fun q hq => by split <;> norm_num),
    ?_,?_,?_⟩
  · intro i hi
    have E : aggregate choose L i = eval (fun _ => 0) L := by
      apply eval_congr
      intro q hq
      have hh := (hk q hq).1
      have H : choose q.1 ≠ i := fun e => (not_le_of_gt hi) (e ▸ hh)
      simp [H]
    rw [E]
    generalize L = ll
    induction ll with
    | nil => rfl
    | cons q qs ih => simp [eval, ih]
  · intro i hi
    rw [sum_aggregate]
    calc
      _ = eval (fun x => if x ≤ a i then 1 else 0) L := by
        apply eval_congr
        intro q hq
        simp [(hk q hq).2]
      _ = a i - b := by
        rw [eval_covered]
        simpa [L] using covered_exact b (a i) l hls ((hl (a i)).2 ⟨i,hi,rfl⟩)
  · rw [sum_aggregate]
    calc
      _ = cost L := by
        rw [← eval_cost]
        apply eval_congr
        intro q hq
        simp [(hk q hq).2]
      _ ≤ Real.log G - Real.log b := by
        obtain ⟨i,hi⟩ := hsrc
        exact cost_tail b G l hb (hi.trans (hG i)) hls
          (fun x hx => by obtain ⟨k,hk,rfl⟩ := (hl x).1 hx; exact hk)
          (fun x hx => by obtain ⟨k,_,rfl⟩ := (hl x).1 hx; exact hG k)
end CoverSteps

open scoped BigOperators
namespace MetricMinTest.Supplement
theorem log_conversion_offset {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ ε : ℝ} (hγ : 0 < γ) (hε : 0 < ε) (hε1 : ε < 1) :
    certWorkload d γ ≤
      ((1-ε)⁻¹ * Real.log (γ^2 * infoWorkload d γ / ε)) * infoWorkload d γ := by
  classical
  let H := infoWorkload d γ
  let G := γ^2
  obtain ⟨w, hw, hs, hf⟩ := info_attains d γ hγ hd
  have hG : 0 < G := by dsimp [G]; positivity
  have hsq (j i : ι) : gap d γ j i ≤ G := gap_le_gamma_sq hd hγ.le j i
  have Ho : 1 ≤ G*H := by
    calc
      1 ≤ ∑ j, w j*gap d γ j (Classical.arbitrary ι) := hf _
      _ ≤ ∑ j, w j*G := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hsq j _) (hw j)
      _ = G*H := by rw [← Finset.sum_mul,hs,mul_comm]
  have hHp : 0 < H := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hG.le h
    linarith
  let b := ε/H
  let L := (1-ε)⁻¹
  have hb : 0 < b := div_pos hε hHp
  have hbG : b ≤ G := (div_le_iff₀ hHp).2 (hε1.le.trans Ho)
  have hbH : b*H = ε := by dsimp [b]; field_simp [hHp.ne']
  have hL : 0 ≤ L := inv_nonneg.mpr (sub_nonneg.mpr hε1.le)
  have expand (i : ι) :
      1 ≤ ∑ j, if b ≤ gap d γ j i then L*w j*(gap d γ j i-b) else 0 := by
    let r (j : ι) := if b ≤ gap d γ j i then w j*(gap d γ j i-b) else 0
    have Hs : ∑ j,w j*gap d γ j i ≤ ∑ j, (r j+w j*b) := by
      apply Finset.sum_le_sum
      intro j _
      unfold r
      split
      · ring_nf; rfl
      · simp only [zero_add]
        exact mul_le_mul_of_nonneg_left (le_of_not_ge (by assumption)) (hw j)
    rw [Finset.sum_add_distrib,←Finset.sum_mul,hs,mul_comm H b,hbH] at Hs
    have hs' : 1-ε ≤ ∑ j,r j := by linarith [hf i]
    have K := mul_le_mul_of_nonneg_left hs' hL
    have E : L*(1-ε)=1 := inv_mul_cancel₀ (sub_pos.mpr hε1).ne'
    rw [E,Finset.mul_sum] at K
    refine K.trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro j _
    unfold r
    split <;> simp_all [mul_assoc]
  have diag (j : ι) : gap d γ j j = G := by simp [gap,G,hd.1,hγ.le]
  choose v hv hv0 hvc hcost using fun j : ι =>
    CoverSteps.one_center_offset (gap d γ j) hb (hsq j) ⟨j,by rw [diag]; exact hbG⟩
  let y (p : ι × ι) := L*w p.1*v p.1 p.2
  have gap_cost (j k : ι) (h : d j k < γ) :
      gap d γ j k = (γ-d j k)^2 := by simp [gap, (sub_pos.mpr h).le]
  have zero_out (j k : ι) (h : ¬ d j k < γ) : v j k = 0 := by
    apply hv0
    simpa [gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))] using hb
  have visible (i j k : ι) (hk : d j k < γ) :
      d i j ≤ d j k ↔ gap d γ j k ≤ gap d γ j i := by
    rw [gap_cost j k hk]
    by_cases hi : d j i < γ
    · rw [gap_cost j i hi, hd.2.1 i j]
      constructor
      · intro hh
        exact pow_le_pow_left₀ (sub_pos.mpr hk).le (by linarith) _
      · intro hh
        by_contra! h
        have K := pow_lt_pow_left₀ (show γ - d j i < γ - d j k by linarith)
          (sub_pos.mpr hi).le (by decide : 2 ≠ 0)
        exact (not_lt_of_ge hh) K
    · simp [gap,max_eq_right (sub_nonpos.mpr (le_of_not_gt hi))]
      constructor
      · intro hh
        rw [hd.2.1 i j] at hh
        exact (hi (hh.trans_lt hk)).elim
      · intro hh
        have pp : 0 < (γ - d j k)^2 := pow_pos (sub_pos.mpr hk) _
        exact ((sub_pos.mpr hk).ne' hh).elim
  have cover (i : ι) : 1 ≤ ∑ p ∈ Finset.univ.filter (fun p : ι × ι =>
        d p.1 p.2 < γ ∧ d i p.1 ≤ d p.1 p.2), y p := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    have eq (j : ι) : (∑ k, if d j k < γ ∧ d i j ≤ d j k then y (j,k) else 0) =
        L*w j*(∑ k, v j k * (if gap d γ j k ≤ gap d γ j i then 1 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : d j k < γ
      · by_cases hi : d i j ≤ d j k <;> simp [y,hk,hi, ←visible i j k hk]
      · simp [y,hk,zero_out j k hk]
    simp_rw [eq]
    refine (expand i).trans ?_
    apply Finset.sum_le_sum
    intro j _
    by_cases hi : b ≤ gap d γ j i
    · rw [if_pos hi,hvc j i hi]
    · rw [if_neg hi]
      exact mul_nonneg (mul_nonneg hL (hw j)) (Finset.sum_nonneg (fun k _ =>
        mul_nonneg (hv j k) (by split <;> norm_num)))
  have eqcost :
      (∑ p ∈ Finset.univ.filter (fun p : ι × ι => d p.1 p.2 < γ),
        y p * ((γ-d p.1 p.2)^2)⁻¹) =
      ∑ j, (L*w j) * ∑ k, v j k*(gap d γ j k)⁻¹ := by
    rw [Finset.sum_filter,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : d j k < γ
    · simp [hk,y,gap_cost j k hk,mul_assoc]
    · simp [hk,zero_out j k hk]
  calc
    certWorkload d γ ≤ _ := cert_le_candidate y (fun p => mul_nonneg (mul_nonneg hL (hw p.1)) (hv p.1 p.2)) cover
    _ = _ := eqcost
    _ ≤ ∑ j, L*w j*(Real.log G-Real.log b) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcost j) (mul_nonneg hL (hw j))
    _ = ((1-ε)⁻¹*Real.log (γ^2*infoWorkload d γ/ε))*infoWorkload d γ := by
      rw [show (∑ j, L*w j*(Real.log G-Real.log b)) =
        L*(∑ j,w j)*(Real.log G-Real.log b) by rw [← Finset.sum_mul, ← Finset.mul_sum],hs]
      rw [show γ^2*infoWorkload d γ/ε = G*H/ε from rfl,
        Real.log_div (mul_pos hG hHp).ne' hε.ne', Real.log_mul hG.ne' hHp.ne']
      simp only [b, Real.log_div hε.ne' hHp.ne']
      dsimp [L]
      ring
end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
theorem log_conversion_no_additive_two {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    certWorkload d γ ≤ (2 * Real.log (2 * γ^2 * infoWorkload d γ)) * infoWorkload d γ := by
  have B := log_conversion_offset d hd hγ (show (0:ℝ) < 1 / 2 by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  rw [show (1-1/2:ℝ)⁻¹=2 by norm_num,
    show γ^2*infoWorkload d γ/(1/2) = 2*γ^2*infoWorkload d γ by ring] at B
  exact B

end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
theorem log_conversion_implies_registered {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    certWorkload d γ ≤
      (2 + 2 * Real.log (2 * γ^2 * infoWorkload d γ)) * infoWorkload d γ := by
  obtain ⟨w, hw, hs, _⟩ := info_attains d γ hγ hd
  have H0 : 0 ≤ infoWorkload d γ := hs ▸ Finset.sum_nonneg fun j _ => hw j
  exact (log_conversion_no_additive_two d hd hγ).trans
    (mul_le_mul_of_nonneg_right (by linarith) H0)
end MetricMinTest.Supplement

open scoped BigOperators ENNReal
namespace CoverSteps
theorem randomized_to_fractional {ι κ : Type} [Fintype κ] [DecidableEq κ]
    (μ : PMF (Finset κ)) (eligible : κ → Prop) (covers : ι → κ → Prop)
    [DecidablePred eligible] [∀ i q, Decidable (covers i q)]
    (price : κ → ℝ) (hp0 : ∀ q, 0 ≤ price q) {p : ℝ} (hp : 0 < p)
    (hS : ∀ S ∈ μ.support, ∀ q ∈ S, eligible q)
    (hcover : ∀ i, ENNReal.ofReal p ≤ μ.toOuterMeasure {S | ∃ q ∈ S, covers i q}) :
    ∃ y : κ → ℝ, (∀ q, 0 ≤ y q) ∧
      (∀ i, 1 ≤ ∑ q, if eligible q ∧ covers i q then y q else 0) ∧
      ENNReal.ofReal (p * ∑ q, if eligible q then y q * price q else 0) =
        ∑' S, μ S * ENNReal.ofReal (∑ q ∈ S, price q) := by
  classical
  let m (S : Finset κ) := (μ S).toReal
  let y (q : κ) := (∑ S : Finset κ, if q ∈ S then m S else 0) / p
  have hm (S : Finset κ) : 0 ≤ m S := ENNReal.toReal_nonneg
  have hnot (S : Finset κ) (q : κ) (hq : q ∈ S) (he : ¬ eligible q) : m S = 0 := by
    have H : S ∉ μ.support := fun H => he (hS S H q hq)
    have hzero : μ S = 0 := by simpa [PMF.support] using H
    simp [m,hzero]
  have indicator_sum (i : ι) :
      p ≤ ∑ S : Finset κ, if ∃ q ∈ S, covers i q then m S else 0 := by
    have H := hcover i
    rw [PMF.toOuterMeasure_apply_fintype] at H
    have H' : (∑ S : Finset κ, ({S | ∃ q ∈ S, covers i q} : Set (Finset κ)).indicator μ S) =
        ENNReal.ofReal (∑ S : Finset κ, if ∃ q ∈ S, covers i q then m S else 0) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => by split <;> first | exact hm S | exact le_rfl)]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hh : ∃ q ∈ S, covers i q
      · simp [Set.indicator_of_mem, show S ∈ {S | ∃ q ∈ S, covers i q} from hh, hh, m, μ.apply_ne_top]
      · simp [Set.indicator_of_notMem, show S ∉ {S | ∃ q ∈ S, covers i q} from hh, hh]
    rw [H'] at H
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun S _ =>
      by split <;> first | exact hm S | exact le_rfl)).1 H
  refine ⟨y, (fun q => div_nonneg (Finset.sum_nonneg fun S _ => by split <;> first | exact hm S | exact le_rfl)
    hp.le),?_,?_⟩
  · intro i
    have C (S : Finset κ) :
        (if ∃ q ∈ S, covers i q then m S else 0) ≤
          ∑ q, if eligible q ∧ covers i q then (if q ∈ S then m S else 0) else 0 := by
      by_cases h : ∃ q ∈ S, covers i q
      · obtain ⟨q,hq,hc⟩ := h
        by_cases he : eligible q
        · rw [if_pos ⟨q,hq,hc⟩]
          have K := Finset.single_le_sum (f := fun q =>
            if eligible q ∧ covers i q then (if q ∈ S then m S else 0) else 0)
              (fun q _ => by split <;> first | (split <;> first | exact hm S | exact le_rfl) | exact le_rfl) (Finset.mem_univ q)
          simpa [he,hq,hc] using K
        · have HX : ∃ q ∈ S, covers i q := ⟨q,hq,hc⟩
          rw [if_pos HX, hnot S q hq he]
          exact Finset.sum_nonneg fun q _ => by split <;> first | (split <;> first | exact hm S | exact le_rfl) | exact le_rfl
      · rw [if_neg h]
        exact Finset.sum_nonneg fun q _ => by split <;> first | (split <;> first | exact hm S | exact le_rfl) | exact le_rfl
    have HS := (indicator_sum i).trans (Finset.sum_le_sum fun S _ => C S)
    rw [Finset.sum_comm] at HS
    have HH : (∑ q, if eligible q ∧ covers i q then y q else 0) =
        (∑ q, ∑ S : Finset κ,
          if eligible q ∧ covers i q then (if q ∈ S then m S else 0) else 0) / p := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro q _
      by_cases h : eligible q ∧ covers i q <;> simp [h,y]
    rw [HH, le_div_iff₀ hp,one_mul]
    exact HS
  · have eq' (S : Finset κ) : ∑ q, (if eligible q then (if q ∈ S then m S else 0) * price q else 0) =
        m S * ∑ q ∈ S, price q := by
      rw [Finset.mul_sum]
      have S_eq : Finset.univ.filter (fun q => q ∈ S) = S := by ext q; simp
      rw [← S_eq, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : q ∈ S
      · by_cases he : eligible q <;> simp [he,hq,hnot S q hq]
      · simp [hq]
    have HH : p * (∑ q, if eligible q then y q * price q else 0) =
        ∑ S : Finset κ, m S * (∑ q ∈ S, price q) := by
      simp_rw [← eq']
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      by_cases hq : eligible q
      · simp only [hq,if_true,y]
        field_simp [hp.ne']
        rw [Finset.sum_mul]
        congr 1
        funext S
        apply mul_comm
      · simp [hq]
    rw [HH, ENNReal.ofReal_sum_of_nonneg (fun S _ =>
      mul_nonneg (hm S) (Finset.sum_nonneg fun q _ => hp0 q)), tsum_fintype]
    apply Finset.sum_congr rfl
    intro S _
    rw [ENNReal.ofReal_mul (hm S)]
    simp [m, μ.apply_ne_top]
end CoverSteps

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

open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem randomized_design_certificate {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (γ p : ℝ) (hp : 0 < p) (μS : PMF (Finset (ι × ι)))
    (hs : ∀ S ∈ μS.support, ∀ q ∈ S, d q.1 q.2 < γ)
    (hc : ∀ i, ENNReal.ofReal p ≤ μS.toOuterMeasure {S | ∃ q ∈ S, d i q.1 ≤ d q.1 q.2}) :
    ENNReal.ofReal (p * certWorkload d γ) ≤
      ∑' S, μS S * ENNReal.ofReal (∑ q ∈ S, ((γ - d q.1 q.2) ^ 2)⁻¹) := by
  classical
  obtain ⟨y,hy,hcov,H⟩ := CoverSteps.randomized_to_fractional μS
    (fun q => d q.1 q.2 < γ) (fun i q => d i q.1 ≤ d q.1 q.2)
    (fun q => ((γ-d q.1 q.2)^2)⁻¹) (fun _ => by positivity) hp hs hc
  rw [← H, ← Finset.sum_filter]
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact cert_le_candidate y hy (fun i => by rw [Finset.sum_filter]; exact hcov i)

theorem sharp_log_calculation (m : ℕ) {γ H F : ℝ} (hγ : 0 < γ)
    (hH : H = (4:ℝ)^m/(γ^2*(1+3*(m:ℝ)/4))) (hF : F = (4:ℝ)^m/γ^2) :
    (1/16:ℝ) * ((2 + 2 * Real.log (2 * γ^2 * H)) * H) ≤ F := by
  let T : ℝ := 1+3*(m:ℝ)/4
  have ht1 : 1 ≤ T := by
    dsimp [T]
    have hn : 0 ≤ 3*(m:ℝ)/4 := by positivity
    linarith
  have ht : 0 < T := by linarith
  have hHp : 0 < H := by rw [hH]; positivity
  have e : γ^2 * H = (4:ℝ)^m / T := by
    rw [hH]
    change γ^2*((4:ℝ)^m/(γ^2*T))=(4:ℝ)^m/T
    field_simp [hγ.ne',ht.ne']
  have f : H*T=F := by
    rw [hH,hF]
    change (4:ℝ)^m/(γ^2*T)*T=(4:ℝ)^m/γ^2
    field_simp [hγ.ne',ht.ne']
  have log2 : Real.log (2:ℝ) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  have log4 : Real.log (4:ℝ) ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith
  have lg : Real.log (2*γ^2*H) ≤ 1+2*(m:ℝ) := by
    rw [mul_assoc,e]
    calc
      _ ≤ Real.log (2*(4:ℝ)^m) := by
        apply Real.log_le_log (by positivity)
        exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) ht1) (by norm_num)
      _ = Real.log 2+(m:ℝ)*Real.log 4 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      _ ≤ _ := by
        have h := add_le_add log2 (mul_le_mul_of_nonneg_left log4 (show 0 ≤ (m:ℝ) by positivity))
        linarith
  have hB : (1/16:ℝ) * (2+2*Real.log (2*γ^2*H)) ≤ T := by
    dsimp [T]
    have hn : 0 ≤ (m:ℝ) := by positivity
    linarith
  rw [← f, ← mul_assoc, mul_comm H T]
  exact mul_le_mul_of_nonneg_right hB hHp.le

theorem enat_le_floor {x : ℕ∞} {R : ℝ}
    (hR : 0 ≤ R) (h : (x : ENNReal) ≤ ENNReal.ofReal R) : x ≤ ⌊R⌋₊ := by
  have hf : (x : ENNReal) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hx : x ≠ ⊤ := ENat.toENNReal_ne_top.mp hf
  obtain ⟨n,rfl⟩ := WithTop.ne_top_iff_exists.mp hx
  change ((n : ℕ∞) : ENNReal) ≤ ENNReal.ofReal R at h
  rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast] at h
  exact WithTop.coe_le_coe.mpr ((Nat.le_floor_iff hR).2 ((ENNReal.ofReal_le_ofReal_iff hR).1 h))

end MetricMinTest.Supplement

open scoped ENNReal BigOperators
namespace MetricMinTest.Supplement
theorem budget_via_certificate {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ δ : ℝ}
    (hγ : γ ∈ Set.Ioc (0 : ℝ) (1/4)) (hδ : δ ∈ Set.Ioc (0 : ℝ) (1/4)) :
    Bstar d γ δ ≤ ENNReal.ofReal (1300 * certWorkload d γ * Real.log (1/δ)) := by
  obtain ⟨y,hy,hyc⟩ := cover_attains d hd hγ.1
  obtain ⟨T,hT,hcap,_⟩ := (theorem_D_3 d hd γ δ hγ hδ y hy).2
  rw [hyc] at hcap
  let R := 1300 * certWorkload d γ * Real.log (1/δ)
  have hc : 0 ≤ certWorkload d γ := by
    rw [← hyc]
    unfold ballCoverCost
    exact Finset.sum_nonneg fun q _ => mul_nonneg (hy.1 q) (by positivity)
  have hL : 0 ≤ Real.log (1/δ) :=
    Real.log_nonneg ((le_div_iff₀ hδ.1).2 (by linarith [hδ.2]))
  have hR : 0 ≤ R := mul_nonneg (mul_nonneg (by norm_num) hc) hL
  have hN (ξ : T.Ξ) (ω : ι → ℕ → ℝ) : T.stopTime ξ ω ≤ ⌊R⌋₊ :=
    enat_le_floor hR (hcap ξ ω)
  unfold Bstar
  refine iInf_le_of_le ⌊R⌋₊ (iInf_le_of_le ⟨T,hT,hN⟩ ?_)
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal (Nat.floor_le hR)

theorem sharp_certificate (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) (hγ : 0 < γ) :
    (1/16:ℝ) * ((2 + 2 * Real.log (2 * γ ^ 2 * infoWorkload (dm m γ) γ)) *
      infoWorkload (dm m γ) γ) ≤ certWorkload (dm m γ) γ := by
  obtain ⟨_,_,_,_,HH⟩ := theorem_4_2
  obtain ⟨_,hF,hH,_⟩ := HH m hm γ hγ
  exact sharp_log_calculation m hγ hH hF
end MetricMinTest.Supplement

open scoped ENNReal BigOperators
open MetricMinTest MetricMinTest.Supplement
theorem solution :
    ∃ C₁ c : ℝ, 0 < C₁ ∧ 0 < c ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ), IsPseudometric d →
        ∀ γ δ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → δ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
          infoWorkload d γ ≤ certWorkload d γ ∧
          certWorkload d γ ≤ (2 + 2 * Real.log (2 * γ ^ 2 * infoWorkload d γ)) * infoWorkload d γ ∧
          Bstar d γ δ ≤ ENNReal.ofReal (C₁ * certWorkload d γ * Real.log (1 / δ))) ∧
      (∀ m : ℕ, 1 ≤ m → ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) →
        c * ((2 + 2 * Real.log (2 * γ ^ 2 * infoWorkload (dm m γ) γ)) * infoWorkload (dm m γ) γ) ≤
          certWorkload (dm m γ) γ) ∧
      (∀ {ι : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι] (d : ι → ι → ℝ), IsPseudometric d →
        ∀ γ : ℝ, γ ∈ Set.Ioc (0 : ℝ) (1 / 4) → ∀ p : ℝ, p ∈ Set.Ioc (0 : ℝ) 1 →
        ∀ μS : PMF (Finset (ι × ι)),
          (∀ S ∈ μS.support, ∀ q ∈ S, d q.1 q.2 < γ) →
          (∀ i, ENNReal.ofReal p ≤ μS.toOuterMeasure {S | ∃ q ∈ S, d i q.1 ≤ d q.1 q.2}) →
          ENNReal.ofReal (p * certWorkload d γ) ≤
            ∑' S, μS S * ENNReal.ofReal (∑ q ∈ S, ((γ - d q.1 q.2) ^ 2)⁻¹)) := by
  refine ⟨1300,1/16,by norm_num,by norm_num,?_,?_,?_⟩
  · intro ι _ _ _ d hd γ δ hγ hδ
    exact ⟨information_le_certificate d hd hγ.1, log_conversion_implies_registered d hd hγ.1,
      budget_via_certificate d hd hγ hδ⟩
  · intro m hm γ hγ
    exact sharp_certificate m hm γ hγ.1
  · intro ι _ _ _ d _ γ _ p hp μS hs hc
    exact randomized_design_certificate d γ p hp.1 μS hs hc

#print axioms solution
