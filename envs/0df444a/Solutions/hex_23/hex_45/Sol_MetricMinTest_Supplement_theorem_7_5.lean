-- Prove2me | solution 1 for MetricMinTest.Supplement.theorem_7_5
-- status  : ACCEPTED   (prove)
-- author  : @pets
-- created : 2026-12-08T23:47:24.094206+00:00
-- url     : https://prove2.me/submissions/901b6361-3b9a-424a-ab84-d4ef73849635

import Definitions.hex_dc.hex_a7.Def_MetricMinTest_IsPseudometric
import Definitions.hex_d2.hex_c6.Def_MetricMinTest_IsRCover
import Definitions.hex_f2.hex_9d.Def_MetricMinTest_Supplement_mixedWorkload
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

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

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
open Classical in
/-- The diagonal allocation is feasible, and any feasible allocation must
afford at least one centre. These are the workload inequalities used by the
cost calculation. -/
theorem regionWorkload_cost_conditions {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ r : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) (hη : r < γ)
    (hdiag : ∀ i, d i i = 0) (hnonneg : ∀ i j, 0 ≤ d i j) :
    0 < regionWorkload d γ Z r ∧ 1 ≤ regionWorkload d γ Z r * (γ-r)^2 ∧
      1 ≤ regionRatio d γ Z r := by
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  have hs : 0 < η^2 := by positivity
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j) = W ∧
    ∀ z ∈ Z, 1 ≤ ∑ j, w j * (max (η-d z j) 0)^2}
  let H := sInf R
  let v (j : ι) := if j ∈ Z then (η^2)⁻¹ else 0
  have hv (j) : 0 ≤ v j := by unfold v; split <;> positivity
  have hvs : ∑ j, v j = (Z.card : ℝ)*(η^2)⁻¹ := by
    unfold v
    rw [← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
  have hfeas : (Z.card : ℝ)*(η^2)⁻¹ ∈ R := by
    refine ⟨v,hv,hvs,fun z hz => ?_⟩
    have hterm : v z * (max (η-d z z) 0)^2 = 1 := by
      rw [hdiag, sub_zero, max_eq_left he.le]
      dsimp [v]
      rw [if_pos hz]
      exact inv_mul_cancel₀ hs.ne'
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => v j * (max (η-d z j) 0)^2)
      (fun j _ => mul_nonneg (hv j) (sq_nonneg _)) (Finset.mem_univ z)
  have hlo : ∀ W ∈ R, (η^2)⁻¹ ≤ W := by
    rintro W ⟨w,hw,hwW,hf⟩
    obtain ⟨z,hz⟩ := hZ
    have hsum : (∑ j, w j * (max (η-d z j) 0)^2) ≤ W*η^2 := by
      rw [← hwW, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hw j)
      have hh : max (η-d z j) 0 ≤ η := max_le (by linarith [hnonneg z j]) he.le
      exact pow_le_pow_left₀ (le_max_right _ _) hh 2
    simpa only [one_div] using (div_le_iff₀ hs).mpr ((hf z hz).trans hsum)
  have Hmin : (η^2)⁻¹ ≤ H := le_csInf ⟨_,hfeas⟩ hlo
  have Hmax : H ≤ (Z.card : ℝ)*(η^2)⁻¹ := csInf_le ⟨_,hlo⟩ hfeas
  have Hpos : 0 < H := (inv_pos.mpr hs).trans_le Hmin
  change 0 < H ∧ 1 ≤ H*η^2 ∧ 1 ≤ (Z.card : ℝ)*(η^2)⁻¹/H
  refine ⟨Hpos,(div_le_iff₀ hs).mp (by simpa only [one_div] using Hmin), (le_div_iff₀ Hpos).mpr ?_⟩
  simpa only [one_mul] using Hmax


/-- The infimum of regional screening allocations is always attained at a
nonnegative feasible vector when the gap is positive. -/
theorem regionWorkload_attained {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ r : ℝ)
    (Z : Finset ι) (hdiag : ∀ i, d i i = 0) (hη : r < γ) :
    ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j) = regionWorkload d γ Z r ∧
      ∀ z ∈ Z, 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2 := by
  classical
  let η := γ-r
  have he : 0 < η := sub_pos.mpr hη
  let A (z : Z) (j : ι) := (max (η-d z.1 j) 0)^2
  let w₀ (_ : ι) := (η^2)⁻¹
  have hw (j) : 0 ≤ w₀ j := by unfold w₀; positivity
  have hfeas (z : Z) : 1 ≤ ∑ j, w₀ j * A z j := by
    have hz : w₀ z.1 * A z z.1 = 1 := by
      unfold w₀ A
      rw [hdiag, sub_zero, max_eq_left he.le, inv_mul_cancel₀ (pow_ne_zero _ he.ne')]
    rw [← hz]
    exact Finset.single_le_sum (f := fun j => w₀ j * A z j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _)) (Finset.mem_univ _)
  obtain ⟨w,hw,hf,hm⟩ := compact_cover_minimum_rows A w₀ hw hfeas
  refine ⟨w,hw,?_,fun z hz => hf ⟨z,hz⟩⟩
  rw [hm]
  unfold regionWorkload
  congr 1
  ext W
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z hz => h ⟨z,hz⟩⟩
  · rintro ⟨v,h0,hs,h⟩
    exact ⟨v,h0,hs,fun z => h z.1 z.2⟩

theorem pseudo_nonnegative {ι : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (i j : ι) :
    0 ≤ d i j := by
  have H := hd.2.2 i j i
  rw [hd.1 i,hd.2.1 j i] at H
  linarith

theorem regionWorkload_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionWorkload d γ Z r ≤ regionWorkload d γ Z s := by
  classical
  obtain ⟨w,hw,hws,hf⟩ := regionWorkload_attained d γ s Z hd.1 hs
  unfold regionWorkload
  refine csInf_le ⟨0,?_⟩ ⟨w,hw,hws,?_⟩
  · rintro B ⟨v,hv,rfl,_⟩; exact Finset.sum_nonneg fun j _ => hv j
  · intro z hz
    refine (hf z hz).trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw j))
    refine pow_le_pow_left₀ (le_max_right _ _) ?_ _
    exact max_le_max (by linarith) le_rfl

theorem log_cost_mono {h₁ h₂ M₁ M₂ : ℝ} (h₁p : 0 < h₁) (h12 : h₁ ≤ h₂)
    (M12 : M₁ ≤ M₂) (h1M : h₁ ≤ M₁) (h2M : h₂ ≤ M₂) :
    h₁ * (1 + Real.log (M₁/h₁)) ≤ h₂ * (1 + Real.log (M₂/h₂)) := by
  have h₂p := h₁p.trans_le h12
  have M₁p := h₁p.trans_le h1M
  have M₂p := h₂p.trans_le h2M
  have P : 0 ≤ Real.log (M₂/h₂) := Real.log_nonneg ((one_le_div h₂p).2 h2M)
  calc
    _ ≤ h₁ * (1 + Real.log (M₂/h₁)) := by
      apply mul_le_mul_of_nonneg_left _ h₁p.le
      have H := Real.log_le_log (div_pos M₁p h₁p) ((div_le_div_iff_of_pos_right h₁p).2 M12)
      linarith
    _ ≤ _ := by
      have L := Real.log_le_sub_one_of_pos (div_pos h₂p h₁p)
      have I := mul_le_mul_of_nonneg_left L h₁p.le
      rw [mul_sub, mul_one, show h₁*(h₂/h₁)=h₂ by field_simp [h₁p.ne']] at I
      rw [Real.log_div h₂p.ne' h₁p.ne'] at I
      rw [Real.log_div M₂p.ne' h₂p.ne'] at P
      rw [Real.log_div M₂p.ne' h₁p.ne',Real.log_div M₂p.ne' h₂p.ne']
      have A := mul_nonneg (sub_nonneg.mpr h12) P
      nlinarith only [I,A]

theorem regionCost_ge_workload {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty) {r : ℝ} (hr : r < γ) :
    0 < regionWorkload d γ Z r ∧ regionWorkload d γ Z r ≤ regionCost d γ Z r := by
  obtain ⟨hpos, _, hρ⟩ := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  refine ⟨hpos,?_⟩
  unfold regionCost
  have H := mul_nonneg hpos.le (Real.log_nonneg hρ)
  nlinarith only [H]

theorem regionCost_radius_mono {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (Z : Finset ι) (hZ : Z.Nonempty)
    {r s : ℝ} (hrs : r ≤ s) (hs : s < γ) :
    regionCost d γ Z r ≤ regionCost d γ Z s := by
  have hr := hrs.trans_lt hs
  have hp := regionWorkload_cost_conditions d γ r Z hZ hr hd.1 (pseudo_nonnegative hd)
  have hq := regionWorkload_cost_conditions d γ s Z hZ hs hd.1 (pseudo_nonnegative hd)
  unfold regionCost regionRatio
  refine log_cost_mono hp.1 (regionWorkload_radius_mono d hd γ Z hrs hs) ?_ ?_ ?_
  · apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hpow : (γ-s)^2 ≤ (γ-r)^2 :=
      pow_le_pow_left₀ (sub_pos.mpr hs).le (sub_le_sub_left hrs γ) _
    exact (inv_le_inv₀ (pow_pos (sub_pos.mpr hr) _) (pow_pos (sub_pos.mpr hs) _)).2 hpow
  · simpa only [one_mul] using (le_div_iff₀ hp.1).1 hp.2.2
  · simpa only [one_mul] using (le_div_iff₀ hq.1).1 hq.2.2

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
abbrev RegionIndex (ι : Type) := Finset ι × (ι × ι)
def regionalEligible {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
def regionalCovers {ι : Type} (d : ι → ι → ℝ) (γ : ℝ) (i : ι) (q : RegionIndex ι) : Prop :=
  q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ z ∈ q.1, d i z ≤ d q.2.1 q.2.2

theorem regionalCost_bddBelow {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) :
    BddBelow {C : ℝ | ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = C} := by
  classical
  refine ⟨0,?_⟩
  rintro C ⟨y,hy,rfl⟩
  apply Finset.sum_nonneg
  intro q hq
  have H := (Finset.mem_filter.1 hq).2
  obtain ⟨hpos,hcost⟩ := regionCost_ge_workload d hd γ q.1 H.1 H.2
  exact mul_nonneg (hy.1 q) (hpos.le.trans hcost)

theorem mixed_le_cost {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ι → ℝ)
    (hd : IsPseudometric d) (γ : ℝ) (y : RegionIndex ι → ℝ) (hy : IsRegionalCover d γ y) :
    mixedWorkload d γ ≤ regionalCoverCost d γ y :=
  csInf_le (regionalCost_bddBelow d hd γ) ⟨y,hy,rfl⟩

theorem use_one_region {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (γ : ℝ) (Z : Finset ι) (i j : ι)
    (hr : d i j < γ) (h : IsRCover d Z (d i j)) :
    ∃ y, IsRegionalCover d γ y ∧ regionalCoverCost d γ y = regionCost d γ Z (d i j) := by
  classical
  let q : RegionIndex ι := (Z,i,j)
  let y (p : RegionIndex ι) : ℝ := if p=q then 1 else 0
  refine ⟨y,⟨fun p => by simp [y]; split <;> norm_num,?_⟩,?_⟩
  · intro k
    rw [Finset.sum_eq_single q]
    · simp [y]
    · intro p _ hp
      simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr,h.2 k⟩).elim
  · unfold regionalCoverCost
    rw [Finset.sum_eq_single q]
    · simp [y,q]
    · intro p _ hp; simp [y,hp]
    · intro hn
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hn
      exact (hn ⟨h.1,hr⟩).elim

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def regionalUnit {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (γ : ℝ) (q : RegionIndex ι) : ℝ :=
  regionCost d γ q.1 (d q.2.1 q.2.2)

theorem regional_unit_pos {ι : Type} [Fintype ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (q : RegionIndex ι)
    (hq : regionalEligible d γ q) : 0 < regionalUnit d γ q := by
  obtain ⟨hp,hl⟩ := regionCost_ge_workload d hd γ q.1 hq.1 hq.2
  exact hp.trans_le hl

theorem regional_cover_exists {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : RegionIndex ι → ℝ, IsRegionalCover d γ y := by
  classical
  by_cases h : Nonempty ι
  · let i : ι := Classical.choice h
    have H : IsRCover d Finset.univ (d i i) := ⟨Finset.univ_nonempty,
      fun k => ⟨k,Finset.mem_univ _,by rw [hd.1 k,hd.1 i]⟩⟩
    obtain ⟨y,hy,_⟩ := use_one_region d γ Finset.univ i i (by rwa [hd.1]) H
    exact ⟨y,hy⟩
  · letI : IsEmpty ι := not_nonempty_iff.mp h
    exact ⟨fun _ => 0,fun _ => le_rfl,fun i => isEmptyElim i⟩

theorem mixed_attains {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ) :
    ∃ y : RegionIndex ι → ℝ, IsRegionalCover d γ y ∧
      regionalCoverCost d γ y = mixedWorkload d γ := by
  classical
  let c := regionalUnit d γ
  let w (y : RegionIndex ι → ℝ) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then y q*c q else 0
  let v (z : RegionIndex ι → ℝ) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then z q*(c q)⁻¹ else 0
  let A (i : ι) (q : RegionIndex ι) :=
    if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2 then (c q)⁻¹ else 0
  have E1 (y : RegionIndex ι → ℝ) (i : ι) : (∑ q,w y q*A i q) =
      ∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
        q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2), y q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2
    · have hp : c q ≠ 0 := (regional_unit_pos d hd γ q ⟨hq.1,hq.2.1⟩).ne'
      simp only [A,w,hq.1,hq.2.1,hq.2.2,true_and,if_true,mul_assoc,mul_inv_cancel₀ hp,mul_one]
    · simp [A,hq]
  have E2 (z : RegionIndex ι → ℝ) (i : ι) : (∑ q,z q*A i q) =
      ∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
        q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2), v z q := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2
    · simp [A,v,hq.1,hq.2.1,hq.2.2]
    · simp [A,hq]
  have w_nonneg (y : RegionIndex ι → ℝ) (hy : ∀ q, 0 ≤ y q) (q : RegionIndex ι) :
      0 ≤ w y q := by
    unfold w
    split
    next H => exact mul_nonneg (hy q) (regional_unit_pos d hd γ q H).le
    · exact le_rfl
  have v_nonneg (z : RegionIndex ι → ℝ) (hz : ∀ q, 0 ≤ z q) (q : RegionIndex ι) :
      0 ≤ v z q := by
    unfold v
    split
    next H => exact mul_nonneg (hz q) (inv_nonneg.mpr (regional_unit_pos d hd γ q H).le)
    · exact le_rfl
  have vw_cost (z : RegionIndex ι → ℝ) (hz : ∀ q, 0 ≤ z q) :
      regionalCoverCost d γ (v z) ≤ ∑ q,z q := by
    unfold regionalCoverCost
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro q _
    by_cases H : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ
    · have hp : c q ≠ 0 := (regional_unit_pos d hd γ q H).ne'
      change (if _ then v z q*c q else 0) ≤ _
      simp [v,H,mul_assoc,hp]
    · simpa [H] using hz q
  obtain ⟨y,hy⟩ := regional_cover_exists d hd hγ
  have hfeas (i : ι) : 1 ≤ ∑ q,w y q*A i q := (E1 y i).symm ▸ hy.2 i
  obtain ⟨z,hz,hfeas,hopt⟩ := compact_cover_minimum_rows A (w y) (w_nonneg y hy.1) hfeas
  have hvc : IsRegionalCover d γ (v z) := ⟨v_nonneg z hz,fun i => (E2 z i) ▸ hfeas i⟩
  have hLB : ∑ q,z q ≤ mixedWorkload d γ := by
    unfold mixedWorkload
    refine le_csInf ⟨regionalCoverCost d γ y,y,hy,rfl⟩ ?_
    rintro C ⟨u,hu,rfl⟩
    rw [show regionalCoverCost d γ u = ∑ q,w u q from Finset.sum_filter _ _]
    rw [hopt]
    refine csInf_le ⟨0,?_⟩ ⟨w u,w_nonneg u hu.1,rfl,fun i => (E1 u i).symm ▸ hu.2 i⟩
    rintro x ⟨a,ha,rfl,_⟩
    exact Finset.sum_nonneg fun q _ => ha q
  exact ⟨v z,hvc,le_antisymm ((vw_cost z hz).trans hLB) (mixed_le_cost d hd γ _ hvc)⟩
end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
abbrev RegionFiber {ι β : Type} (blk : ι → β) (t : β) := {i : ι // blk i=t}
noncomputable def blockRegion {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (Z : Finset ι) (t : β) : Finset (RegionFiber blk t) :=
  Finset.univ.filter (fun i => (i : ι) ∈ Z)

theorem sum_over_blocks {ι β M : Type} [Fintype ι] [Fintype β] [DecidableEq β] [AddCommMonoid M]
    (blk : ι → β) (f : ι → M) :
    (∑ i,f i) = ∑ t : β, ∑ i : RegionFiber blk t, f i := by
  classical
  rw [← Fintype.sum_sigma']
  exact (Equiv.sum_comp (Equiv.sigmaFiberEquiv blk) f).symm

theorem block_card_partition {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (Z : Finset ι) : Z.card = ∑ t : β,(blockRegion blk Z t).card := by
  have E := sum_over_blocks blk (fun i => (if i ∈ Z then 1 else 0 : ℕ))
  simpa [blockRegion, ← Finset.sum_filter] using E

theorem region_row_on_block {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    (d : ι → ι → ℝ) (γ r : ℝ) (hr : 0 ≤ r) (blk : ι → β)
    (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (w : ι → ℝ) (t : β) (z : RegionFiber blk t) :
    (∑ j,w j*(max (γ-r-d z j) 0)^2) =
      ∑ j : RegionFiber blk t,w j*(max (γ-r-d z j) 0)^2 := by
  classical
  rw [sum_over_blocks blk]
  rw [Finset.sum_eq_single t]
  · intro s _ hst
    apply Finset.sum_eq_zero
    intro j _
    have H := hsep z j (by rw [z.2,j.2]; exact Ne.symm hst)
    have h : γ-r-d z j ≤ 0 := by linarith
    simp [max_eq_right h]
  · simp

theorem regional_workload_split {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ} (hr : 0 ≤ r) (hγ : r < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (Z : Finset ι) :
    regionWorkload d γ Z r =
      ∑ t : β, regionWorkload (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r := by
  classical
  obtain ⟨w,hw,hwm,hrows⟩ := regionWorkload_attained d γ r Z hd.1 hγ
  apply le_antisymm
  · have K (t : β) := regionWorkload_attained (fun i j : RegionFiber blk t => d i j) γ r
      (blockRegion blk Z t) (fun i => hd.1 i) hγ
    choose v hv hvm hf using K
    let u (i : ι) := v (blk i) ⟨i,rfl⟩
    have hu (t : β) (i : RegionFiber blk t) : u i = v t i := by
      obtain ⟨i,hi⟩ := i
      subst t
      rfl
    have Hmass : (∑ i,u i) = ∑ t : β,
        regionWorkload (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r := by
      rw [sum_over_blocks blk]
      simpa only [hu,hvm]
    unfold regionWorkload
    refine csInf_le ⟨0, by
      rintro x ⟨p,hp,rfl,_⟩
      exact Finset.sum_nonneg fun j _ => hp j⟩ ⟨u,fun j => hv _ _,Hmass,?_⟩
    intro z hz
    have zB : (⟨z,rfl⟩ : RegionFiber blk (blk z)) ∈ blockRegion blk Z (blk z) := by
      simpa [blockRegion] using hz
    rw [region_row_on_block d γ r hr blk hsep u (blk z) ⟨z,rfl⟩]
    simpa only [hu] using hf (blk z) ⟨z,rfl⟩ zB
  · rw [← hwm, sum_over_blocks blk]
    apply Finset.sum_le_sum
    intro t _
    unfold regionWorkload
    refine csInf_le ⟨0, by
      rintro x ⟨p,hp,rfl,_⟩
      exact Finset.sum_nonneg fun j _ => hp j⟩ ⟨fun j => w j,fun j => hw j,rfl,?_⟩
    intro z hz
    have hz0 : (z : ι) ∈ Z := by simpa [blockRegion] using hz
    rw [← region_row_on_block d γ r hr blk hsep w t z]
    exact hrows z hz0
end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
/-- Joining disjoint regional optimizations never lowers their total cost: a
direct weighted log-sum inequality. -/
theorem regional_log_sum {ι : Type} (s : Finset ι) (h m : ι → ℝ)
    (hs : s.Nonempty) (hh : ∀ i ∈ s, 0 < h i) (hm : ∀ i ∈ s, 0 < m i) :
    (∑ i ∈ s, h i * (1 + Real.log (m i / h i))) ≤
      (∑ i ∈ s, h i) * (1 + Real.log ((∑ i ∈ s, m i)/(∑ i ∈ s, h i))) := by
  let H := ∑ i ∈ s,h i
  let M := ∑ i ∈ s,m i
  have H0 : 0 < H := Finset.sum_pos hh hs
  have M0 : 0 < M := Finset.sum_pos hm hs
  have L (i : ι) (hi : i ∈ s) :
      h i*(1+Real.log (m i/h i)) ≤ h i*(1+Real.log (M/H)) + (m i*(H/M)-h i) := by
    have Hratio : 0 < M/H := div_pos M0 H0
    have hi0 := hh i hi
    have R : 0 < m i/h i := div_pos (hm i hi) hi0
    have W := Real.log_le_sub_one_of_pos (div_pos R Hratio)
    rw [Real.log_div R.ne' Hratio.ne'] at W
    have M1 := mul_le_mul_of_nonneg_left W hi0.le
    simp only [mul_sub,mul_one] at M1
    rw [show h i*(m i/h i/(M/H)) = m i*(H/M) by
      field_simp [hi0.ne',M0.ne',H0.ne']] at M1
    nlinarith only [M1]
  refine (Finset.sum_le_sum L).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.sum_mul,Finset.sum_sub_distrib, ← Finset.sum_mul]
  change H*(1+Real.log (M/H)) + (M*(H/M) - H) = _
  rw [show M*(H/M)=H by field_simp [M0.ne'], sub_self,add_zero]
end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
theorem empty_regional_workload {ι : Type} [Fintype ι] (d : ι → ι → ℝ) (γ r : ℝ) :
    regionWorkload d γ ∅ r = 0 := by
  classical
  unfold regionWorkload
  let R : Set ℝ := {W : ℝ | ∃ w : ι → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j,w j)=W ∧
    ∀ z ∈ (∅ : Finset ι), 1 ≤ ∑ j,w j*(max (γ-r-d z j) 0)^2}
  change sInf R = 0
  have P : 0 ∈ R := ⟨fun _ => 0,fun _ => le_rfl,by simp, by simp⟩
  have H (s : ℝ) (hs : s ∈ R) : 0 ≤ s := by
    obtain ⟨w,hw,rfl,_⟩ := hs
    exact Finset.sum_nonneg fun j _ => hw j
  exact le_antisymm (csInf_le ⟨0,H⟩ P) (le_csInf ⟨0,P⟩ H)

theorem regional_cost_split_lower {ι β : Type} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ r : ℝ} (hr : 0 ≤ r) (hγ : r < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (Z : Finset ι) (hZ : Z.Nonempty) :
    (∑ t ∈ Finset.univ.filter (fun t => (blockRegion blk Z t).Nonempty),
      regionCost (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r) ≤
      regionCost d γ Z r := by
  classical
  let W (t : β) := regionWorkload (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk Z t) r
  let N (t : β) := ((blockRegion blk Z t).card : ℝ)*((γ-r)^2)⁻¹
  let S := Finset.univ.filter (fun t => (blockRegion blk Z t).Nonempty)
  have hS : S.Nonempty := by
    obtain ⟨z,hz⟩ := hZ
    refine ⟨blk z,Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨z,rfl⟩, ?_⟩⟩⟩
    simpa [blockRegion] using hz
  have hW (t : β) (ht : t ∈ S) : 0 < W t :=
    (regionWorkload_cost_conditions _ γ r _ (Finset.mem_filter.1 ht).2 hγ
      (fun z => hd.1 z) (fun z x => pseudo_nonnegative hd z x)).1
  have hN (t : β) (ht : t ∈ S) : 0 < N t := by
    have H : 0 < ((blockRegion blk Z t).card : ℝ) := by
      exact_mod_cast Finset.card_pos.mpr (Finset.mem_filter.1 ht).2
    exact mul_pos H (inv_pos.mpr (pow_pos (sub_pos.mpr hγ) _))
  have Hw : (∑ t ∈ S,W t) = regionWorkload d γ Z r := by
    rw [regional_workload_split d hd hr hγ blk hsep Z]
    rw [show (∑ t ∈ S,W t) = ∑ t, if (blockRegion blk Z t).Nonempty then W t else 0 by
      unfold S; rw [Finset.sum_filter]]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : (blockRegion blk Z t).Nonempty
    · simp [W,h]
    · have h' : blockRegion blk Z t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      simp [h',empty_regional_workload]
  have Hn : (∑ t ∈ S,N t) = (Z.card : ℝ)*((γ-r)^2)⁻¹ := by
    rw [show (∑ t ∈ S,N t) = ∑ t, if (blockRegion blk Z t).Nonempty then N t else 0 by
      unfold S; rw [Finset.sum_filter]]
    have E (t : β) : (if (blockRegion blk Z t).Nonempty then N t else 0) = N t := by
      by_cases h : (blockRegion blk Z t).Nonempty
      · simp [h]
      · have h' : blockRegion blk Z t = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
        simp [h,N,h']
    simp_rw [E,N,← Finset.sum_mul]
    rw [← Nat.cast_sum, ← block_card_partition blk Z]
  have E := regional_log_sum S W N hS hW hN
  rw [Hw,Hn] at E
  exact E

end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def pushRegionWeights {α β : Type} [Fintype α] [DecidableEq β]
    (map : α → Option β) (w : α → ℝ) (b : β) : ℝ :=
  ∑ a, if map a = some b then w a else 0

theorem pushRegionWeights_nonneg {α β : Type} [Fintype α] [DecidableEq β]
    (map : α → Option β) (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (b : β) :
    0 ≤ pushRegionWeights map w b := by
  apply Finset.sum_nonneg
  intro a _
  split
  · exact hw a
  · exact le_rfl

theorem pushRegionWeights_sum {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (map : α → Option β) (w : α → ℝ) (h : β → ℝ) :
    (∑ b, pushRegionWeights map w b * h b) =
      ∑ a, (map a).elim 0 (fun b => w a*h b) := by
  unfold pushRegionWeights
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  cases E : map a with
  | none => simp [E]
  | some b =>
    rw [Finset.sum_eq_single b]
    · simp [E]
    · intro k _ hne
      simp [E,Ne.symm hne]
    · simp

theorem regional_push_covers {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    (map : α → Option (RegionIndex ι)) (w : α → ℝ) (d : ι → ι → ℝ) (γ : ℝ) (i : ι) :
    (∑ q ∈ Finset.univ.filter (fun q : RegionIndex ι =>
      q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2),
      pushRegionWeights map w q) =
    ∑ a, (map a).elim 0 (fun q =>
      if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2 then w a else 0) := by
  classical
  rw [Finset.sum_filter]
  calc
    _ = ∑ q, pushRegionWeights map w q *
      (if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ ∧ ∃ x ∈ q.1,d i x ≤ d q.2.1 q.2.2 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp
    _ = _ := by
      rw [pushRegionWeights_sum]
      apply Finset.sum_congr rfl
      intro a _
      cases map a <;> simp [mul_ite]

theorem regional_push_cost {α ι : Type} [Fintype α] [Fintype ι] [DecidableEq ι]
    (map : α → Option (RegionIndex ι)) (w : α → ℝ) (d : ι → ι → ℝ) (γ : ℝ) :
    regionalCoverCost d γ (pushRegionWeights map w) =
    ∑ a, (map a).elim 0 (fun q =>
      if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then w a * regionCost d γ q.1 (d q.2.1 q.2.2) else 0) := by
  classical
  unfold regionalCoverCost
  rw [Finset.sum_filter]
  calc
    _ = ∑ q, pushRegionWeights map w q *
      (if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then regionCost d γ q.1 (d q.2.1 q.2.2) else 0) := by
      apply Finset.sum_congr rfl
      intro q _
      split <;> simp
    _ = _ := by
      rw [pushRegionWeights_sum]
      apply Finset.sum_congr rfl
      intro a _
      cases map a <;> simp [mul_ite]

end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
theorem snap_partial_region {ι : Type} [Fintype ι] [DecidableEq ι]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {Z : Finset ι} (hZ : Z.Nonempty) {r : ℝ} (hr : 0 ≤ r) :
    ∃ i j, d i j ≤ r ∧ ∀ x, (∃ z ∈ Z,d x z ≤ r) ↔ (∃ z ∈ Z,d x z ≤ d i j) := by
  classical
  let S := Finset.univ.filter (fun x => ∃ z ∈ Z,d x z ≤ r)
  have hS (x : ι) : x ∈ S ↔ ∃ z ∈ Z,d x z ≤ r := by simp [S]
  obtain ⟨z0,hz0⟩ := hZ
  have H0 : S.Nonempty := ⟨z0,(hS z0).2 ⟨z0,hz0,by simpa [hd.1] using hr⟩⟩
  let z (x : ι) : ι := if h : x ∈ S then Classical.choose ((hS x).1 h) else z0
  have Hz (x : ι) (hx : x ∈ S) : z x ∈ Z ∧ d x (z x) ≤ r := by
    unfold z
    rw [dif_pos hx]
    exact Classical.choose_spec ((hS x).1 hx)
  let a (x : ι) := d x (z x)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' H0 a
  refine ⟨i,z i,(Hz i hi).2,?_⟩
  intro x
  constructor
  · intro hx
    have H := (hS x).2 hx
    refine ⟨z x,(Hz x H).1,?_⟩
    change a x ≤ a i
    rw [← he]
    exact Finset.le_sup' _ H
  · rintro ⟨k,hk,h⟩
    exact ⟨k,hk,h.trans (Hz i hi).2⟩

theorem fiber_metric {ι β : Type} {d : ι → ι → ℝ} (hd : IsPseudometric d) (blk : ι → β) (t : β) :
    IsPseudometric (fun i j : RegionFiber blk t => d i j) :=
  ⟨fun i => hd.1 i, fun i j => hd.2.1 i j, fun i j k => hd.2.2 i j k⟩

theorem region_block_visibility {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) {γ r : ℝ} (hr : r < γ) (blk : ι → β)
    (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) (Z : Finset ι) (t : β) (x : RegionFiber blk t) :
    (∃ z ∈ Z,d x z ≤ r) ↔ ∃ z ∈ blockRegion blk Z t,d x z ≤ r := by
  classical
  constructor
  · rintro ⟨z,hz,hxz⟩
    have hz' : blk z=t := by
      by_contra! h
      have H := hsep x z (by rw [x.2]; exact Ne.symm h)
      linarith
    refine ⟨⟨z,hz'⟩, ?_, hxz⟩
    simpa [blockRegion] using hz
  · rintro ⟨z,hz,hxz⟩
    exact ⟨z,by simpa [blockRegion] using hz,hxz⟩

theorem project_region_exists {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (blk : ι → β)
    (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j)
    (q : RegionIndex ι) (hq : regionalEligible d γ q) (t : β)
    (ht : (blockRegion blk q.1 t).Nonempty) :
    ∃ p : RegionIndex (RegionFiber blk t),
      p.1 = blockRegion blk q.1 t ∧
      regionalEligible (fun i j : RegionFiber blk t => d i j) γ p ∧
      (∀ x : RegionFiber blk t, regionalCovers d γ x q ↔
        regionalCovers (fun i j : RegionFiber blk t => d i j) γ x p) ∧
      regionCost (fun i j : RegionFiber blk t => d i j) γ p.1 (d p.2.1 p.2.2) ≤
      regionCost (fun i j : RegionFiber blk t => d i j) γ (blockRegion blk q.1 t) (d q.2.1 q.2.2) := by
  classical
  let D (i j : RegionFiber blk t) := d i j
  let r := d q.2.1 q.2.2
  obtain ⟨i,j,hij,H⟩ := snap_partial_region D (fiber_metric hd blk t) ht
    (pseudo_nonnegative hd q.2.1 q.2.2)
  change D i j ≤ r at hij
  have hr : r < γ := hq.2
  refine ⟨(blockRegion blk q.1 t,i,j),rfl,⟨ht,hij.trans_lt hr⟩,?_,?_⟩
  · intro x
    have E := region_block_visibility d hr blk hsep q.1 t x
    have HH := E.trans (H x)
    exact ⟨fun hx => ⟨ht,hij.trans_lt hr,HH.1 hx.2.2⟩,
      fun hx => ⟨hq.1,hq.2,HH.2 hx.2.2⟩⟩
  · exact regionCost_radius_mono D (fiber_metric hd blk t) γ _ ht hij hr

end MetricMinTest.Supplement

open Set
open scoped BigOperators
namespace MetricMinTest.Supplement
noncomputable def embedRegion {ι β : Type} [DecidableEq ι] (blk : ι → β) (t : β)
    (p : RegionIndex (RegionFiber blk t)) : RegionIndex ι :=
  (p.1.map ⟨Subtype.val,Subtype.val_injective⟩,p.2.1.val,p.2.2.val)

theorem embedRegion_eligible {ι β : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (blk : ι → β) (t : β) (p : RegionIndex (RegionFiber blk t)) :
    regionalEligible d γ (embedRegion blk t p) ↔
      regionalEligible (fun i j : RegionFiber blk t => d i j) γ p := by
  simp [embedRegion,regionalEligible]

theorem embedRegion_cover {ι β : Type} [DecidableEq ι] (d : ι → ι → ℝ) (γ : ℝ)
    (blk : ι → β) (t : β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j)
    (p : RegionIndex (RegionFiber blk t)) (x : ι) :
    regionalCovers d γ x (embedRegion blk t p) ↔
      ∃ h : blk x=t, regionalCovers (fun i j : RegionFiber blk t => d i j) γ ⟨x,h⟩ p := by
  constructor
  · rintro ⟨hZ,hr,z,hz,hxz⟩
    obtain ⟨z',hz',rfl⟩ := Finset.mem_map.1 hz
    have H : blk x=t := by
      by_contra! h
      have hh := hsep x z' (by simpa only [z'.2] using h)
      change d x (z' : ι) ≤ d (embedRegion blk t p).2.1 (embedRegion blk t p).2.2 at hxz
      linarith
    have K := (embedRegion_eligible d γ blk t p).1 ⟨hZ,hr⟩
    exact ⟨H,K.1,K.2,z',hz',hxz⟩
  · rintro ⟨hx,hZ,hr,z,hz,hxz⟩
    have K := (embedRegion_eligible d γ blk t p).2 ⟨hZ,hr⟩
    exact ⟨K.1,K.2,z,Finset.mem_map.2 ⟨z,hz,rfl⟩,hxz⟩

theorem blockRegion_embed_self {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) (t : β) (p : RegionIndex (RegionFiber blk t)) :
    blockRegion blk (embedRegion blk t p).1 t = p.1 := by
  ext j
  simp [embedRegion,blockRegion,Subtype.ext_iff]

theorem blockRegion_embed_other {ι β : Type} [Fintype ι] [DecidableEq ι] [DecidableEq β]
    (blk : ι → β) {t s : β} (hs : s ≠ t) (p : RegionIndex (RegionFiber blk t)) :
    blockRegion blk (embedRegion blk t p).1 s = ∅ := by
  ext j
  simp only [blockRegion,embedRegion,Finset.mem_filter,Finset.mem_univ,true_and,
    Finset.mem_map,Finset.notMem_empty,iff_false]
  rintro ⟨k,hk,h⟩
  change (k : ι) = j at h
  exact hs (j.2.symm.trans (h ▸ k.2))

theorem embedRegion_cost {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ)
    (blk : ι → β) (t : β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j)
    (p : RegionIndex (RegionFiber blk t))
    (h : regionalEligible (fun i j : RegionFiber blk t => d i j) γ p) :
    regionCost d γ (embedRegion blk t p).1 (d p.2.1 p.2.2) =
      regionCost (fun i j : RegionFiber blk t => d i j) γ p.1 (d p.2.1 p.2.2) := by
  classical
  let r := d p.2.1 p.2.2
  let Z := (embedRegion blk t p).1
  have E : regionWorkload d γ Z r =
      regionWorkload (fun i j : RegionFiber blk t => d i j) γ p.1 r := by
    rw [regional_workload_split d hd (pseudo_nonnegative hd p.2.1 p.2.2) h.2 blk hsep Z]
    rw [Finset.sum_eq_single t]
    · rw [blockRegion_embed_self]
    · intro s _ hst
      rw [blockRegion_embed_other blk hst p,empty_regional_workload]
    · simp
  unfold regionCost regionRatio
  change regionWorkload d γ Z r * (1+Real.log ((Z.card : ℝ)*((γ-r)^2)⁻¹/regionWorkload d γ Z r)) = _
  rw [E]
  simp [Z,embedRegion,r]
end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
theorem mixed_split_ge {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) :
    (∑ t : β, mixedWorkload (fun i j : RegionFiber blk t => d i j) γ) ≤ mixedWorkload d γ := by
  classical
  let D (t : β) (i j : RegionFiber blk t) := d i j
  obtain ⟨y,hy,hyc⟩ := mixed_attains d hd hγ
  rw [← hyc]
  let π (t : β) (q : RegionIndex ι) : Option (RegionIndex (RegionFiber blk t)) :=
    if h : regionalEligible d γ q ∧ (blockRegion blk q.1 t).Nonempty then
      some (Classical.choose (project_region_exists d hd blk hsep q h.1 t h.2))
    else none
  let Y (t : β) := pushRegionWeights (π t) y
  have E (t : β) (q : RegionIndex ι)
      (h : regionalEligible d γ q ∧ (blockRegion blk q.1 t).Nonempty) :
      ∃ p, π t q = some p ∧
        regionalEligible (D t) γ p ∧
        (∀ x : RegionFiber blk t, regionalCovers d γ x q ↔ regionalCovers (D t) γ x p) ∧
        regionCost (D t) γ p.1 (d p.2.1 p.2.2) ≤
          regionCost (D t) γ (blockRegion blk q.1 t) (d q.2.1 q.2.2) := by
    obtain ⟨_,he,hc,hcost⟩ := Classical.choose_spec (project_region_exists d hd blk hsep q h.1 t h.2)
    exact ⟨_,by simp [π,h],he,hc,hcost⟩
  have hY (t : β) : IsRegionalCover (D t) γ (Y t) := by
    refine ⟨pushRegionWeights_nonneg _ _ hy.1,?_⟩
    intro x
    unfold Y
    rw [regional_push_covers]
    refine (hy.2 x).trans_eq ?_
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : regionalEligible d γ q ∧ (blockRegion blk q.1 t).Nonempty
    · obtain ⟨p,hp,he,hc,_⟩ := E t q h
      rw [hp]
      have HH := hc x
      by_cases hg : regionalCovers d γ x q
      · have hb := HH.1 hg
        simp only [regionalCovers] at hg hb
        simp only [Option.elim_some, if_pos hg, if_pos hb]
      · have hb : ¬ regionalCovers (D t) γ x p := fun H => hg (HH.2 H)
        simp only [regionalCovers] at hg hb
        simp only [Option.elim_some, if_neg hg, if_neg hb]
    · have hp : π t q = none := by simp [π,h]
      have ng : ¬ regionalCovers d γ x q := by
        intro hg
        have HH := (region_block_visibility d hg.2.1 blk hsep q.1 t x).1 hg.2.2
        obtain ⟨z,hz,_⟩ := HH
        exact h ⟨⟨hg.1,hg.2.1⟩,⟨z,hz⟩⟩
      simp only [regionalCovers] at ng
      simp [hp,ng]
  have hcost (q : RegionIndex ι) :
      (∑ t : β, (π t q).elim 0 (fun p =>
        if p.1.Nonempty ∧ d p.2.1 p.2.2 < γ then y q*regionCost (D t) γ p.1 (d p.2.1 p.2.2) else 0)) ≤
      if q.1.Nonempty ∧ d q.2.1 q.2.2 < γ then y q * regionCost d γ q.1 (d q.2.1 q.2.2) else 0 := by
    by_cases hq : regionalEligible d γ q
    · have HQ : q.1.Nonempty ∧ d q.2.1 q.2.2 < γ := hq
      rw [if_pos HQ]
      have B := regional_cost_split_lower d hd (pseudo_nonnegative hd q.2.1 q.2.2) hq.2 blk hsep q.1 hq.1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left B (hy.1 q))
      rw [Finset.mul_sum,Finset.sum_filter]
      apply Finset.sum_le_sum
      intro t _
      by_cases ht : (blockRegion blk q.1 t).Nonempty
      · obtain ⟨p,hp,he,_,hc⟩ := E t q ⟨hq,ht⟩
        have H' : p.1.Nonempty ∧ d p.2.1 p.2.2 < γ := he
        simp only [hp,Option.elim_some,ht,H',if_true]
        exact mul_le_mul_of_nonneg_left hc (hy.1 q)
      · simp [π,ht]
    · have HQ : ¬ (q.1.Nonempty ∧ d q.2.1 q.2.2 < γ) := hq
      simp [π,hq,HQ]
  calc
    _ ≤ ∑ t : β, regionalCoverCost (D t) γ (Y t) :=
      Finset.sum_le_sum fun t _ => mixed_le_cost (D t) (fiber_metric hd blk t) γ (Y t) (hY t)
    _ = ∑ q : RegionIndex ι, ∑ t : β, (π t q).elim 0 (fun p =>
        if p.1.Nonempty ∧ d p.2.1 p.2.2 < γ then y q*regionCost (D t) γ p.1 (d p.2.1 p.2.2) else 0) := by
      simp_rw [Y,regional_push_cost]
      rw [Finset.sum_comm]
    _ ≤ _ := by
      unfold regionalCoverCost
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun q _ => hcost q
end MetricMinTest.Supplement

open scoped BigOperators
namespace MetricMinTest.Supplement
theorem mixed_split_le {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) {γ : ℝ} (hγ : 0 < γ)
    (blk : ι → β) (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) :
    mixedWorkload d γ ≤ ∑ t : β, mixedWorkload (fun i j : RegionFiber blk t => d i j) γ := by
  classical
  let D (t : β) (i j : RegionFiber blk t) := d i j
  have K (t : β) := mixed_attains (D t) (fiber_metric hd blk t) hγ
  choose y hy hcost using K
  let S := Σ t : β, RegionIndex (RegionFiber blk t)
  let w (a : S) := y a.1 a.2
  let π (a : S) : Option (RegionIndex ι) :=
    if regionalEligible (D a.1) γ a.2 then some (embedRegion blk a.1 a.2) else none
  let Y := pushRegionWeights π w
  have hY : IsRegionalCover d γ Y := by
    refine ⟨pushRegionWeights_nonneg _ _ (fun a => (hy a.1).1 a.2),?_⟩
    intro x
    unfold Y
    rw [regional_push_covers]
    let t := blk x
    have H := (hy t).2 ⟨x,rfl⟩
    rw [Finset.sum_filter] at H
    refine H.trans_eq ?_
    rw [Fintype.sum_sigma]
    rw [Finset.sum_eq_single t]
    · apply Finset.sum_congr rfl
      intro p _
      have E :
          (p.1.Nonempty ∧ d p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,d x z ≤ d p.2.1 p.2.2) ↔
            regionalCovers d γ x (embedRegion blk t p) := by
        rw [embedRegion_cover d γ blk t hsep p x]
        constructor
        · intro H
          exact ⟨rfl,H⟩
        · rintro ⟨h,H⟩
          exact H
      by_cases h : regionalEligible (D t) γ p
      · have π' : π ⟨t,p⟩ = some (embedRegion blk t p) := by simp [π,h]
        rw [π']
        have F := E
        change (if p.1.Nonempty ∧ d p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,d x z ≤ d p.2.1 p.2.2
            then y t p else 0) = (if _ then y t p else 0)
        by_cases H : p.1.Nonempty ∧ d p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,d x z ≤ d p.2.1 p.2.2
        · have HP := F.1 H
          simp only [regionalCovers] at HP
          simp only [if_pos H,if_pos HP]
        · have HP : ¬ regionalCovers d γ x (embedRegion blk t p) := fun H' => H (F.2 H')
          simp only [regionalCovers] at HP
          simp only [if_neg H,if_neg HP]
      · have π' : π ⟨t,p⟩ = none := by simp [π,h]
        rw [π']
        have H : ¬(p.1.Nonempty ∧ D t p.2.1 p.2.2 < γ ∧ ∃ z ∈ p.1,D t ⟨x,rfl⟩ z ≤ D t p.2.1 p.2.2) :=
          fun H => h ⟨H.1,H.2.1⟩
        rw [if_neg H,Option.elim_none]
    · intro s _ hst
      apply Finset.sum_eq_zero
      intro p _
      by_cases h : regionalEligible (D s) γ p
      · have π' : π ⟨s,p⟩ = some (embedRegion blk s p) := by simp [π,h]
        rw [π']
        have H : ¬ regionalCovers d γ x (embedRegion blk s p) := by
          intro H
          obtain ⟨hh,_⟩ := (embedRegion_cover d γ blk s hsep p x).1 H
          exact hst hh.symm
        simp only [regionalCovers] at H
        rw [Option.elim_some,if_neg H]
      · have π' : π ⟨s,p⟩ = none := by simp [π,h]
        simp [π']
    · simp
  refine (mixed_le_cost d hd γ Y hY).trans_eq ?_
  unfold Y
  rw [regional_push_cost,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro t _
  rw [← hcost t]
  unfold regionalCoverCost
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : regionalEligible (D t) γ p
  · have H : p.1.Nonempty ∧ d p.2.1 p.2.2 < γ := h
    have π' : π ⟨t,p⟩ = some (embedRegion blk t p) := by simp [π,h]
    have HE := (embedRegion_eligible d γ blk t p).2 h
    simp only [regionalEligible] at HE
    rw [π',Option.elim_some,if_pos HE,if_pos H]
    change y t p * regionCost d γ (embedRegion blk t p).1 (d p.2.1 p.2.2) =
      y t p * regionCost (D t) γ p.1 (d p.2.1 p.2.2)
    rw [embedRegion_cost d hd γ blk t hsep p h]
  · have H : ¬ (p.1.Nonempty ∧ D t p.2.1 p.2.2 < γ) := h
    have π' : π ⟨t,p⟩ = none := by simp [π,h]
    rw [π',Option.elim_none,if_neg H]
end MetricMinTest.Supplement

open scoped BigOperators
open MetricMinTest MetricMinTest.Supplement
theorem solution {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    (d : ι → ι → ℝ) (hd : IsPseudometric d) (γ : ℝ) (hγ : γ ∈ Set.Ioc (0 : ℝ) (1 / 4))
    (blk : ι → β) (hblk : Function.Surjective blk)
    (hsep : ∀ i j, blk i ≠ blk j → γ ≤ d i j) :
    mixedWorkload d γ =
      ∑ t : β, mixedWorkload (fun i j : {x : ι // blk x = t} => d i j) γ := by
  exact le_antisymm (mixed_split_le d hd hγ.1 blk hsep) (mixed_split_ge d hd hγ.1 blk hsep)
#print axioms solution
