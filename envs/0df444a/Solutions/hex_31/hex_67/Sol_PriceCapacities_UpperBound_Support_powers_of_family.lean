-- Prove2me | solution 1 for PriceCapacities.UpperBound.Support.powers_of_family
-- status  : ACCEPTED   (prove)
-- author  : @sudarshan.shy
-- created : 2026-11-28T00:51:18.86965+00:00
-- url     : https://prove2.me/submissions/ed2c3928-dcd3-48b7-abd5-a1a662ef648e

import Definitions.hex_8e.hex_92.Def_PriceCapacities_UpperBound_SamplingVectors
import Theorems.hex_b2.hex_a2.Thm_PriceCapacities_UpperBound_Support_framework_gen
import Theorems.hex_fb.hex_04.Thm_PriceCapacities_UpperBound_Support_lemma_4_2
set_option autoImplicit true
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace CapCoreset
export PriceCapacities.UpperBound.Support (framework_gen)
end CapCoreset
namespace CapCoreset
export PriceCapacities.UpperBound.Support (lemma_4_2)
end CapCoreset
namespace CapCoreset.RefClustering

theorem selected_spec {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k]
    {P : WSet X} {αref : ℝ} (A : RefClustering k z P αref) (j : Fin A.κ) :
    (∀ s, 0 ≤ A.t j s) ∧ (∀ s, IsBalancedPair (A.part j) (A.rz j)
        (wsum (A.part j) (A.rz j) / mass (A.part j)) (A.B j s)) ∧
      ∑ s, A.t j s = mass (A.part j) ∧
      ∑ s, (A.t j s / mass (A.part j)) • A.B j s = (mass (A.part j))⁻¹ • A.part j := by
  change IsDecomposition (A.part j) (A.rz j) (A.selected j)
  apply Classical.epsilon_spec
  obtain ⟨l, t, B, h⟩ := lemma_4_2 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j)
  exact ⟨⟨l, t, B⟩, h⟩

end CapCoreset.RefClustering
section
namespace CapCoreset

open Finset

variable {X : Type*} {ι : Type*} [Fintype ι]

section wsum

lemma wsum_eq_sum_of_subset (W : WSet X) (f : X → ℝ) {s : Finset X}
    (hs : W.support ⊆ s) : wsum W f = ∑ x ∈ s, W x * f x := by
  unfold wsum
  apply Finset.sum_subset hs
  intro x _ hx
  simp [Finsupp.notMem_support_iff.mp hx]

@[simp] lemma wsum_zero (f : X → ℝ) : wsum (0 : WSet X) f = 0 := by simp [wsum]

lemma wsum_add (W₁ W₂ : WSet X) (f : X → ℝ) :
    wsum (W₁ + W₂) f = wsum W₁ f + wsum W₂ f := by
  classical
  have h1 := wsum_eq_sum_of_subset (W₁ + W₂) f
    (s := W₁.support ∪ W₂.support) Finsupp.support_add
  have h2 := wsum_eq_sum_of_subset W₁ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_left
  have h3 := wsum_eq_sum_of_subset W₂ f (s := W₁.support ∪ W₂.support)
    Finset.subset_union_right
  rw [h1, h2, h3, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [add_mul]

lemma wsum_smul (a : ℝ) (W : WSet X) (f : X → ℝ) :
    wsum (a • W) f = a * wsum W f := by
  classical
  rw [wsum_eq_sum_of_subset (a • W) f (s := W.support) Finsupp.support_smul, wsum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_assoc]

lemma wsum_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) (f : X → ℝ) :
    wsum (∑ a ∈ s, W a) f = ∑ a ∈ s, wsum (W a) f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, wsum_add, ih]

lemma mass_add (W₁ W₂ : WSet X) : mass (W₁ + W₂) = mass W₁ + mass W₂ := wsum_add _ _ _

lemma mass_smul (a : ℝ) (W : WSet X) : mass (a • W) = a * mass W := wsum_smul _ _ _

lemma mass_finset_sum {α : Type*} (s : Finset α) (W : α → WSet X) :
    mass (∑ a ∈ s, W a) = ∑ a ∈ s, mass (W a) := wsum_finset_sum _ _ _

end wsum

lemma wsum_fsmul (W : WSet X) (c : ℝ) (f : X → ℝ) :
    wsum W (fun x => c * f x) = c * wsum W f := by
  simp [wsum, Finset.mul_sum, mul_left_comm]

lemma wsum_mono {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma wsum_nonneg {W : WSet X} (hW : IsNonneg W) {f : X → ℝ}
    (hf : ∀ x ∈ W.support, 0 ≤ f x) : 0 ≤ wsum W f :=
  Finset.sum_nonneg fun x hx => mul_nonneg (hW x) (hf x hx)

lemma mass_eq_sum (W : WSet X) : mass W = ∑ x ∈ W.support, W x := by
  simp [mass, wsum]

lemma mass_nonneg {W : WSet X} (hW : IsNonneg W) : 0 ≤ mass W :=
  wsum_nonneg hW fun _ _ => zero_le_one

variable [Nonempty ι]

noncomputable def dualObj (W : WSet X) (D : X → ι → ℝ) (h β : ι → ℝ) : ℝ :=
  wsum W (dualF D β) - ∑ i, h i * β i

lemma dualF_le (D : X → ι → ℝ) (β : ι → ℝ) (x : X) (i : ι) :
    dualF D β x ≤ D x i + β i :=
  Finset.inf'_le _ (Finset.mem_univ i)

end CapCoreset
end

section
namespace CapCoreset

open Finset
open scoped Pointwise

variable {X : Type*} {ι : Type*} [Fintype ι]

section feasibility

lemma eq_zero_of_mass_eq_zero {W : WSet X} (hW : IsNonneg W) (hm : mass W = 0) (x : X) :
    W x = 0 := by
  by_cases hx : x ∈ W.support
  · rw [mass_eq_sum] at hm
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ => hW y).mp hm x hx
  · exact Finsupp.notMem_support_iff.mp hx

lemma exists_assignment {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h) :
    ∃ a, IsAssignment W h a := by
  refine ⟨fun x i => W x * h i / mass W, ?_, ?_, ?_⟩
  · intro x i; exact div_nonneg (mul_nonneg (hW x) (hh.1 i)) (mass_nonneg hW)
  · intro x
    by_cases hm : mass W = 0
    · simp [eq_zero_of_mass_eq_zero hW hm x]
    · rw [← Finset.sum_div, ← Finset.mul_sum, hh.2]; field_simp
  · intro i
    by_cases hm : mass W = 0
    · have : h i = 0 := by
        have := Finset.single_le_sum (fun j _ => hh.1 j) (Finset.mem_univ i)
        rw [hh.2, hm] at this
        exact le_antisymm this (hh.1 i)
      simp [this]
    · rw [← Finset.sum_div, ← Finset.sum_mul, ← mass_eq_sum]; field_simp

end feasibility

section weak

variable [Nonempty ι]

lemma assignCost_sub_dualObj {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    assignCost W D a - dualObj W D h β =
      ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) := by
  have h1 : wsum W (dualF D β) = ∑ x ∈ W.support, ∑ i, a x i * dualF D β x := by
    unfold wsum; refine sum_congr rfl fun x _ => ?_; rw [← ha.row x, Finset.sum_mul]
  have h2 : ∑ i, h i * β i = ∑ x ∈ W.support, ∑ i, a x i * β i := by
    rw [Finset.sum_comm]; refine sum_congr rfl fun i _ => ?_; rw [← ha.col i, Finset.sum_mul]
  unfold dualObj assignCost
  rw [h1, h2]
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

lemma weak_duality {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ}
    (ha : IsAssignment W h a) (D : X → ι → ℝ) (β : ι → ℝ) :
    dualObj W D h β ≤ assignCost W D a := by
  have := assignCost_sub_dualObj ha D β
  have hnn : 0 ≤ ∑ x ∈ W.support, ∑ i, a x i * (D x i + β i - dualF D β x) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun i _ =>
      mul_nonneg (ha.nonneg x i) (by linarith [dualF_le D β x i])
  linarith

lemma capCost_bddBelow (W : WSet X) (D : X → ι → ℝ) (h : ι → ℝ) :
    BddBelow (assignCost W D '' {a | IsAssignment W h a}) :=
  ⟨dualObj W D h 0, by rintro _ ⟨a, ha, rfl⟩; exact weak_duality ha D 0⟩

lemma capCost_le {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ} (ha : IsAssignment W h a)
    (D : X → ι → ℝ) : capCost W D h ≤ assignCost W D a :=
  csInf_le (capCost_bddBelow W D h) ⟨a, ha, rfl⟩

lemma dualObj_le_capCost {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : X → ι → ℝ) (β : ι → ℝ) : dualObj W D h β ≤ capCost W D h := by
  obtain ⟨a, ha⟩ := exists_assignment hW hh
  exact le_csInf ⟨_, a, ha, rfl⟩ (by rintro _ ⟨a', ha', rfl⟩; exact weak_duality ha' D β)

end weak

section primal

def restrictSet (W : WSet X) (h : ι → ℝ) : Set (W.support → ι → ℝ) :=
  {b | (∀ x i, 0 ≤ b x i) ∧ (∀ x, ∑ i, b x i = W x) ∧ (∀ i, ∑ x, b x i = h i)}

open Classical in

noncomputable def extendZero (W : WSet X) (b : W.support → ι → ℝ) : X → ι → ℝ :=
  fun x i => if hx : x ∈ W.support then b ⟨x, hx⟩ i else 0

lemma isAssignment_extendZero {W : WSet X} {h : ι → ℝ} {b : W.support → ι → ℝ}
    (hb : b ∈ restrictSet W h) : IsAssignment W h (extendZero W b) := by
  obtain ⟨h0, h1, h2⟩ := hb
  refine ⟨fun x i => ?_, fun x => ?_, fun i => ?_⟩
  · unfold extendZero
    by_cases hx : x ∈ W.support
    · rw [dif_pos hx]; exact h0 _ _
    · rw [dif_neg hx]
  · unfold extendZero
    by_cases hx : x ∈ W.support
    · simp only [dif_pos hx]; exact h1 ⟨x, hx⟩
    · simp only [dif_neg hx, Finset.sum_const_zero]
      exact (Finsupp.notMem_support_iff.mp hx).symm
  · rw [← h2 i, ← Finset.sum_coe_sort W.support]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [extendZero, dif_pos x.2]

lemma assignCost_extendZero (W : WSet X) (D : X → ι → ℝ) (b : W.support → ι → ℝ) :
    assignCost W D (extendZero W b) = ∑ x : W.support, ∑ i, b x i * D x i := by
  unfold assignCost
  rw [← Finset.sum_coe_sort W.support]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [extendZero, dif_pos x.2]

lemma restrict_mem {W : WSet X} {h : ι → ℝ} {a : X → ι → ℝ} (ha : IsAssignment W h a) :
    (fun (x : W.support) i => a x i) ∈ restrictSet W h := by
  refine ⟨fun x i => ha.nonneg x i, fun x => ha.row x, fun i => ?_⟩
  rw [← ha.col i, ← Finset.sum_coe_sort W.support]

lemma isCompact_restrictSet {W : WSet X} (hW : IsNonneg W) (h : ι → ℝ) :
    IsCompact (restrictSet W h) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · have c1 : IsClosed {b : W.support → ι → ℝ | ∀ x i, 0 ≤ b x i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_iInter fun i =>
        isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply x))
    have c2 : IsClosed {b : W.support → ι → ℝ | ∀ x, ∑ i, b x i = W x} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun x => isClosed_eq
        (continuous_finsetSum _ fun i _ => (continuous_apply i).comp (continuous_apply x))
        continuous_const
    have c3 : IsClosed {b : W.support → ι → ℝ | ∀ i, ∑ x, b x i = h i} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_eq
        (continuous_finsetSum _ fun x _ => (continuous_apply i).comp (continuous_apply x))
        continuous_const
    exact c1.inter (c2.inter c3)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨mass W, fun b hb => ?_⟩
    obtain ⟨h0, h1, -⟩ := hb
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (mass_nonneg hW)).mpr fun x => ?_
    refine (pi_norm_le_iff_of_nonneg (mass_nonneg hW)).mpr fun i => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x i)]
    calc b x i ≤ ∑ j, b x j := Finset.single_le_sum (fun j _ => h0 x j) (Finset.mem_univ i)
      _ = W x := h1 x
      _ ≤ mass W := by
        rw [mass_eq_sum]
        exact Finset.single_le_sum (fun y _ => hW y) x.2

theorem exists_optimal_assignment {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ}
    (hh : IsLoad W h) (D : X → ι → ℝ) :
    ∃ a, IsAssignment W h a ∧ ∀ a', IsAssignment W h a' →
      assignCost W D a ≤ assignCost W D a' := by
  obtain ⟨a0, ha0⟩ := exists_assignment hW hh
  have hne : (restrictSet W h).Nonempty := ⟨_, restrict_mem ha0⟩
  have hcont : Continuous fun (b : W.support → ι → ℝ) => ∑ x : W.support, ∑ i, b x i * D x i :=
    by fun_prop
  obtain ⟨b, hb, hmin⟩ := (isCompact_restrictSet hW h).exists_isMinOn hne hcont.continuousOn
  refine ⟨extendZero W b, isAssignment_extendZero hb, fun a' ha' => ?_⟩
  rw [assignCost_extendZero]
  have := hmin (restrict_mem ha')
  simp only [Set.mem_setOf_eq] at this
  refine this.trans (le_of_eq ?_)
  unfold assignCost
  rw [← Finset.sum_coe_sort W.support]

theorem capCost_attained {W : WSet X} (hW : IsNonneg W) {h : ι → ℝ}
    (hh : IsLoad W h) (D : X → ι → ℝ) [Nonempty ι] :
    ∃ a, IsAssignment W h a ∧ assignCost W D a = capCost W D h := by
  obtain ⟨a, ha, hmin⟩ := exists_optimal_assignment hW hh D
  refine ⟨a, ha, le_antisymm ?_ (capCost_le ha D)⟩
  exact le_csInf ⟨_, a, ha, rfl⟩ (by rintro _ ⟨a', ha', rfl⟩; exact hmin a' ha')

end primal

section strong

variable [Nonempty ι]

end strong

end CapCoreset
end

section
namespace CapCoreset

open Finset

variable {X : Type*}

noncomputable def expect {L m : ℕ} (p : Fin L → ℝ) (F : (Fin m → Fin L) → WSet X) :
    WSet X :=
  ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) • F ω

lemma prod_sum_single {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1) (g : Fin L → ℝ)
    (b0 : Fin m) :
    ∑ ω : Fin m → Fin L, (∏ b, p (ω b)) * g (ω b0) = ∑ i, p i * g i := by
  classical
  have : ∀ ω : Fin m → Fin L, (∏ b, p (ω b)) * g (ω b0) =
      ∏ b, p (ω b) * (if b = b0 then g (ω b) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ b0]
    simp
  simp_rw [this]
  have hpu := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset (Fin L)))
    (fun b i => p i * if b = b0 then g i else 1)
  rw [Fintype.piFinset_univ] at hpu
  rw [← hpu]
  have e : ∀ b, ∑ i, p i * (if b = b0 then g i else 1) =
      if b = b0 then ∑ i, p i * g i else 1 := by
    intro b; split_ifs <;> simp [hp]
  simp_rw [e]
  rw [Finset.prod_ite_eq' Finset.univ b0]
  simp

lemma expect_sum_draws {L m : ℕ} (p : Fin L → ℝ) (hp : ∑ i, p i = 1)
    (G : Fin L → WSet X) :
    expect (m := m) p (fun ω => ∑ b, G (ω b)) = (m : ℝ) • ∑ i, p i • G i := by
  classical
  ext x
  simp only [expect, Finsupp.coe_finset_sum, Finsupp.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [prod_sum_single p hp (fun i => G i x)]
  simp [Finset.mul_sum]

theorem prop_4_3 (C : WSet X) (hC : IsNonneg C) (hn : 0 < mass C) (r : X → ℝ)
    {L : ℕ} (t : Fin L → ℝ) (B : Fin L → WSet X) (ht : ∀ s, 0 ≤ t s)
    (hB : ∀ s, IsBalancedPair C r (wsum C r / mass C) (B s))
    (hsum : ∑ s, t s = mass C) (hdec : ∑ s, t s • B s = C) {m : ℕ} (hm : 0 < m) :
    (∀ ω : Fin m → Fin L,
        IsNonneg (clusterSample C B ω) ∧
        mass (clusterSample C B ω) = mass C ∧
        wsum (clusterSample C B ω) r = wsum C r ∧
        (clusterSample C B ω).support ⊆ C.support ∧
        (clusterSample C B ω).support.card ≤ 2 * m) ∧
      expect (fun s => t s / mass C) (clusterSample (m := m) C B) = C := by
  classical
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨fun ω => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x
    simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    exact mul_nonneg (div_nonneg hn.le hm'.le)
      (Finset.sum_nonneg fun b _ => (hB (ω b)).nonneg x)
  · rw [clusterSample, mass_smul, mass_finset_sum]
    simp only [(hB _).mass_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    field_simp
  · rw [clusterSample, wsum_smul, wsum_finset_sum]
    simp only [(hB _).cost_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  · intro x hx
    by_contra hxC
    apply Finsupp.mem_support_iff.mp hx
    simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
      Finset.sum_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero fun b _ => Finsupp.notMem_support_iff.mp
      fun h => hxC ((hB (ω b)).supp_sub h), mul_zero]
  · calc (clusterSample C B ω).support.card
        ≤ (Finset.univ.biUnion fun b => (B (ω b)).support).card := by
          apply Finset.card_le_card
          intro x hx
          rw [Finset.mem_biUnion]
          by_contra hno
          push Not at hno
          apply Finsupp.mem_support_iff.mp hx
          simp only [clusterSample, Finsupp.coe_smul, Finsupp.coe_finset_sum, Pi.smul_apply,
            Finset.sum_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero fun b _ => Finsupp.notMem_support_iff.mp (hno b
            (Finset.mem_univ b)), mul_zero]
      _ ≤ ∑ b, (B (ω b)).support.card := Finset.card_biUnion_le
      _ ≤ ∑ _b : Fin m, 2 := Finset.sum_le_sum fun b _ => (hB (ω b)).card_le
      _ = 2 * m := by simp [mul_comm]
  · have hp : ∑ s, t s / mass C = 1 := by rw [← Finset.sum_div, hsum, div_self hn.ne']
    have : expect (fun s => t s / mass C) (clusterSample (m := m) C B) =
        (mass C / m) • expect (m := m) (fun s => t s / mass C) (fun ω => ∑ b, B (ω b)) := by
      simp only [expect, clusterSample, Finset.smul_sum, smul_smul, mul_comm]
    rw [this, expect_sum_draws _ hp, smul_smul]
    have e : mass C / m * m = mass C := by field_simp
    rw [e, Finset.smul_sum]
    conv_rhs => rw [← hdec]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_smul]; congr 1; field_simp

theorem budget_sum_le {k : ℕ} (Φ : Fin k → ℝ) (hΦ : ∀ j, 0 ≤ Φ j) (hS : 0 < ∑ j, Φ j)
    {T : ℝ} (hT : 0 ≤ T) :
    (∑ j, (⌈T * Φ j / ∑ i, Φ i⌉₊ : ℝ)) ≤ T + k := by
  calc (∑ j, (⌈T * Φ j / ∑ i, Φ i⌉₊ : ℝ)) ≤ ∑ j, (T * Φ j / ∑ i, Φ i + 1) :=
        Finset.sum_le_sum fun j _ =>
          (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hT (hΦ j)) hS.le)).le
    _ = T + k := by
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
        field_simp
        simp

end CapCoreset
end

section
namespace CapCoreset

open Finset RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable abbrev genSub (V₀ : Submodule ℝ E) (T : Finset E) : Submodule ℝ E :=
  V₀ ⊔ Submodule.span ℝ (T : Set E)

instance genSub_fd (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    FiniteDimensional ℝ (genSub V₀ T) := by
  unfold genSub; infer_instance

instance genSub_hop (V₀ : Submodule ℝ E) [FiniteDimensional ℝ V₀] (T : Finset E) :
    (genSub V₀ T).HasOrthogonalProjection := inferInstance

end CapCoreset
end

section
namespace CapCoreset

open Finset

section packing

open MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

end packing

namespace PD83

variable {X : Type*} [PseudoMetricSpace X] (S : Finset X) (γ : ℝ) (H : ℕ)

end PD83

section proj
variable {d : ℕ}

end proj

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma Φ_pos (j : Fin A.κ) : 0 < A.Φ j := A.cost_pos j

lemma Φtot_pos_of (j : Fin A.κ) : 0 < A.Φtot :=
  lt_of_lt_of_le (A.Φ_pos j)
    (Finset.single_le_sum (fun i _ => (A.Φ_pos i).le) (Finset.mem_univ j))

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace RefClustering
variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

end RefClustering

namespace L72
variable {k : ℕ} {ιM : Type*}

end L72

namespace L94
variable {k κ z : ℕ} {ιM : Type*}

end L94

namespace A94

end A94

end CapCoreset
end

section
namespace CapCoreset
open Finset

namespace T55

end T55

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma t_nonneg (j : Fin A.κ) (l : Fin (A.L j)) : 0 ≤ A.t j l :=
  (A.selected_spec j).1 l

lemma t_sum (j : Fin A.κ) : ∑ l, A.t j l = mass (A.part j) :=
  (A.selected_spec j).2.2.1

lemma dec_sum (j : Fin A.κ) : ∑ l, A.t j l • A.B j l = A.part j := by
  have h := (A.selected_spec j).2.2.2
  have hn := (A.mass_pos j).ne'
  have h2 := congrArg (fun W => mass (A.part j) • W) h
  simp only [smul_sum, smul_smul] at h2
  rw [mul_inv_cancel₀ hn, one_smul] at h2
  rw [← h2]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  change A.t j l = mass (A.part j) * (A.t j l / mass (A.part j))
  field_simp

lemma m_pos' {T : ℝ} (hT : 0 < T) (j : Fin A.κ) : 0 < A.m T j :=
  Nat.ceil_pos.2 (div_pos (mul_pos hT (A.Φ_pos j)) (A.Φtot_pos_of j))

lemma cluster_props {T : ℝ} (hT : 0 < T) (j : Fin A.κ) :
    (∀ ω : Fin (A.m T j) → Fin (A.L j),
        IsNonneg (clusterSample (A.part j) (A.B j) ω) ∧
        mass (clusterSample (A.part j) (A.B j) ω) = mass (A.part j) ∧
        wsum (clusterSample (A.part j) (A.B j) ω) (A.rz j) = wsum (A.part j) (A.rz j) ∧
        (clusterSample (A.part j) (A.B j) ω).support ⊆ (A.part j).support ∧
        (clusterSample (A.part j) (A.B j) ω).support.card ≤ 2 * A.m T j) ∧
      expect (fun s => A.t j s / mass (A.part j))
        (clusterSample (m := A.m T j) (A.part j) (A.B j)) = A.part j :=
  prop_4_3 (A.part j) (A.nonneg j) (A.mass_pos j) (A.rz j) (A.t j) (A.B j) (A.t_nonneg j)
    (fun l => (A.selected_spec j).2.1 l) (A.t_sum j) (A.dec_sum j)
    (A.m_pos' hT j)

lemma sample_nonneg {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : IsNonneg (A.sample T ω) := fun x => by
  simp only [sample, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact add_nonneg (A.retained_nonneg x)
    (sum_nonneg fun j _ => ((A.cluster_props hT j).1 (ω j)).1 x)

lemma sample_mass {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : mass (A.sample T ω) = mass P := by
  conv_rhs => rw [← A.sum_eq]
  rw [sample, mass_add, mass_add, mass_finset_sum, mass_finset_sum]
  congr 1
  exact sum_congr rfl fun j _ => ((A.cluster_props hT j).1 (ω j)).2.1

end RefClustering

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k 1 P αref)

end RefClustering

namespace T55

lemma log3_gt : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]

lemma plog_ge_one {T : ℝ} (hT : 1 ≤ T) : 1 ≤ plog T := by
  have : Real.log 3 ≤ plog T := Real.log_le_log (by norm_num) (by linarith)
  linarith [log3_gt]

end T55

namespace T55

end T55

end CapCoreset
end

section
namespace CapCoreset

open Finset

section reduction

variable {X : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

end reduction

namespace RefC

variable {X : Type*} [MetricSpace X]

lemma optUncZ_nonneg (k z : ℕ) [NeZero k] (P : WSet X) (hP : IsNonneg P) :
    0 ≤ optUncZ k z P := by
  unfold optUncZ
  refine Real.iInf_nonneg fun C => ?_
  unfold uncCost wsum
  refine sum_nonneg fun x _ => mul_nonneg (hP x) ?_
  unfold dualF
  refine (le_inf'_iff _ _).2 fun i _ => ?_
  simp only [powCost, Pi.zero_apply, add_zero]
  positivity

omit [MetricSpace X] in
lemma wsum_mono_of_nonneg {W : WSet X} (hW : IsNonneg W) {f g : X → ℝ}
    (hfg : ∀ x ∈ W.support, f x ≤ g x) : wsum W f ≤ wsum W g :=
  sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (hfg x hx) (hW x)

lemma snap_le {k z : ℕ} [NeZero k] (P : WSet X) (hP : IsNonneg P) (hne : P.support.Nonempty)
    (C : Fin k → X) :
    ∃ C' : Fin k → X, (∀ i, C' i ∈ P.support) ∧
      uncCost P (powCost z C') ≤ 2 ^ z * uncCost P (powCost z C) := by
  choose C' hC' using fun i => Finset.exists_min_image P.support (fun y => dist y (C i)) hne
  refine ⟨C', fun i => (hC' i).1, ?_⟩
  unfold uncCost
  rw [show (2 : ℝ) ^ z * wsum P (dualF (powCost z C) 0) =
    wsum P (fun x => 2 ^ z * dualF (powCost z C) 0 x) by
      unfold wsum; rw [mul_sum]; exact sum_congr rfl fun x _ => by ring]
  refine wsum_mono_of_nonneg hP fun x hx => ?_
  obtain ⟨i0, -, hi0⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin k))
    (fun i => powCost z C x i + (0 : Fin k → ℝ) i)
  have e1 : dualF (powCost z C) 0 x = dist x (C i0) ^ z := by
    unfold dualF; rw [hi0]; simp [powCost]
  rw [e1]
  have h1 : dist x (C' i0) ≤ 2 * dist x (C i0) := by
    have h2 := (hC' i0).2 x hx
    have t := dist_triangle x (C i0) (C' i0)
    rw [dist_comm (C i0) (C' i0)] at t
    linarith
  calc dualF (powCost z C') 0 x ≤ powCost z C' x i0 + (0 : Fin k → ℝ) i0 :=
        Finset.inf'_le _ (mem_univ _)
    _ = dist x (C' i0) ^ z := by simp [powCost]
    _ ≤ (2 * dist x (C i0)) ^ z := pow_le_pow_left₀ dist_nonneg h1 z
    _ = 2 ^ z * dist x (C i0) ^ z := mul_pow _ _ _

lemma sum_equivFin {k : ℕ} (G : Finset (Fin k)) (f : Fin k → ℝ) :
    ∑ j : Fin G.card, f (G.equivFin.symm j : Fin k) = ∑ i ∈ G, f i := by
  rw [← Finset.sum_coe_sort G f]
  exact Equiv.sum_comp G.equivFin.symm (fun i : G => f i)

lemma sum_equivFin_ws {k : ℕ} (G : Finset (Fin k)) (f : Fin k → WSet X) :
    ∑ j : Fin G.card, f (G.equivFin.symm j : Fin k) = ∑ i ∈ G, f i := by
  rw [← Finset.sum_coe_sort G f]
  exact Equiv.sum_comp G.equivFin.symm (fun i : G => f i)

theorem exists_ref (k z : ℕ) [NeZero k] (P : WSet X) (hP : IsNonneg P) :
    ∃ A : RefClustering k z P (2 ^ z), size A.retained ≤ k := by
  classical
  rcases P.support.eq_empty_or_nonempty with he | hne
  · have hP0 : P = 0 := Finsupp.support_eq_empty.1 he
    refine ⟨{
      κ := 0, hκ := Nat.zero_le _, center := Fin.elim0, part := Fin.elim0,
      retained := 0, nonneg := fun j => j.elim0, retained_nonneg := fun _ => le_rfl,
      sum_eq := by simp [hP0], nearest := fun j => j.elim0, refc := id,
      refc_spec := fun j => j.elim0, mass_pos := fun j => j.elim0,
      cost_pos := fun j => j.elim0,
      approx := by simpa using mul_nonneg (by positivity : (0:ℝ) ≤ 2 ^ z) (optUncZ_nonneg k z P hP) }, ?_⟩
    simp [size]
  obtain ⟨x0, hx0⟩ := hne
  let F : (Fin k → P.support) → ℝ := fun C => uncCost P (powCost z (fun i => (C i : X)))
  obtain ⟨Cs, -, hCs⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin k → P.support)) F
    ⟨fun _ => ⟨x0, hx0⟩, mem_univ _⟩
  set C0 : Fin k → X := fun i => (Cs i : X) with hC0def
  have hC0 : uncCost P (powCost z C0) ≤ 2 ^ z * optUncZ k z P := by
    have h2 : (0 : ℝ) < 2 ^ z := by positivity
    have : uncCost P (powCost z C0) / 2 ^ z ≤ optUncZ k z P := by
      haveI : Nonempty (Fin k → X) := ⟨fun _ => x0⟩
      refine le_ciInf fun C => ?_
      obtain ⟨C', hC'm, hC'⟩ := snap_le (z := z) P hP ⟨x0, hx0⟩ C
      have := hCs (fun i => ⟨C' i, hC'm i⟩) (mem_univ _)
      rw [div_le_iff₀ h2]
      have e : F (fun i => ⟨C' i, hC'm i⟩) = uncCost P (powCost z C') := rfl
      linarith
    rwa [div_le_iff₀ h2, mul_comm] at this
  choose sel _ hsel using fun x => Finset.exists_min_image (Finset.univ : Finset (Fin k))
    (fun i => dist x (C0 i)) Finset.univ_nonempty
  set pc : Fin k → WSet X := fun i => P.filter (fun x => sel x = i) with hpc
  have pc_apply : ∀ i x, pc i x = if sel x = i then P x else 0 := fun i x =>
    Finsupp.filter_apply _ _ _
  have pc_nonneg : ∀ i, IsNonneg (pc i) := fun i x => by
    rw [pc_apply]; split_ifs
    · exact hP x
    · exact le_rfl
  have pc_supp : ∀ i x, x ∈ (pc i).support → sel x = i ∧ x ∈ P.support := fun i x hx => by
    rw [Finsupp.mem_support_iff, pc_apply] at hx
    split_ifs at hx with h
    · exact ⟨h, Finsupp.mem_support_iff.2 hx⟩
    · exact absurd rfl hx
  have pc_sum : ∑ i, pc i = P := by
    ext x
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, pc_apply]
    simp
  set cost : Fin k → ℝ := fun i => wsum (pc i) (fun x => dist x (C0 i) ^ z) with hcost
  have cost_nonneg : ∀ i, 0 ≤ cost i := fun i =>
    sum_nonneg fun x _ => mul_nonneg (pc_nonneg i x) (by positivity)
  set G : Finset (Fin k) := univ.filter (fun i => 0 < cost i) with hG
  set e : Fin G.card → Fin k := fun j => (G.equivFin.symm j : Fin k) with he
  have heG : ∀ j, 0 < cost (e j) := fun j => (Finset.mem_filter.1 (G.equivFin.symm j).2).2
  set R : WSet X := ∑ i ∈ univ.filter (fun i => ¬ 0 < cost i), pc i with hR
  refine ⟨{
    κ := G.card, hκ := ?_, center := fun j => C0 (e j), part := fun j => pc (e j),
    retained := R, nonneg := fun j => pc_nonneg (e j), retained_nonneg := ?_,
    sum_eq := ?_, nearest := ?_, refc := fun x => C0 (sel x), refc_spec := ?_,
    mass_pos := ?_, cost_pos := heG, approx := ?_ }, ?_⟩
  · exact (Finset.card_le_univ G).trans (by simp)
  · intro x
    rw [hR, Finsupp.coe_finsetSum, Finset.sum_apply]
    exact sum_nonneg fun i _ => pc_nonneg i x
  · show R + ∑ j : Fin G.card, pc (G.equivFin.symm j : Fin k) = P
    rw [sum_equivFin_ws G pc, hR, Finset.sum_filter_not_add_sum_filter, pc_sum]
  · intro j x hx i
    have := (pc_supp _ _ hx).1
    show dist x (C0 (e j)) ≤ dist x (C0 (e i))
    rw [← this]; exact hsel x (e i) (mem_univ _)
  · intro j x hx
    show C0 (sel x) = C0 (e j)
    rw [(pc_supp _ _ hx).1]
  · intro j
    have hc := heG j
    show 0 < mass (pc (e j))
    rw [mass_eq_sum]
    have hne : (pc (e j)).support.Nonempty := by
      rcases (pc (e j)).support.eq_empty_or_nonempty with h | h
      · exfalso
        have : cost (e j) = 0 := by simp only [hcost, wsum, h, sum_empty]
        linarith
      · exact h
    exact Finset.sum_pos (fun x hx => lt_of_le_of_ne (pc_nonneg _ x)
      (Ne.symm (Finsupp.mem_support_iff.1 hx))) hne
  · show ∑ j : Fin G.card, cost (G.equivFin.symm j : Fin k) ≤ 2 ^ z * optUncZ k z P
    rw [sum_equivFin G cost]
    refine le_trans ?_ hC0
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => cost_nonneg i)) ?_
    have hcs : ∀ i, cost i = ∑ x ∈ P.support, pc i x * dist x (C0 i) ^ z := fun i =>
      wsum_eq_sum_of_subset _ _ (fun x hx => (pc_supp i x hx).2)
    simp only [hcs]
    rw [Finset.sum_comm]
    unfold uncCost wsum
    refine sum_le_sum fun x _ => ?_
    have h1 : ∑ i, pc i x * dist x (C0 i) ^ z = P x * dist x (C0 (sel x)) ^ z := by
      simp only [pc_apply, ite_mul, zero_mul]
      simp
    rw [h1]
    refine mul_le_mul_of_nonneg_left ?_ (hP x)
    unfold dualF
    refine (le_inf'_iff _ _).2 fun i _ => ?_
    simp only [powCost, Pi.zero_apply, add_zero]
    exact pow_le_pow_left₀ dist_nonneg (hsel x i (mem_univ _)) z
  · show R.support.card ≤ k
    refine le_trans (Finset.card_le_card (t := univ.image C0) ?_) (Finset.card_image_le.trans (by simp))
    intro x hx
    rw [Finsupp.mem_support_iff, hR, Finsupp.coe_finsetSum, Finset.sum_apply] at hx
    obtain ⟨i, hi, hix⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    have hc0 : cost i = 0 := le_antisymm (not_lt.1 (Finset.mem_filter.1 hi).2) (cost_nonneg i)
    have hxs : x ∈ (pc i).support := Finsupp.mem_support_iff.2 hix
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ =>
      mul_nonneg (pc_nonneg i y) (by positivity))).1 hc0 x hxs
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hix
    · have h0 : dist x (C0 i) = 0 := by
        first | exact pow_eq_zero h | exact pow_eq_zero_iff_of_ne_zero h | exact eq_zero_of_pow_eq_zero h
      have := dist_eq_zero.1 h0
      exact Finset.mem_image.2 ⟨i, mem_univ _, this.symm⟩

end RefC

namespace RefClustering

variable {X : Type*} [PseudoMetricSpace X] {k z : ℕ} [NeZero k] {P : WSet X} {αref : ℝ}
  (A : RefClustering k z P αref)

lemma P_apply (x : X) : P x = A.retained x + ∑ j, A.part j x := by
  conv_lhs => rw [← A.sum_eq]
  simp [Finsupp.coe_finsetSum]

lemma retained_supp : A.retained.support ⊆ P.support := fun x hx => by
  rw [Finsupp.mem_support_iff] at hx ⊢
  have h1 := A.retained_nonneg x
  have h2 : 0 ≤ ∑ j, A.part j x := sum_nonneg fun j _ => A.nonneg j x
  rw [A.P_apply]; intro h; exact hx (by linarith)

lemma part_supp (j : Fin A.κ) : (A.part j).support ⊆ P.support := fun x hx => by
  rw [Finsupp.mem_support_iff] at hx ⊢
  have h1 := A.retained_nonneg x
  have h3 : A.part j x ≤ ∑ i, A.part i x :=
    single_le_sum (fun i _ => A.nonneg i x) (mem_univ j)
  have h4 := A.nonneg j x
  rw [A.P_apply]; intro h; exact hx (by linarith)

open Classical in
lemma sample_supp_sub {T : ℝ} (ω : A.Ω T) : (A.sample T ω).support ⊆ A.retained.support ∪
    univ.biUnion (fun j => (clusterSample (A.part j) (A.B j) (ω j)).support) := by
  classical
  intro x hx
  unfold sample at hx
  rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
  · exact mem_union_left _ h
  · exact mem_union_right _ (Finsupp.support_finsetSum h)

lemma sample_supp {T : ℝ} (hT : 0 < T) (ω : A.Ω T) : (A.sample T ω).support ⊆ P.support := by
  classical
  intro x hx
  rcases Finset.mem_union.1 (A.sample_supp_sub ω hx) with h | h
  · exact A.retained_supp h
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 h
    exact A.part_supp j (((A.cluster_props hT j).1 (ω j)).2.2.2.1 hj)

lemma sample_size {T : ℝ} (hT : 0 < T) (ω : A.Ω T) :
    (size (A.sample T ω) : ℝ) ≤ size A.retained + 2 * (T + k) := by
  classical
  have h2 : size (A.sample T ω) ≤ size A.retained + ∑ j, 2 * A.m T j := by
    unfold size
    refine (card_le_card (A.sample_supp_sub ω)).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact card_biUnion_le.trans
      (sum_le_sum fun j _ => ((A.cluster_props hT j).1 (ω j)).2.2.2.2)
  have hk : (A.κ : ℝ) ≤ k := by exact_mod_cast A.hκ
  have h3 : (∑ j, (A.m T j : ℝ)) ≤ T + k := by
    rcases Nat.eq_zero_or_pos A.κ with h0 | h0
    · have : IsEmpty (Fin A.κ) := by rw [h0]; infer_instance
      rw [Finset.univ_eq_empty, sum_empty]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    · have hb := budget_sum_le A.Φ (fun j => (A.Φ_pos j).le) (A.Φtot_pos_of ⟨0, h0⟩) hT.le
      calc (∑ j, (A.m T j : ℝ)) = ∑ j, (⌈T * A.Φ j / ∑ i, A.Φ i⌉₊ : ℝ) := rfl
        _ ≤ T + A.κ := hb
        _ ≤ T + k := by linarith
  have h4 : (size (A.sample T ω) : ℝ) ≤ size A.retained + ∑ j, 2 * (A.m T j : ℝ) := by
    exact_mod_cast h2
  rw [← mul_sum] at h4
  linarith

end RefClustering

namespace Hd

end Hd

namespace Hd

lemma plog_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ plog u :=
  Real.log_nonneg (by linarith)

lemma solve_T_gen {A n : ℝ} (hA : 1 ≤ A) (hn : 0 ≤ n) :
    plog (A * ((4 * (n + 2)) ^ 2 * plog A) ^ n) ≤ (4 * (n + 2)) ^ 2 * plog A := by
  set K : ℝ := (4 * (n + 2)) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have hL1 := T55.plog_ge_one hA
  have hLd : plog A = Real.log (2 + A) := rfl
  have hL2 : plog A ≤ 2 + A := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 + A by linarith); rw [hLd]; linarith
  have hA2 : (0:ℝ) < 2 + A := by linarith
  have h1 : (K * plog A) ^ n ≤ K ^ n * (2 + A) ^ n := by
    rw [← Real.mul_rpow (by linarith) (by linarith)]
    exact Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hL2 (by linarith)) hn
  have hKn : 1 ≤ K ^ n := Real.one_le_rpow hK1 hn
  have hAn : 1 ≤ (2 + A) ^ n := Real.one_le_rpow (by linarith) hn
  have hKA : 1 ≤ K ^ n * (2 + A) ^ n := one_le_mul_of_one_le_of_one_le hKn hAn
  have key : 2 + A * (K * plog A) ^ n ≤ 3 * K ^ n * (2 + A) ^ (n + 1) := by
    rw [Real.rpow_add hA2, Real.rpow_one]
    have h2 : A * (K * plog A) ^ n ≤ (2 + A) * (K ^ n * (2 + A) ^ n) :=
      mul_le_mul (by linarith) h1 (by positivity) (by linarith)
    have h3 : 1 ≤ (2 + A) * (K ^ n * (2 + A) ^ n) := by nlinarith only [hKA, hA]
    have e : 3 * K ^ n * ((2 + A) ^ n * (2 + A)) = 3 * ((2 + A) * (K ^ n * (2 + A) ^ n)) := by
      ring
    rw [e]; linarith
  have hlogK : Real.log K ≤ 8 * (n + 2) := by
    rw [hK, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 * (n + 2) by linarith)
    push_cast; linarith
  have hlogK0 : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hlog3 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num); linarith
  have hlog30 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  set M : ℝ := Real.log 3 + n * Real.log K with hM
  have hM0 : 0 ≤ M := by positivity
  have hMK : M + n + 1 ≤ K := by
    have : n * Real.log K ≤ n * (8 * (n + 2)) := mul_le_mul_of_nonneg_left hlogK hn
    rw [hK]; nlinarith only [this, hlog3, hn]
  have hML : M ≤ M * plog A := le_mul_of_one_le_right hM0 hL1
  have hfin : (M + n + 1) * plog A ≤ K * plog A := mul_le_mul_of_nonneg_right hMK (by linarith)
  calc plog (A * (K * plog A) ^ n) = Real.log (2 + A * (K * plog A) ^ n) := rfl
    _ ≤ Real.log (3 * K ^ n * (2 + A) ^ (n + 1)) := Real.log_le_log (by positivity) key
    _ = M + (n + 1) * plog A := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
          Real.log_rpow (by linarith), Real.log_rpow hA2, hLd, hM]
    _ ≤ K * plog A := by nlinarith only [hML, hfin]

end Hd

section Embed

variable {Y : Type*} {ι : Type*} [Fintype ι] [Nonempty ι]

lemma capCost_mono {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    {D D' : Y → ι → ℝ} (hD : ∀ x ∈ W.support, ∀ i, D x i ≤ D' x i) :
    capCost W D h ≤ capCost W D' h := by
  obtain ⟨a, ha, hac⟩ := capCost_attained hW hh D'
  rw [← hac]
  refine (capCost_le ha D).trans ?_
  unfold assignCost
  exact sum_le_sum fun x hx => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hD x hx i) (ha.nonneg x i)

lemma capCost_smul {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    (D : Y → ι → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    capCost W (fun x i => c * D x i) h = c * capCost W D h := by
  obtain ⟨a, ha, hac⟩ := capCost_attained hW hh D
  obtain ⟨a', ha', hac'⟩ := capCost_attained hW hh (fun x i => c * D x i)
  have e : ∀ b, assignCost W (fun x i => c * D x i) b = c * assignCost W D b := fun b => by
    unfold assignCost; rw [mul_sum]
    exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
  apply le_antisymm
  · rw [← hac, ← e]; exact capCost_le ha _
  · rw [← hac', e]; exact mul_le_mul_of_nonneg_left (capCost_le ha' D) hc

lemma capCost_nonneg' {W : WSet Y} (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h)
    {D : Y → ι → ℝ} (hD : ∀ x i, 0 ≤ D x i) : 0 ≤ capCost W D h := by
  refine le_trans ?_ (dualObj_le_capCost hW hh D 0)
  unfold dualObj
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, sub_zero]
  refine wsum_nonneg hW fun x _ => ?_
  unfold dualF
  exact (le_inf'_iff _ _).2 fun i _ => by simpa using hD x i

end Embed

lemma powCost_nonneg' {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} (C : Fin k → Y) :
    ∀ x i, 0 ≤ powCost z C x i := fun x i => by unfold powCost; positivity

namespace Hd

lemma plog_pow_y {c x y : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) (hx0 : 0 ≤ x)
    (hx : x ≤ y ^ n) (hy : 2 ≤ y) : plog (c * x) ≤ (Real.log (c + 1) + n) * plog y := by
  have hpl := T55.plog_ge_one (by linarith : (1:ℝ) ≤ y)
  have h0 : c * x ≤ c * (2 + y) ^ n :=
    mul_le_mul_of_nonneg_left (hx.trans (pow_le_pow_left₀ (by linarith) (by linarith) n)) hc
  have h2 : (2 + y) ≤ (2 + y) ^ n := by
    calc (2 + y) = (2 + y) ^ 1 := (pow_one _).symm
      _ ≤ (2 + y) ^ n := pow_le_pow_right₀ (by linarith) hn
  have h1 : 2 + c * x ≤ (c + 1) * (2 + y) ^ n := by nlinarith only [h0, h2, hy]
  have hlc : 0 ≤ Real.log (c + 1) := Real.log_nonneg (by linarith)
  calc plog (c * x) = Real.log (2 + c * x) := rfl
    _ ≤ Real.log ((c + 1) * (2 + y) ^ n) := Real.log_le_log (by positivity) h1
    _ = Real.log (c + 1) + n * plog y := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; rfl
    _ ≤ _ := by nlinarith only [hpl, hlc]

end Hd

end CapCoreset
end

section
namespace CapCoreset

open Finset

namespace Pw

lemma combine19 {VP VQ WP WQ ε δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ ε / 10) (hε : 0 < ε)
    (hε2 : ε < 1 / 2) (hVP : 0 ≤ VP) (hVQ : 0 ≤ VQ)
    (hP1 : (1 - δ) * VP ≤ WP) (hP2 : WP ≤ (1 + δ) * VP)
    (hQ1 : (1 - δ) * VQ ≤ WQ) (hQ2 : WQ ≤ (1 + δ) * VQ)
    (hW : |WQ - WP| ≤ ε / 3 * WP) : |VQ - VP| ≤ ε * VP := by
  rw [abs_le] at hW ⊢
  have hWP : 0 ≤ WP := le_trans (mul_nonneg (by linarith) hVP) hP1
  constructor
  ·
    have h1 : (1 - ε / 3) * WP ≤ WQ := by linarith [hW.1]
    have h2 : (1 - ε / 3) * ((1 - δ) * VP) ≤ (1 - ε / 3) * WP :=
      mul_le_mul_of_nonneg_left hP1 (by linarith)
    have h3 : (1 - ε) * (1 + δ) * VP ≤ (1 - ε / 3) * (1 - δ) * VP := by
      apply mul_le_mul_of_nonneg_right _ hVP
      nlinarith only [hδ0, hδ, hε]
    have h4 : (1 + δ) * ((1 - ε) * VP) ≤ (1 + δ) * VQ := by nlinarith only [h1, h2, h3, hQ2]
    have := le_of_mul_le_mul_left h4 (by linarith)
    linarith
  · have h1 : WQ ≤ (1 + ε / 3) * WP := by linarith [hW.2]
    have h2 : (1 + ε / 3) * WP ≤ (1 + ε / 3) * ((1 + δ) * VP) :=
      mul_le_mul_of_nonneg_left hP2 (by linarith)
    have h3 : (1 + ε / 3) * (1 + δ) * VP ≤ (1 + ε) * (1 - δ) * VP := by
      apply mul_le_mul_of_nonneg_right _ hVP
      nlinarith only [hδ0, hδ, hε, hε2]
    have h4 : (1 - δ) * VQ ≤ (1 - δ) * ((1 + ε) * VP) := by nlinarith only [h1, h2, h3, hQ1]
    have := le_of_mul_le_mul_left h4 (by linarith)
    linarith

end Pw

lemma capCost_rel {Y : Type*} {ι : Type*} [Fintype ι] [Nonempty ι] {W : WSet Y}
    (hW : IsNonneg W) {h : ι → ℝ} (hh : IsLoad W h) {D D' : Y → ι → ℝ} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1)
    (hlo : ∀ x i, (1 - δ) * D x i ≤ D' x i) (hhi : ∀ x i, D' x i ≤ (1 + δ) * D x i) :
    (1 - δ) * capCost W D h ≤ capCost W D' h ∧ capCost W D' h ≤ (1 + δ) * capCost W D h := by
  constructor
  · rw [← capCost_smul hW hh D (by linarith)]
    exact capCost_mono hW hh fun x _ i => hlo x i
  · rw [← capCost_smul hW hh D (by linarith : (0:ℝ) ≤ 1 + δ)]
    exact capCost_mono hW hh fun x _ i => hhi x i

lemma uncCost_rel {Y : Type*} {ι : Type*} [Fintype ι] [Nonempty ι] {W : WSet Y}
    (hW : IsNonneg W) {D D' : Y → ι → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hlo : ∀ x i, a * D x i ≤ D' x i) : a * uncCost W D ≤ uncCost W D' := by
  unfold uncCost
  rw [← wsum_fsmul]
  refine wsum_mono hW fun x _ => ?_
  unfold dualF
  refine (le_inf'_iff _ _).2 fun i _ => ?_
  have := Finset.inf'_le (fun i => D x i + (0 : ι → ℝ) i) (mem_univ i)
  simp only [Pi.zero_apply, add_zero] at this ⊢
  exact (mul_le_mul_of_nonneg_left this ha).trans (hlo x i)

lemma optUncZ_le {Y : Type*} [PseudoMetricSpace Y] {k z : ℕ} [NeZero k] {P : WSet Y}
    (hP : IsNonneg P) (C : Fin k → Y) : optUncZ k z P ≤ uncCost P (powCost z C) := by
  refine ciInf_le ⟨0, ?_⟩ C
  rintro _ ⟨C', rfl⟩
  exact wsum_nonneg hP fun x _ => (le_inf'_iff _ _).2 fun i _ => by
    simp only [powCost, Pi.zero_apply, add_zero]; positivity

open Classical in
set_option maxHeartbeats 4000000 in

theorem powers_of_family (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) (c Rz Mz : ℝ)
    (hc : 0 ≤ c) (hRz : 1 ≤ Rz) (hMz : 1 ≤ Mz) :
    ∃ Kf : ℝ, 0 < Kf ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ) [NeZero k] (P : WSet X),
      IsNonneg P → ∀ (B ε : ℝ), (k : ℝ) ≤ B → 0 < ε → ε < 1 / 2 →
      ∀ D : RefClustering k z P (2 ^ z) → (Fin k → X) → X → Fin k → ℝ,
      (∀ A C x i, 0 ≤ D A C x i) →
      (∀ A C x i, (1 - ε / 10) * powCost z C x i ≤ D A C x i ∧
        D A C x i ≤ (1 + ε / 10) * powCost z C x i) →
      (∀ (A : RefClustering k z P (2 ^ z)) (T : ℝ) (ω ω' : A.Ω T) C β, 1 ≤ T →
        ∑ s, (A.errVec T (ε / Mz) ω ω' (D A C) β s) ^ 2 ≤ Rz ^ 2) →
      (∀ (A : RefClustering k z P (2 ^ z)) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α →
        α ≤ 1 → ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.gVecs T (ε / Mz) (D A) ω ω') α N ∧
          Real.log N.card ≤ B * plog ((T + k) * k / (α * (ε / Mz))) ^ c / α ^ 2) →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ Kf * (B * ε⁻¹ ^ z) * plog (B / ε) ^ (c + 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, z = m + 2 := ⟨z - 2, by omega⟩
  have hzm : m + 2 - 2 = m := by omega
  have hαM : (1:ℝ) ≤ 2 ^ (m + 2 + 1) := one_le_pow₀ (by norm_num)
  obtain ⟨C55, hC55, h55⟩ := framework_gen hDudley (2 ^ (m + 2 + 1)) hαM
  set n : ℝ := c + 2 with hn
  have hn0 : 0 ≤ n := by linarith
  set K : ℝ := (4 * (n + 2)) ^ 2 with hK
  have hK1 : 1 ≤ K := by rw [hK]; nlinarith
  have h9c : 1 ≤ (9:ℝ) ^ c := Real.one_le_rpow (by norm_num) hc
  have hMm : 1 ≤ Mz ^ m := one_le_pow₀ hMz
  set c0 : ℝ := 18 * (C55 + 1) * Rz ^ 2 * Mz ^ m * 9 ^ c + Mz with hc0def
  have hc0a : 0 ≤ 18 * (C55 + 1) * Rz ^ 2 * Mz ^ m * 9 ^ c := by positivity
  have hc0 : Mz ≤ c0 := by rw [hc0def]; linarith
  have hc01 : 1 ≤ c0 := le_trans hMz hc0
  set c2 : ℝ := Real.log (c0 + 1) + ((m + 2 : ℕ) : ℝ) with hc2def
  have hc2 : 1 ≤ c2 := by
    have := Real.log_nonneg (show (1:ℝ) ≤ c0 + 1 by linarith)
    have : (1:ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    linarith
  set Kf : ℝ := 5 * c0 * K ^ n * c2 ^ n with hKf
  have hKn : 0 ≤ K ^ n := by positivity
  have hc2n : 0 ≤ c2 ^ n := by positivity
  refine ⟨Kf, by positivity, ?_⟩
  intro X _ k _ P hP B ε hkB hε hε2 D hD0 hDrel hDvar hDcov
  obtain ⟨A, hAret⟩ := RefC.exists_ref k (m + 2) P hP
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne k)
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hB1 : 1 ≤ B := le_trans hk1 hkB
  have hei : 2 < ε⁻¹ := by
    rw [show (2:ℝ) = (1/2)⁻¹ by norm_num]; exact inv_strictAnti₀ hε hε2
  have hei1 : 1 ≤ ε⁻¹ := by linarith
  have hez : ε⁻¹ ≤ ε⁻¹ ^ (m + 2) := le_self_pow₀ hei1 (by omega)
  set x : ℝ := B * ε⁻¹ ^ (m + 2) with hx
  set y : ℝ := B / ε with hy
  have hyx : y = B * ε⁻¹ := by rw [hy, div_eq_mul_inv]
  have hy2 : 2 ≤ y := by rw [hyx]; nlinarith only [hB1, hei]
  have hxy : x ≤ y ^ (m + 2) := by
    rw [hyx, hx, mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hB1 (by omega)) (by positivity)
  have hxe : ε⁻¹ ^ (m + 2) ≤ x := by rw [hx]; nlinarith only [hB1, hez, hei1]
  have hxk : (k:ℝ) ≤ x := by
    rw [hx]; have := one_le_pow₀ (n := m + 2) hei1
    nlinarith only [hkB, this, hB1]
  have hx1 : 1 ≤ x := le_trans hk1 hxk
  set A0 : ℝ := c0 * x with hA0
  have hA0x : x ≤ A0 := by rw [hA0]; nlinarith only [hc01, hx1]
  have hA01 : 1 ≤ A0 := le_trans hx1 hA0x
  have hA0e : Mz * ε⁻¹ ≤ A0 := by
    rw [hA0]
    have : ε⁻¹ ≤ x := le_trans hez hxe
    nlinarith only [hc0, this, hMz, hx1, hei1]
  have hpA := T55.plog_ge_one hA01
  set T : ℝ := A0 * (K * plog A0) ^ n with hTdef
  have hKL : 1 ≤ K * plog A0 := one_le_mul_of_one_le_of_one_le hK1 hpA
  have hcube : 1 ≤ (K * plog A0) ^ n := Real.one_le_rpow hKL hn0
  have hTA : A0 ≤ T := by rw [hTdef]; nlinarith only [hcube, hA01]
  have hkT : (k:ℝ) ≤ T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hpT := T55.plog_ge_one hT1
  have hsolve : plog T ≤ K * plog A0 := Hd.solve_T_gen hA01 hn0
  have hT3 : A0 * plog T ^ n ≤ T := by
    rw [hTdef]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hsolve hn0) (by linarith)
  set η : ℝ := ε / Mz with hη
  have hη0 : 0 < η := by positivity
  have hηi : η⁻¹ = Mz * ε⁻¹ := by rw [hη]; field_simp
  have hηT : η⁻¹ ≤ T := by rw [hηi]; linarith
  set Λ : ℝ := (9 * plog T) ^ c with hΛ
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow (by linarith) hc
  have hΛe : Λ * plog T ^ 2 = 9 ^ c * plog T ^ n := by
    rw [hΛ, Real.mul_rpow (by norm_num) (by linarith), hn, Real.rpow_add (by linarith),
      Real.rpow_two]
    ring

  have hbud : C55 * Rz ^ 2 * (B * Λ) * (ε / 3)⁻¹ ^ 2 * plog T ^ 2 ≤ T * η ^ (m + 2 - 2) := by
    rw [hzm]
    have hηm : η ^ m * (Mz ^ m * ε⁻¹ ^ (m + 2)) = ε⁻¹ ^ 2 := by
      have hηM : η * Mz * ε⁻¹ = 1 := by rw [hη]; field_simp
      calc η ^ m * (Mz ^ m * ε⁻¹ ^ (m + 2)) = (η * Mz * ε⁻¹) ^ m * ε⁻¹ ^ 2 := by
            rw [pow_add]; ring
        _ = ε⁻¹ ^ 2 := by rw [hηM, one_pow, one_mul]
    have e1 : C55 * Rz ^ 2 * (B * Λ) * (ε / 3)⁻¹ ^ 2 * plog T ^ 2 =
        (9 * C55 * Rz ^ 2 * 9 ^ c) * B * (η ^ m * (Mz ^ m * ε⁻¹ ^ (m + 2))) * plog T ^ n := by
      rw [hηm]
      have : (ε / 3)⁻¹ = 3 * ε⁻¹ := by field_simp
      rw [this]
      linear_combination (9 * C55 * Rz ^ 2 * B * ε⁻¹ ^ 2) * hΛe
    have e2 : A0 * plog T ^ n * η ^ m = (18 * (C55 + 1) * Rz ^ 2 * 9 ^ c) * B *
        (η ^ m * (Mz ^ m * ε⁻¹ ^ (m + 2))) * plog T ^ n + Mz * x * plog T ^ n * η ^ m := by
      rw [hA0, hc0def, hx]; ring
    have hpos : 0 ≤ B * (η ^ m * (Mz ^ m * ε⁻¹ ^ (m + 2))) * plog T ^ n := by positivity
    have hpos2 : 0 ≤ Mz * x * plog T ^ n * η ^ m := by positivity
    have hle : 9 * C55 * Rz ^ 2 * 9 ^ c ≤ 18 * (C55 + 1) * Rz ^ 2 * 9 ^ c := by
      have : 0 ≤ Rz ^ 2 * 9 ^ c := by positivity
      nlinarith only [this, hC55]
    have h3 : A0 * plog T ^ n * η ^ m ≤ T * η ^ m :=
      mul_le_mul_of_nonneg_right hT3 (by positivity)
    rw [e1]
    have := mul_le_mul_of_nonneg_right hle hpos
    nlinarith only [this, e2, hpos2, h3]

  have hcov : ∀ (ω ω' : A.Ω T) (α : ℝ), 0 < α → (4 * T)⁻¹ ≤ α ^ 2 → α ≤ 1 →
      ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.gVecs T η (D A) ω ω') α N ∧
        Real.log N.card ≤ B * Λ / α ^ 2 := by
    intro ω ω' α hα0 hα hα1
    obtain ⟨N, hN, hNc⟩ := hDcov A T ω ω' α hT1 hα0 hα1
    refine ⟨N, hN, hNc.trans ?_⟩
    have hTk : 0 < T + k := by linarith
    have hinv : α⁻¹ ≤ 2 * (T + k) := by
      by_contra hcon
      push_neg at hcon
      have h1 : (2 * (T + k)) * (2 * (T + k)) < α⁻¹ * α⁻¹ :=
        mul_lt_mul'' hcon hcon (by positivity) (by positivity)
      have h2 : (α ^ 2)⁻¹ ≤ ((4 * T)⁻¹)⁻¹ := inv_anti₀ (by positivity) hα
      rw [inv_inv] at h2
      have h3 : α⁻¹ * α⁻¹ = (α ^ 2)⁻¹ := by rw [sq, mul_inv]
      nlinarith only [h1, h2, h3, hT1, hk1]
    have harg : 2 + (T + k) * k / (α * η) ≤ 64 * (2 + T) ^ 4 := by
      rw [div_eq_mul_inv, mul_inv]
      have : (k:ℝ) ≤ T + k := by linarith
      have h1 : (T + k) * k * (α⁻¹ * η⁻¹) ≤ (T + k) * (T + k) * (2 * (T + k) * (T + k)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left this (by positivity)) _ (by positivity)
          (by positivity)
        exact mul_le_mul hinv (by linarith) (by positivity) (by positivity)
      have h2 : 1 ≤ (T + k) ^ 4 := one_le_pow₀ (by linarith)
      have h3 : (T + k) ^ 4 ≤ (2 * (2 + T)) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
      have e : (2 * (2 + T)) ^ 4 = 16 * (2 + T) ^ 4 := by ring
      nlinarith only [h1, h2, h3, e]
    have hpl : plog ((T + k) * k / (α * η)) ≤ 9 * plog T := by
      calc plog ((T + k) * k / (α * η)) = Real.log (2 + (T + k) * k / (α * η)) := rfl
        _ ≤ Real.log (64 * (2 + T) ^ 4) := Real.log_le_log (by positivity) harg
        _ = 6 * Real.log 2 + 4 * plog T := by
            rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
              show (64:ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
            simp only [plog]; push_cast; ring
        _ ≤ 9 * plog T := by have := Real.log_two_lt_d9; nlinarith only [this, hpT]
    have hpl0 : 0 ≤ plog ((T + k) * k / (α * η)) := Hd.plog_nonneg (by positivity)
    have := Real.rpow_le_rpow hpl0 hpl hc
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left this (by linarith))
      (by positivity)

  by_cases hκ : A.κ = 0
  · haveI : IsEmpty (Fin A.κ) := ⟨fun j => by have := j.isLt; omega⟩
    have hPr : P = A.retained := by
      conv_lhs => rw [← A.sum_eq]
      simp
    refine ⟨P, ⟨hP, rfl, fun C h hh => ?_⟩, subset_rfl, ?_⟩
    · rw [sub_self, abs_zero]
      exact mul_nonneg hε.le (capCost_nonneg' hP hh (powCost_nonneg' (z := m + 2) C))
    · have : (size P : ℝ) ≤ k := by rw [congrArg size hPr]; exact_mod_cast hAret
      have : (5:ℝ) * T ≤ Kf * x * plog y ^ n := by
        have hpl := Hd.plog_pow_y (c := c0) (n := m + 2) (by omega) (by linarith) (by linarith)
          hxy hy2
        rw [← hA0, ← hc2def] at hpl
        have h1 : plog A0 ^ n ≤ (c2 * plog y) ^ n := Real.rpow_le_rpow (by linarith) hpl hn0
        rw [Real.mul_rpow (by linarith) (Hd.plog_nonneg (by linarith))] at h1
        have e : 5 * T = 5 * c0 * K ^ n * x * plog A0 ^ n := by
          rw [hTdef, hA0, Real.mul_rpow (by linarith) (by linarith)]; ring
        have e2 : Kf * x * plog y ^ n = 5 * c0 * K ^ n * x * (c2 ^ n * plog y ^ n) := by
          rw [hKf]; ring
        rw [e, e2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
  have hκpos : 0 < A.κ := Nat.pos_of_ne_zero hκ
  have hΦ := A.Φtot_pos_of ⟨0, hκpos⟩
  have hΦle : A.Φtot ≤ 2 ^ (m + 2) * optUncZ k (m + 2) P := A.approx
  set OPT : ℝ := optUncZ k (m + 2) P / 2 with hOPT
  have hOPT0 : 0 < OPT := by
    have : 0 < optUncZ k (m + 2) P := by
      by_contra h; push_neg at h
      have : (2:ℝ) ^ (m + 2) * optUncZ k (m + 2) P ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) h
      linarith
    positivity
  have hΦle' : A.Φtot ≤ 2 ^ (m + 2 + 1) * OPT := by
    have e : (2:ℝ) ^ (m + 2 + 1) * OPT = 2 ^ (m + 2) * optUncZ k (m + 2) P := by
      rw [hOPT, pow_succ]; ring
    linarith
  have hOPTle : ∀ C, OPT ≤ uncCost P (D A C) := by
    intro C
    have h1 := uncCost_rel hP (D := powCost (m + 2) C) (D' := D A C) (a := 1 - ε / 10)
      (by linarith) (fun x i => (hDrel A C x i).1)
    have h2 := optUncZ_le (z := m + 2) hP C
    have h3 : 0 ≤ uncCost P (powCost (m + 2) C) :=
      wsum_nonneg hP fun x _ => (le_inf'_iff _ _).2 fun i _ => by
        simp only [powCost, Pi.zero_apply, add_zero]; positivity
    have h4 : uncCost P (powCost (m + 2) C) / 2 ≤ (1 - ε / 10) * uncCost P (powCost (m + 2) C) := by
      nlinarith only [h3, hε2]
    rw [hOPT]; linarith
  have hprob := h55 X k (m + 2) P (2 ^ (m + 2)) A (D A) Rz B Λ (ε / 3) η T OPT hP (hD0 A) hRz hB1
    hΛ1 (by positivity) (by linarith) hη0 hOPT0 hOPTle hΦle' hT1 hkT hbud
    (fun ω ω' C β => hDvar A T ω ω' C β hT1) hcov
  obtain ⟨ω, hω⟩ : (Finset.univ.filter (fun ω => ∀ (C : Fin k → X) (h : Fin k → ℝ),
      IsLoad P h → |capCost (A.sample T ω) (D A C) h - capCost P (D A C) h| ≤
        ε / 3 * capCost P (D A C) h)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, sum_empty] at hprob
    norm_num at hprob
  have hgood := (Finset.mem_filter.1 hω).2
  have hQn := A.sample_nonneg hT0 ω
  have hQm := A.sample_mass hT0 ω
  refine ⟨A.sample T ω, ⟨hQn, hQm, fun C h hh => ?_⟩, A.sample_supp hT0 ω, ?_⟩
  · have hhQ : IsLoad (A.sample T ω) h := ⟨hh.1, hh.2.trans hQm.symm⟩
    obtain ⟨p1, p2⟩ := capCost_rel hP hh (D := powCost (m + 2) C) (D' := D A C)
      (δ := ε / 10) (by positivity) (by linarith) (fun x i => (hDrel A C x i).1) (fun x i => (hDrel A C x i).2)
    obtain ⟨q1, q2⟩ := capCost_rel hQn hhQ (D := powCost (m + 2) C) (D' := D A C)
      (δ := ε / 10) (by positivity) (by linarith) (fun x i => (hDrel A C x i).1) (fun x i => (hDrel A C x i).2)
    exact Pw.combine19 (by positivity) le_rfl hε hε2
      (capCost_nonneg' hP hh (powCost_nonneg' C)) (capCost_nonneg' hQn hhQ (powCost_nonneg' C))
      p1 p2 q1 q2 (hgood C h hh)
  · have hsz := A.sample_size hT0 ω
    have hret : (size A.retained : ℝ) ≤ k := by exact_mod_cast hAret
    have h5 : (size (A.sample T ω) : ℝ) ≤ 5 * T := by linarith
    have hpl := Hd.plog_pow_y (c := c0) (n := m + 2) (by omega) (by linarith) (by linarith)
      hxy hy2
    rw [← hA0, ← hc2def] at hpl
    have h1 : plog A0 ^ n ≤ (c2 * plog y) ^ n := Real.rpow_le_rpow (by linarith) hpl hn0
    rw [Real.mul_rpow (by linarith) (Hd.plog_nonneg (by linarith))] at h1
    have e : 5 * T = 5 * c0 * K ^ n * x * plog A0 ^ n := by
      rw [hTdef, hA0, Real.mul_rpow (by linarith) (by linarith)]; ring
    have e2 : Kf * x * plog y ^ n = 5 * c0 * K ^ n * x * (c2 ^ n * plog y ^ n) := by
      rw [hKf]; ring
    have h6 : 5 * T ≤ Kf * x * plog y ^ n := by
      rw [e, e2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith

end CapCoreset
end

open CapCoreset
theorem solution (hDudley : DudleyInequality) (z : ℕ) (hz : 2 ≤ z) (c Rz Mz : ℝ)
    (hc : 0 ≤ c) (hRz : 1 ≤ Rz) (hMz : 1 ≤ Mz) :
    ∃ Kf : ℝ, 0 < Kf ∧ ∀ (X : Type) [MetricSpace X] (k : ℕ) [NeZero k] (P : WSet X),
      IsNonneg P → ∀ (B ε : ℝ), (k : ℝ) ≤ B → 0 < ε → ε < 1 / 2 →
      ∀ D : RefClustering k z P (2 ^ z) → (Fin k → X) → X → Fin k → ℝ,
      (∀ A C x i, 0 ≤ D A C x i) →
      (∀ A C x i, (1 - ε / 10) * powCost z C x i ≤ D A C x i ∧
        D A C x i ≤ (1 + ε / 10) * powCost z C x i) →
      (∀ (A : RefClustering k z P (2 ^ z)) (T : ℝ) (ω ω' : A.Ω T) C β, 1 ≤ T →
        ∑ s, (A.errVec T (ε / Mz) ω ω' (D A C) β s) ^ 2 ≤ Rz ^ 2) →
      (∀ (A : RefClustering k z P (2 ^ z)) (T : ℝ) (ω ω' : A.Ω T) (α : ℝ), 1 ≤ T → 0 < α →
        α ≤ 1 → ∃ N : Finset (A.Pairs T → ℝ), IsNet (A.gVecs T (ε / Mz) (D A) ω ω') α N ∧
          Real.log N.card ≤ B * plog ((T + k) * k / (α * (ε / Mz))) ^ c / α ^ 2) →
      ∃ Q : WSet X, IsCapCoreset k z ε P Q ∧ Q.support ⊆ P.support ∧
        (size Q : ℝ) ≤ Kf * (B * ε⁻¹ ^ z) * plog (B / ε) ^ (c + 2) := by
  exact CapCoreset.powers_of_family hDudley z hz c Rz Mz hc hRz hMz
