-- Prove2me | solution 1 for ChoresWMMS.atomic_bundle_algorithm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:27:50.551307+00:00
-- url     : https://prove2.me/submissions/c7b89d15-7ddb-4d7d-b279-ace19a38dd1b

import Definitions.hex_68.hex_23.Def_ChoresWMMS_TwoAgent

set_option linter.unusedSectionVars false

noncomputable section

namespace ChoresWMMS

open Finset

theorem phi_iff (α : ℝ) (hα : 1 ≤ α) : α < (Real.sqrt 5 + 1) / 2 ↔ α ^ 2 < α + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem s2_iff (α : ℝ) (hα : 1 ≤ α) : α < Real.sqrt 2 + 1 ↔ α ^ 2 < 2 * α + 1 := by
  have h5 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem s3_iff (α : ℝ) (hα : 1 ≤ α) : α < Real.sqrt 3 + 1 ↔ α ^ 2 < 2 * α + 2 := by
  have h5 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h50 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor
  · intro h; nlinarith
  · intro h; by_contra h'; push Not at h'; nlinarith

theorem formula_poly (α : ℝ) (hα : 1 ≤ α) : twoAgentFormula α =
    if α ^ 2 < α + 1 then 1 / 2 + α / 2
    else if α ^ 2 < 2 * α + 1 then 1 + 1 / (2 * α)
    else if α ^ 2 < 2 * α + 2 then α / 2
    else 1 + 1 / α := by
  unfold twoAgentFormula
  simp only [phi_iff α hα, s2_iff α hα, s3_iff α hα]

/-- The five candidate allocations, as conditions on the atomic values. -/
def Good (f u z x00 x01 x10 x11 y00 y01 y10 y11 : ℝ) : Prop :=
  (x00 + x01 ≤ f * u ∧ y10 + y11 ≤ f * z) ∨ (x00 + x10 ≤ f * u ∧ y01 + y11 ≤ f * z) ∨
  (x10 + x11 ≤ f * u ∧ y00 + y01 ≤ f * z) ∨ (x00 + x01 + x11 ≤ f * u ∧ y10 ≤ f * z) ∨
  (x01 + x10 + x11 ≤ f * u ∧ y00 ≤ f * z)

section core
variable (α u z x00 x01 x10 x11 y00 y01 y10 y11 : ℝ) (hα : 1 ≤ α) (hu : 0 ≤ u) (hz : 0 ≤ z)
  (h00 : 0 ≤ x00) (h01 : 0 ≤ x01) (h10 : 0 ≤ x10) (h11 : 0 ≤ x11)
  (g00 : 0 ≤ y00) (g01 : 0 ≤ y01) (g10 : 0 ≤ y10) (g11 : 0 ≤ y11)
  (hB0 : x00 + x01 ≤ u) (hB1 : α * (x10 + x11) ≤ u)
  (hC0 : y00 + y10 ≤ α * z) (hC1 : y01 + y11 ≤ z)
include hα hu hz h00 h01 h10 h11 g00 g01 g10 g11 hB0 hB1 hC0 hC1

theorem core_r1 (f : ℝ) (hf : f = 1 / 2 + α / 2) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hf1 : 1 ≤ f := by rw [hf]; linarith
  have hxB0 : x00 + x01 ≤ f * u := hB0.trans (by nlinarith)
  have hxB1 : x10 + x11 ≤ f * u := by nlinarith
  by_cases hy : y10 + y11 ≤ f * z
  · exact Or.inl ⟨hxB0, hy⟩
  · right; right; left
    refine ⟨hxB1, ?_⟩
    push Not at hy
    rw [hf] at hy ⊢
    nlinarith

theorem core_r4 (f : ℝ) (hf : f * α = α + 1) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  have hf1 : 1 ≤ f := by nlinarith
  right; left
  constructor
  · -- α (x00 + x10) ≤ α u + u = f α u
    have : α * (x00 + x10) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  · nlinarith

theorem core_r2 (f : ℝ) (hf : f * α = α + 1 / 2) (hr : α ^ 2 < 2 * α + 1) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  have hf1 : 1 ≤ f := by nlinarith
  by_cases h2 : x00 + x10 ≤ f * u
  · exact Or.inr (Or.inl ⟨h2, by nlinarith⟩)
  push Not at h2
  -- α x10 > u/2 and α x00 > α u - u/2
  have hA : α * (x00 + x10) > α * (f * u) := by nlinarith
  have hx10 : 2 * (α * x10) > u := by nlinarith
  have hx00 : 2 * (α * x00) > 2 * α * u - u := by nlinarith
  by_cases h7 : y10 ≤ f * z
  · right; right; right; left
    refine ⟨?_, h7⟩
    have : α * (x00 + x01 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  by_cases h8 : y00 ≤ f * z
  · right; right; right; right
    refine ⟨?_, h8⟩
    have : α * (x01 + x10 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  exfalso
  push Not at h7 h8
  have : α * (y00 + y10) > α * (2 * f * z) := by nlinarith
  have hz0 : 0 < z := by
    rcases hz.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith
  nlinarith

theorem core_r3 (f : ℝ) (hf : 2 * f = α) (hr : ¬ α ^ 2 < 2 * α + 1) :
    Good f u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  push Not at hr
  have hα2 : 2 ≤ α := by nlinarith
  have hf1 : 1 ≤ f := by linarith
  by_cases h2 : x00 + x10 ≤ f * u
  · exact Or.inr (Or.inl ⟨h2, by nlinarith⟩)
  push Not at h2
  have hy : y00 ≤ f * z ∨ y10 ≤ f * z := by
    by_contra hc; push Not at hc; nlinarith
  have hfu : α * (f * u) = α ^ 2 * u / 2 := by rw [← hf]; ring
  have s1 : α * x00 + α * x10 > α * (f * u) := by nlinarith
  rcases hy with h8 | h7
  · right; right; right; right
    refine ⟨?_, h8⟩
    have key : (α + 2) * u ≤ α ^ 2 * u := by nlinarith
    have s2 : α * x01 ≤ α * u - α * x00 := by nlinarith
    have s3 : α * x10 ≤ u := by nlinarith
    have : α * (x01 + x10 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0
  · right; right; right; left
    refine ⟨?_, h7⟩
    have key : (2 * α + 1) * u ≤ α ^ 2 * u := by nlinarith
    have s2 : α * x00 ≤ α * u - α * x01 := by nlinarith
    have : α * (x00 + x01 + x11) ≤ α * (f * u) := by nlinarith
    exact le_of_mul_le_mul_left this hα0

theorem core_all : Good (twoAgentFormula α) u z x00 x01 x10 x11 y00 y01 y10 y11 := by
  have hα0 : 0 < α := by linarith
  have hfp := formula_poly α hα
  split_ifs at hfp with c1 c2 c3
  · exact core_r1 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ hfp
  · exact core_r2 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ (by rw [hfp]; field_simp; try ring) c2
  · exact core_r3 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ (by rw [hfp]; ring) c2
  · exact core_r4 α u z x00 x01 x10 x11 y00 y01 y10 y11 hα hu hz h00 h01 h10 h11 g00 g01 g10 g11
      hB0 hB1 hC0 hC1 _ (by rw [hfp]; field_simp)

end core


theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

theorem cost_bundle_eq {N M : Type} [DecidableEq N] [Fintype M] (I : Instance N M) (i : N)
    (A : M → N) (j : N) :
    I.cost i (bundle A j) = ∑ e, if A e = j then I.v i e else 0 := by
  unfold Instance.cost bundle
  rw [Finset.sum_filter]

theorem exists_defining {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M)
    (i : Fin 2) (hw : ∀ j, 0 < I.w j) :
    ∃ B : M → Fin 2, ∀ j, I.cost i (bundle B j) * I.w i ≤ WMMS I i * I.w j := by
  obtain ⟨B, -, hB⟩ := Finset.exists_mem_eq_inf' (univ_nonempty (α := M → Fin 2))
    (fun A => unfairness I i A)
  refine ⟨B, fun j => ?_⟩
  have h1 : I.cost i (bundle B j) / I.w j ≤ unfairness I i B :=
    Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (Finset.mem_univ j)
  have hW : WMMS I i = I.w i * unfairness I i B := by unfold WMMS; rw [hB]
  rw [hW]
  rw [div_le_iff₀ (hw j)] at h1
  have := hw i
  nlinarith

theorem ite_sum_zero {M : Type} [Fintype M] (p : Prop) [Decidable p] (h : M → ℝ) :
    (if p then ∑ e, h e else 0) = ∑ e, if p then h e else 0 := by
  split_ifs <;> simp

def atom {M : Type} [Fintype M] (B C : M → Fin 2) (g : M → ℝ) (j k : Fin 2) : ℝ :=
  ∑ e, if B e = j ∧ C e = k then g e else 0

theorem sum_atoms {M : Type} [Fintype M] (B C : M → Fin 2) (g : M → ℝ)
    (P : Fin 2 → Fin 2 → Prop) [DecidableRel P] :
    (∑ e, if P (B e) (C e) then g e else 0) =
      (if P 0 0 then atom B C g 0 0 else 0) + (if P 0 1 then atom B C g 0 1 else 0) +
      (if P 1 0 then atom B C g 1 0 else 0) + (if P 1 1 then atom B C g 1 1 else 0) := by
  unfold atom
  rw [ite_sum_zero, ite_sum_zero, ite_sum_zero, ite_sum_zero, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rcases fin2_cases (B e) with hb | hb <;> rcases fin2_cases (C e) with hc | hc <;> simp [hb, hc]

theorem atom_nonneg {M : Type} [Fintype M] (B C : M → Fin 2) (g : M → ℝ) (hg : ∀ e, 0 ≤ g e)
    (j k : Fin 2) : 0 ≤ atom B C g j k := by
  unfold atom
  exact Finset.sum_nonneg (fun e _ => by split_ifs <;> [exact hg e; exact le_refl 0])

theorem costB {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M) (B C : M → Fin 2)
    (i j : Fin 2) : I.cost i (bundle B j) = atom B C (I.v i) j 0 + atom B C (I.v i) j 1 := by
  rw [cost_bundle_eq]
  have := sum_atoms B C (I.v i) (fun j' _ => j' = j)
  beta_reduce at this
  rw [this]
  rcases fin2_cases j with rfl | rfl <;> simp

theorem costC {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M) (B C : M → Fin 2)
    (i k : Fin 2) : I.cost i (bundle C k) = atom B C (I.v i) 0 k + atom B C (I.v i) 1 k := by
  rw [cost_bundle_eq]
  have := sum_atoms B C (I.v i) (fun _ k' => k' = k)
  beta_reduce at this
  rw [this]
  rcases fin2_cases k with rfl | rfl <;> simp

def allocOf {M : Type} (B C : M → Fin 2) (P : Fin 2 → Fin 2 → Prop) [DecidableRel P] :
    M → Fin 2 := fun e => if P (B e) (C e) then 0 else 1

theorem costAlloc0 {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M)
    (B C : M → Fin 2) (P : Fin 2 → Fin 2 → Prop) [DecidableRel P] (i : Fin 2) :
    I.cost i (bundle (allocOf B C P) 0) =
      (if P 0 0 then atom B C (I.v i) 0 0 else 0) + (if P 0 1 then atom B C (I.v i) 0 1 else 0) +
      (if P 1 0 then atom B C (I.v i) 1 0 else 0) + (if P 1 1 then atom B C (I.v i) 1 1 else 0) := by
  rw [cost_bundle_eq, ← sum_atoms]
  apply Finset.sum_congr rfl
  intro e _
  unfold allocOf
  split_ifs <;> simp_all

theorem costAlloc1 {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M)
    (B C : M → Fin 2) (P : Fin 2 → Fin 2 → Prop) [DecidableRel P] (i : Fin 2) :
    I.cost i (bundle (allocOf B C P) 1) =
      (if ¬ P 0 0 then atom B C (I.v i) 0 0 else 0) +
      (if ¬ P 0 1 then atom B C (I.v i) 0 1 else 0) +
      (if ¬ P 1 0 then atom B C (I.v i) 1 0 else 0) +
      (if ¬ P 1 1 then atom B C (I.v i) 1 1 else 0) := by
  rw [cost_bundle_eq, ← sum_atoms B C (I.v i) (fun j k => ¬ P j k)]
  apply Finset.sum_congr rfl
  intro e _
  unfold allocOf
  split_ifs <;> simp_all

theorem approx_of {M : Type} [Fintype M] [DecidableEq M] (I : Instance (Fin 2) M) (f : ℝ)
    (A : M → Fin 2) (h0 : I.cost 0 (bundle A 0) ≤ f * WMMS I 0)
    (h1 : I.cost 1 (bundle A 1) ≤ f * WMMS I 1) : IsApproxWMMS I f A := by
  intro i
  rcases fin2_cases i with rfl | rfl
  · exact h0
  · exact h1

end ChoresWMMS

open ChoresWMMS Finset

theorem solution (α : ℝ) (hα : 1 ≤ α) {M : Type} [Fintype M] [DecidableEq M]
    (I : ChoresWMMS.Instance (Fin 2) M) (hI : I.Valid) (hw : I.w 0 = α * I.w 1)
    (B C : M → Fin 2) (hBd : IsWMMSDefining I 0 B) (hCd : IsWMMSDefining I 1 C) :
    ∃ g : Fin 2 → Fin 2 → Fin 2,
      IsApproxWMMS I (twoAgentFormula α) (fun e => g (B e) (C e)) := by
  have hw0 := hI.1 0
  have hw1 := hI.1 1
  have conv : ∀ (i : Fin 2) (A : M → Fin 2), IsWMMSDefining I i A →
      ∀ j, I.cost i (bundle A j) * I.w i ≤ WMMS I i * I.w j := by
    intro i A hA j
    have h := hA j
    rw [div_le_div_iff₀ (hI.1 j) (hI.1 i)] at h
    exact h
  have hB := conv 0 B hBd
  have hC := conv 1 C hCd
  have hn : ∀ i j k, 0 ≤ atom B C (I.v i) j k := fun i j k => atom_nonneg B C _ (hI.2 i) j k
  have hB0 := hB 0
  have hB1 := hB 1
  have hC0 := hC 0
  have hC1 := hC 1
  rw [costB I B C] at hB0 hB1
  rw [costC I B C] at hC0 hC1
  rw [hw] at hB0 hB1 hC0
  have hαw : 0 < α * I.w 1 := by positivity
  have k1 : atom B C (I.v 0) 0 0 + atom B C (I.v 0) 0 1 ≤ WMMS I 0 :=
    le_of_mul_le_mul_right hB0 hαw
  have k2 : α * (atom B C (I.v 0) 1 0 + atom B C (I.v 0) 1 1) ≤ WMMS I 0 :=
    le_of_mul_le_mul_right (by linarith [hB1]) hw1
  have k3 : atom B C (I.v 1) 0 0 + atom B C (I.v 1) 1 0 ≤ α * WMMS I 1 :=
    le_of_mul_le_mul_right (by linarith [hC0]) hw1
  have k4 : atom B C (I.v 1) 0 1 + atom B C (I.v 1) 1 1 ≤ WMMS I 1 :=
    le_of_mul_le_mul_right hC1 hw1
  have hu : 0 ≤ WMMS I 0 := le_trans (add_nonneg (hn 0 0 0) (hn 0 0 1)) k1
  have hz : 0 ≤ WMMS I 1 := le_trans (add_nonneg (hn 1 0 1) (hn 1 1 1)) k4
  have G := core_all α (WMMS I 0) (WMMS I 1) _ _ _ _ _ _ _ _ hα hu hz (hn 0 0 0) (hn 0 0 1)
    (hn 0 1 0) (hn 0 1 1) (hn 1 0 0) (hn 1 0 1) (hn 1 1 0) (hn 1 1 1) k1 k2 k3 k4
  rcases G with ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩ | ⟨g0, g1⟩
  · refine ⟨fun j k => if (fun j _ => j = 0) j k then 0 else 1, ?_⟩
    change IsApproxWMMS I (twoAgentFormula α) (allocOf B C (fun j _ => j = 0))
    refine approx_of _ _ _ ?_ ?_
    · rw [costAlloc0]; simpa using g0
    · rw [costAlloc1]; simpa using g1
  · refine ⟨fun j k => if (fun _ k => k = 0) j k then 0 else 1, ?_⟩
    change IsApproxWMMS I (twoAgentFormula α) (allocOf B C (fun _ k => k = 0))
    refine approx_of _ _ _ ?_ ?_
    · rw [costAlloc0]; simpa using g0
    · rw [costAlloc1]; simpa using g1
  · refine ⟨fun j k => if (fun j _ => j = 1) j k then 0 else 1, ?_⟩
    change IsApproxWMMS I (twoAgentFormula α) (allocOf B C (fun j _ => j = 1))
    refine approx_of _ _ _ ?_ ?_
    · rw [costAlloc0]; simpa using g0
    · rw [costAlloc1]; simpa using g1
  · refine ⟨fun j k => if (fun j k => ¬ (j = 1 ∧ k = 0)) j k then 0 else 1, ?_⟩
    change IsApproxWMMS I (twoAgentFormula α) (allocOf B C (fun j k => ¬ (j = 1 ∧ k = 0)))
    refine approx_of _ _ _ ?_ ?_
    · rw [costAlloc0]; simpa using g0
    · rw [costAlloc1]; simpa using g1
  · refine ⟨fun j k => if (fun j k => ¬ (j = 0 ∧ k = 0)) j k then 0 else 1, ?_⟩
    change IsApproxWMMS I (twoAgentFormula α) (allocOf B C (fun j k => ¬ (j = 0 ∧ k = 0)))
    refine approx_of _ _ _ ?_ ?_
    · rw [costAlloc0]; simpa using g0
    · rw [costAlloc1]; simpa using g1
