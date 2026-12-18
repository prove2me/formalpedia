-- Prove2me | solution 1 for BlackBoxContracts.lemma_5_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:04:05.598773+00:00
-- url     : https://prove2.me/submissions/4a6d6d37-6a20-4769-9892-f36738101a92

import Mathlib
import Definitions.hex_8f.hex_de.Def_BlackBoxContracts_Model
import Definitions.hex_49.hex_f8.Def_BlackBoxContracts_RewardClasses

set_option autoImplicit false

set_option linter.unusedSectionVars false
namespace BBCAux
open BlackBoxContracts

section
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

lemma others_union_own (M : Model ι T) (S : Finset T) (i : ι) :
    M.others S i ∪ M.own S i = S := by
  simp only [Model.others, Model.own]
  rw [Finset.union_comm]
  exact Finset.filter_union_filter_not_eq _ _

lemma sum_toReal_eq_one (D : PMF (Finset T)) : ∑ S, (D S).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top D a)]
  have : ∑ S, D S = 1 := by
    have h := D.tsum_coe
    rwa [tsum_fintype] at h
  simp [this]

lemma expect_pure (S0 : Finset T) (g : Finset T → ℝ) : expect (PMF.pure S0) g = g S0 := by
  unfold expect
  rw [Finset.sum_eq_single S0]
  · simp
  · intro b _ hb; simp [PMF.pure_apply, hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma expect_add (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S + h S) = expect D g + expect D h := by
  unfold expect; rw [← Finset.sum_add_distrib]; congr 1; ext S; ring

lemma expect_sub (D : PMF (Finset T)) (g h : Finset T → ℝ) :
    expect D (fun S => g S - h S) = expect D g - expect D h := by
  unfold expect; rw [← Finset.sum_sub_distrib]; congr 1; ext S; ring

lemma expect_mul_left (D : PMF (Finset T)) (a : ℝ) (g : Finset T → ℝ) :
    expect D (fun S => a * g S) = a * expect D g := by
  unfold expect; rw [Finset.mul_sum]; congr 1; ext S; ring

lemma expect_const (D : PMF (Finset T)) (a : ℝ) : expect D (fun _ => a) = a := by
  unfold expect; rw [← Finset.sum_mul, sum_toReal_eq_one]; ring

lemma expect_mono (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S ≤ h S) :
    expect D g ≤ expect D h := by
  unfold expect
  apply Finset.sum_le_sum
  intro S _
  by_cases hS : D S = 0
  · simp [hS]
  · exact mul_le_mul_of_nonneg_left (hgh S hS) ENNReal.toReal_nonneg

lemma expect_nonneg (D : PMF (Finset T)) (g : Finset T → ℝ) (hg : ∀ S, D S ≠ 0 → 0 ≤ g S) :
    0 ≤ expect D g := by
  have := expect_mono D (fun _ => 0) g hg
  rwa [expect_const] at this

lemma expect_congr (D : PMF (Finset T)) (g h : Finset T → ℝ) (hgh : ∀ S, D S ≠ 0 → g S = h S) :
    expect D g = expect D h :=
  le_antisymm (expect_mono D g h fun S hS => (hgh S hS).le)
    (expect_mono D h g fun S hS => (hgh S hS).ge)

/-- the union of the support of `D` -/
noncomputable def supp (D : PMF (Finset T)) : Finset T :=
  (Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id

lemma subset_supp (D : PMF (Finset T)) (S : Finset T) (hS : D S ≠ 0) : S ⊆ supp D := by
  intro x hx
  unfold supp
  rw [Finset.mem_sup]
  exact ⟨S, by simp [hS], hx⟩

lemma mem_supp (D : PMF (Finset T)) (x : T) : x ∈ supp D ↔ ∃ S, D S ≠ 0 ∧ x ∈ S := by
  unfold supp
  rw [Finset.mem_sup]
  simp

lemma pne_pure_cce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCCE α (PMF.pure S) := by
  intro i X hX
  rw [expect_pure, expect_pure]
  exact h i X hX

lemma pne_pure_ce (M : Model ι T) (α : ι → ℝ) (S : Finset T) (h : M.IsPNE α S) :
    M.IsCE α (PMF.pure S) := by
  intro i π hπ
  rw [expect_pure, expect_pure]
  apply h i
  apply hπ
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

lemma principalUtilD_pure (M : Model ι T) (α : ι → ℝ) (S : Finset T) :
    M.principalUtilD α (PMF.pure S) = M.principalUtil α S := by
  unfold Model.principalUtilD; rw [expect_pure]

lemma own_subset_actions (M : Model ι T) (S : Finset T) (i : ι) : M.own S i ⊆ M.actions i := by
  intro x hx
  simp only [Model.own, Finset.mem_filter] at hx
  simp [Model.actions, hx.2]

end

lemma sSup_eq_of_cofinal (A B : Set ℝ) (hAB : ∀ a ∈ A, ∃ b ∈ B, a ≤ b)
    (hBA : ∀ b ∈ B, ∃ a ∈ A, b ≤ a) : sSup A = sSup B := by
  rcases A.eq_empty_or_nonempty with hA | hA
  · have hB : B = ∅ := by
      ext b; constructor
      · intro hb; obtain ⟨a, ha, _⟩ := hBA b hb; simp [hA] at ha
      · intro hb; simp at hb
    simp [hA, hB]
  have hB : B.Nonempty := by
    obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb, _⟩ := hAB a ha; exact ⟨b, hb⟩
  by_cases hbA : BddAbove A
  · have hbB : BddAbove B := by
      obtain ⟨u, hu⟩ := hbA
      exact ⟨u, fun b hb => by obtain ⟨a, ha, hba⟩ := hBA b hb; exact hba.trans (hu ha)⟩
    apply le_antisymm
    · apply csSup_le hA
      intro a ha; obtain ⟨b, hb, hab⟩ := hAB a ha
      exact hab.trans (le_csSup hbB hb)
    · apply csSup_le hB
      intro b hb; obtain ⟨a, ha, hba⟩ := hBA b hb
      exact hba.trans (le_csSup hbA ha)
  · have hbB : ¬ BddAbove B := by
      rintro ⟨u, hu⟩
      exact hbA ⟨u, fun a ha => by obtain ⟨b, hb, hab⟩ := hAB a ha; exact hab.trans (hu hb)⟩
    rw [Real.sSup_of_not_bddAbove hbA, Real.sSup_of_not_bddAbove hbB]

end BBCAux
namespace BBCAux
open BlackBoxContracts

lemma supermod_set {T : Type*} [DecidableEq T] (f : Finset T → ℝ) (hsup : IsSupermodular f)
    (b1 b2 Z : Finset T) (h12 : b1 ⊆ b2) (hZ : Disjoint Z b2) :
    f (b1 ∪ Z) - f b1 ≤ f (b2 ∪ Z) - f b2 := by
  induction Z using Finset.induction_on with
  | empty => simp
  | insert z Z hz ih =>
    have hd : Disjoint Z b2 := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hZ
    have hzb : z ∉ b2 ∪ Z := by
      simp only [Finset.mem_union, not_or]
      exact ⟨Finset.disjoint_left.mp hZ (Finset.mem_insert_self _ _), hz⟩
    have h1 := hsup (b1 ∪ Z) (b2 ∪ Z) z (Finset.union_subset_union h12 le_rfl) hzb
    rw [Finset.union_insert, Finset.union_insert]; linarith [ih hd]

/-- the zero contract with the empty set is a PNE; utility 0 dominates negative-share cases -/
lemma neg_case {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (hf0 : IsNonneg f) (hfn : IsNormalized f)
    (hc : ∀ j, 0 ≤ c j) (α : ι → ℝ) (D : PMF (Finset T)) (hneg : 1 - ∑ i, α i < 0) :
    ∃ (α' : ι → ℝ) (S' : Finset T), IsContract α' ∧ (Model.additive owner f c).IsPNE α' S' ∧
      (Model.additive owner f c).principalUtilD α D ≤ (Model.additive owner f c).principalUtil α' S' := by
  refine ⟨fun _ => 0, ∅, fun _ => ⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
  · intro i X hX
    have h0 : (Model.additive owner f c).own ∅ i = ∅ := by ext x; simp [Model.own]
    rw [h0]
    simp only [Model.additive, zero_mul, Finset.sum_empty]
    linarith [Finset.sum_nonneg (fun j (_ : j ∈ X) => hc j)]
  · unfold Model.principalUtilD Model.principalUtil
    simp only [Model.additive]
    rw [expect_mul_left]
    have : 0 ≤ expect D f := expect_nonneg D f (fun S _ => hf0 S)
    have h2 : f ∅ = 0 := hfn
    simp only [Finset.sum_const_zero, sub_zero, one_mul, h2]
    nlinarith
end BBCAux
namespace BBCAux
open BlackBoxContracts

section
variable {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]

lemma ce_step (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (D : PMF (Finset T))
    (hsup : IsSupermodular f) (i : ι) (hαi : 0 ≤ α i)
    (hD : (Model.additive owner f c).IsCE α D) (B : Finset T)
    (hB : (Model.additive owner f c).others (supp D) i ⊆ B) (hBi : ∀ x ∈ B, owner x ≠ i)
    (S0 : Finset T) (hS0 : D S0 ≠ 0) (R : Finset T)
    (hR : R ⊆ (Model.additive owner f c).actions i) :
    α i * f (R ∪ B) - ∑ x ∈ R, c x ≤
      α i * f ((R ∪ (Model.additive owner f c).own S0 i) ∪ B) -
        ∑ x ∈ R ∪ (Model.additive owner f c).own S0 i, c x := by
  set M := Model.additive owner f c with hM
  set Y := M.own S0 i with hY
  have hYa : Y ⊆ M.actions i := own_subset_actions M S0 i
  have hYi : ∀ x ∈ Y, owner x = i := by
    intro x hx; have := hYa hx; simpa [hM, Model.actions, Model.additive] using this
  set K := (α i * f ((R ∪ Y) ∪ B) - ∑ x ∈ R ∪ Y, c x) - (α i * f (R ∪ B) - ∑ x ∈ R, c x) with hK
  suffices hKn : 0 ≤ K by rw [hK] at hKn; linarith
  by_contra hcon
  push Not at hcon
  let π : Finset T → Finset T := fun X => if X = Y then Y ∩ R else X
  have hπ : ∀ X ⊆ M.actions i, π X ⊆ M.actions i := by
    intro X hX; simp only [π]; split_ifs with h
    · subst h; exact Finset.inter_subset_left.trans hX
    · exact hX
  have hDi := hD i π hπ
  have hcY : ∑ x ∈ Y, c x - ∑ x ∈ Y ∩ R, c x = ∑ x ∈ Y \ R, c x := by
    have := Finset.sum_sdiff (f := c) (Finset.inter_subset_left : Y ∩ R ⊆ Y)
    have e : Y \ (Y ∩ R) = Y \ R := by ext x; simp
    rw [e] at this; linarith
  have hcR : ∑ x ∈ R ∪ Y, c x - ∑ x ∈ R, c x = ∑ x ∈ Y \ R, c x := by
    have := Finset.sum_sdiff (f := c) (Finset.subset_union_left : R ⊆ R ∪ Y)
    have e : (R ∪ Y) \ R = Y \ R := by ext x; simp; tauto
    rw [e] at this; linarith
  have hterm : ∀ S, D S ≠ 0 →
      (α i * M.f (M.others S i ∪ M.own S i) - M.cost i (M.own S i)) -
        (α i * M.f (M.others S i ∪ π (M.own S i)) - M.cost i (π (M.own S i))) ≤
        if M.own S i = Y then K else 0 := by
    intro S hS
    by_cases hSY : M.own S i = Y
    · rw [if_pos hSY]
      have hπY : π (M.own S i) = Y ∩ R := by simp [π, hSY]
      rw [hπY, hSY]
      have hb : M.others S i ∪ (Y ∩ R) ⊆ R ∪ B := by
        intro x hx
        rcases Finset.mem_union.1 hx with hx | hx
        · apply Finset.mem_union_right
          apply hB
          simp only [hM, Model.others, Model.additive, Finset.mem_filter] at hx ⊢
          exact ⟨subset_supp D S hS hx.1, hx.2⟩
        · exact Finset.mem_union_left _ (Finset.mem_inter.1 hx).2
      have hdis : Disjoint (Y \ R) (R ∪ B) := by
        rw [Finset.disjoint_left]
        intro x hx hx2
        rw [Finset.mem_sdiff] at hx
        rcases Finset.mem_union.1 hx2 with h | h
        · exact hx.2 h
        · exact hBi x h (hYi x hx.1)
      have hs := supermod_set f hsup _ _ (Y \ R) hb hdis
      have e1 : M.others S i ∪ (Y ∩ R) ∪ (Y \ R) = M.others S i ∪ Y := by
        ext x; simp; tauto
      have e2 : R ∪ B ∪ (Y \ R) = (R ∪ Y) ∪ B := by
        ext x; simp; tauto
      rw [e1, e2] at hs
      have hcost1 : M.cost i Y - M.cost i (Y ∩ R) = ∑ x ∈ Y \ R, c x := hcY
      have hfM : ∀ Z, M.f Z = f Z := fun Z => rfl
      rw [hfM, hfM]
      rw [hK]
      have := mul_le_mul_of_nonneg_left hs hαi
      rw [mul_sub, mul_sub] at this
      have e3 : M.others S i ∪ (Y ∩ R) = Y ∩ R ∪ M.others S i := Finset.union_comm _ _
      linarith
    · rw [if_neg hSY]
      have : π (M.own S i) = M.own S i := by simp [π, hSY]
      rw [this]; simp
  have h1 := expect_mono D _ _ hterm
  rw [expect_sub] at h1
  have h2 : expect D (fun S => if M.own S i = Y then K else 0) =
      K * expect D (fun S => if M.own S i = Y then 1 else 0) := by
    rw [← expect_mul_left]; congr 1; ext S; split_ifs <;> simp
  have hpos : 0 < expect D (fun S => if M.own S i = Y then (1:ℝ) else 0) := by
    unfold expect
    have hle := Finset.single_le_sum
      (f := fun S => (D S).toReal * (if M.own S i = Y then (1:ℝ) else 0))
      (fun S _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
      (Finset.mem_univ S0)
    have : 0 < (D S0).toReal := ENNReal.toReal_pos hS0 (PMF.apply_ne_top D S0)
    simp only [hY, if_true, mul_one] at hle
    linarith
  rw [h2] at h1
  have : K * expect D (fun S => if M.own S i = Y then (1:ℝ) else 0) < 0 :=
    mul_neg_of_neg_of_pos hcon hpos
  linarith

lemma own_supp_eq (M : Model ι T) (D : PMF (Finset T)) (i : ι) :
    M.own (supp D) i =
      ((Finset.univ.filter fun X : Finset T => D X ≠ 0).image (fun S => M.own S i)).sup id := by
  ext x
  simp only [Model.own, Finset.mem_filter, mem_supp, Finset.mem_sup, Finset.mem_image,
    Finset.mem_univ, true_and, id]
  constructor
  · rintro ⟨⟨S, hS, hx⟩, hxi⟩
    exact ⟨_, ⟨S, hS, rfl⟩, by simp [hx, hxi]⟩
  · rintro ⟨_, ⟨S, hS, rfl⟩, hx⟩
    simp only [Finset.mem_filter] at hx
    exact ⟨⟨S, hS, hx.1⟩, hx.2⟩

lemma ce_union (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (D : PMF (Finset T))
    (hsup : IsSupermodular f) (i : ι) (hαi : 0 ≤ α i)
    (hD : (Model.additive owner f c).IsCE α D) (B : Finset T)
    (hB : (Model.additive owner f c).others (supp D) i ⊆ B) (hBi : ∀ x ∈ B, owner x ≠ i)
    (R : Finset T) (hR : R ⊆ (Model.additive owner f c).actions i) :
    α i * f (R ∪ B) - ∑ x ∈ R, c x ≤
      α i * f ((R ∪ (Model.additive owner f c).own (supp D) i) ∪ B) -
        ∑ x ∈ R ∪ (Model.additive owner f c).own (supp D) i, c x := by
  set M := Model.additive owner f c with hM
  rw [own_supp_eq]
  suffices H : ∀ Ys : Finset (Finset T), (∀ Y ∈ Ys, ∃ S0, D S0 ≠ 0 ∧ Y = M.own S0 i) →
      ∀ R ⊆ M.actions i, α i * f (R ∪ B) - ∑ x ∈ R, c x ≤
        α i * f ((R ∪ Ys.sup id) ∪ B) - ∑ x ∈ R ∪ Ys.sup id, c x by
    apply H _ _ R hR
    intro Y hY
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hY
    obtain ⟨S, hS, rfl⟩ := hY
    exact ⟨S, hS, rfl⟩
  intro Ys
  induction Ys using Finset.induction_on with
  | empty => intro _ R _; simp
  | insert Y Ys hY ih =>
    intro hYs R hR
    have ih' := ih (fun Y' hY' => hYs Y' (Finset.mem_insert_of_mem hY')) R hR
    obtain ⟨S0, hS0, rfl⟩ := hYs Y (Finset.mem_insert_self _ _)
    have hsubR : R ∪ Ys.sup id ⊆ M.actions i := by
      apply Finset.union_subset hR
      apply Finset.sup_le
      intro Y' hY'
      obtain ⟨S1, _, rfl⟩ := hYs Y' (Finset.mem_insert_of_mem hY')
      exact own_subset_actions M S1 i
    have hst := ce_step owner f c α D hsup i hαi hD B hB hBi S0 hS0 (R ∪ Ys.sup id) hsubR
    have e : R ∪ Ys.sup id ∪ M.own S0 i = R ∪ (insert (M.own S0 i) Ys).sup id := by
      rw [Finset.sup_insert, id, Finset.sup_eq_union, Finset.union_assoc,
        Finset.union_comm (Ys.sup id)]
    rw [e] at hst
    linarith
end
end BBCAux

open BlackBoxContracts BBCAux

theorem solution {ι T : Type*} [Fintype ι] [DecidableEq ι] [Fintype T] [DecidableEq T]
    (owner : T → ι) (f : Finset T → ℝ) (c : T → ℝ) (α : ι → ℝ) (D : PMF (Finset T))
    (hf0 : IsNonneg f) (hfn : IsNormalized f) (hmono : IsMonotone f) (hsup : IsSupermodular f)
    (hc : ∀ j, 0 ≤ c j) (hα : IsContract α) (hD : (Model.additive owner f c).IsCE α D)
    (i : ι) (S : Finset T)
    (hS : ∀ j, j ≠ i →
      (Model.additive owner f c).own ((Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id) j ⊆ S) :
    ∃ X ⊆ (Model.additive owner f c).actions i,
      (Model.additive owner f c).own ((Finset.univ.filter fun X : Finset T => D X ≠ 0).sup id) i ⊆ X ∧
      ∀ X' ⊆ (Model.additive owner f c).actions i,
        α i * f (X' ∪ (Model.additive owner f c).others S i) - (Model.additive owner f c).cost i X' ≤
          α i * f (X ∪ (Model.additive owner f c).others S i) - (Model.additive owner f c).cost i X := by
  set M := Model.additive owner f c with hM
  change ∀ j, j ≠ i → M.own (supp D) j ⊆ S at hS
  change ∃ X ⊆ M.actions i, M.own (supp D) i ⊆ X ∧ _
  have hB : M.others (supp D) i ⊆ M.others S i := by
    intro x hx
    simp only [hM, Model.others, Model.additive, Finset.mem_filter] at hx ⊢
    refine ⟨hS (owner x) hx.2 ?_, hx.2⟩
    simp [hM, Model.own, Model.additive, hx.1]
  have hBi : ∀ x ∈ M.others S i, owner x ≠ i := by
    intro x hx; simp only [hM, Model.others, Model.additive, Finset.mem_filter] at hx; exact hx.2
  let u : Finset T → ℝ := fun X => α i * f (X ∪ M.others S i) - ∑ x ∈ X, c x
  obtain ⟨R, hRmem, hRmax⟩ := Finset.exists_max_image (M.actions i).powerset u
    ⟨∅, Finset.empty_mem_powerset _⟩
  rw [Finset.mem_powerset] at hRmem
  refine ⟨R ∪ M.own (supp D) i, Finset.union_subset hRmem (own_subset_actions M _ i),
    Finset.subset_union_right, ?_⟩
  intro X' hX'
  have h1 := hRmax X' (Finset.mem_powerset.2 hX')
  have h2 := ce_union owner f c α D hsup i (hα i).1 hD (M.others S i) hB hBi R hRmem
  simp only [u] at h1
  show α i * f (X' ∪ M.others S i) - ∑ x ∈ X', c x ≤
    α i * f ((R ∪ M.own (supp D) i) ∪ M.others S i) - ∑ x ∈ R ∪ M.own (supp D) i, c x
  linarith
