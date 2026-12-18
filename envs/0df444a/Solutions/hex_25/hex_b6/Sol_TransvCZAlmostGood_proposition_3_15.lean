-- Prove2me | solution 1 for TransvCZAlmostGood.proposition_3_15
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:54:54.978997+00:00
-- url     : https://prove2.me/submissions/e5fa995f-1188-4d70-9ab3-08602dbcb528

import Mathlib
import Definitions.hex_1e.hex_23.Def_TransvCZAlmostGood_Subdivision
import Definitions.hex_1f.hex_b6.Def_TransvCZAlmostGood_Sparse

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open TransvCZAlmostGood
open Classical

namespace P315

/-- `B(w, d) = Σ_{i ≤ d} w^i` -/
def Bd (w d : ℕ) : ℕ := ∑ i ∈ Finset.range (d + 1), w ^ i

lemma Bd_succ (w d : ℕ) : Bd w (d + 1) = 1 + w * Bd w d := by
  unfold Bd
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma Bd_mono (w : ℕ) {d e : ℕ} (h : d ≤ e) : Bd w d ≤ Bd w e := by
  unfold Bd
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro _ _ _; exact Nat.zero_le _

lemma one_le_Bd (w d : ℕ) : 1 ≤ Bd w d := by
  unfold Bd
  rw [Finset.sum_range_succ']
  simp

variable {Y : Type} [PartialOrder Y] [Fintype Y] [CellPoset Y]

lemma joined_iff (σ τ : Y) : TransvCZAlmostGood.Joined σ τ ↔ σ < τ ∧ dim τ = dim σ + 1 := Iff.rfl

variable (hY : IsRegularCellPoset Y)
include hY

lemma dim_le_of_le {σ τ : Y} (h : σ ≤ τ) : dim σ ≤ dim τ := hY.dim_strictMono.monotone h

lemma eq_of_le_dim {σ τ : Y} (h : σ ≤ τ) (hd : dim σ = dim τ) : σ = τ := by
  rcases h.lt_or_eq with h | h
  · have := hY.dim_strictMono h; omega
  · exact h

lemma exists_facet_between {σ c : Y} (h : σ < c) : ∃ τ, TransvCZAlmostGood.Joined τ c ∧ σ ≤ τ := by
  have hne : (Finset.univ.filter (fun τ => σ ≤ τ ∧ τ < c)).Nonempty := ⟨σ, by simp [h]⟩
  obtain ⟨τ, hτmem, hmax⟩ := (Finset.univ.filter (fun τ => σ ≤ τ ∧ τ < c)).exists_maximal hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτmem
  have hcov : τ ⋖ c := by
    refine ⟨hτmem.2, fun u hτu huc => ?_⟩
    have humem : u ∈ Finset.univ.filter (fun τ => σ ≤ τ ∧ τ < c) := by
      simp [le_trans hτmem.1 hτu.le, huc]
    exact absurd (hmax humem hτu.le) (not_le_of_gt hτu)
  exact ⟨τ, ⟨hτmem.2, hY.dim_covBy τ c hcov⟩, hτmem.1⟩

lemma exists_cofacet_between {a c : Y} (h : a < c) : ∃ τ, TransvCZAlmostGood.Joined a τ ∧ τ ≤ c := by
  have hne : (Finset.univ.filter (fun τ => a < τ ∧ τ ≤ c)).Nonempty := ⟨c, by simp [h]⟩
  obtain ⟨τ, hτmem, hmin⟩ := (Finset.univ.filter (fun τ => a < τ ∧ τ ≤ c)).exists_minimal hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτmem
  have hcov : a ⋖ τ := by
    refine ⟨hτmem.1, fun u hau huτ => ?_⟩
    have humem : u ∈ Finset.univ.filter (fun τ => a < τ ∧ τ ≤ c) := by
      simp [hau, le_trans huτ.le hτmem.2]
    exact absurd (hmin humem huτ.le) (not_le_of_gt huτ)
  exact ⟨τ, ⟨hτmem.1, hY.dim_covBy a τ hcov⟩, hτmem.2⟩

lemma card_below (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ σ)).card ≤ w) :
    ∀ c : Y, (Finset.univ.filter (· ≤ c)).card ≤ Bd w (dim c) := by
  intro c
  induction hd : dim c using Nat.strong_induction_on generalizing c with
  | _ d ih =>
  have hsub : Finset.univ.filter (· ≤ c) ⊆
      {c} ∪ (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c)).biUnion
        (fun τ => Finset.univ.filter (· ≤ τ)) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ.lt_or_eq with h | h
    · obtain ⟨τ, hτ, hστ⟩ := exists_facet_between hY h
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨τ, by simpa using hτ, by simpa using hστ⟩
    · subst h; simp
  refine le_trans (Finset.card_le_card hsub) (le_trans (Finset.card_union_le _ _) ?_)
  rw [Finset.card_singleton]
  refine le_trans (Nat.add_le_add_left Finset.card_biUnion_le 1) ?_
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · have hempty : Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c) = ∅ := by
      apply Finset.filter_false_of_mem
      intro τ _ hτ
      have := hτ.2; omega
    rw [hempty, Finset.sum_empty, hd0]
    unfold Bd; simp
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [Bd_succ]
    apply Nat.add_le_add_left
    calc ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c),
          (Finset.univ.filter (· ≤ τ)).card
        ≤ ∑ τ ∈ Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c), Bd w d' := by
          apply Finset.sum_le_sum
          intro τ hτ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
          have hdτ : dim τ = d' := by have := hτ.2; omega
          exact ih d' (by omega) τ hdτ
      _ = (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ c)).card * Bd w d' := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w * Bd w d' := Nat.mul_le_mul_right _ (hw c)

lemma card_above_eq (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w) :
    ∀ (j : ℕ) (a : Y), (Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + j)).card ≤ w ^ j := by
  intro j
  induction j with
  | zero =>
    intro a
    rw [pow_zero]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero] at hx hy
    exact (eq_of_le_dim hY hx.1 hx.2.symm).symm.trans (eq_of_le_dim hY hy.1 hy.2.symm)
  | succ j ih =>
    intro a
    have hsub : Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + (j + 1)) ⊆
        (Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j)).biUnion
          (fun τ => Finset.univ.filter (fun c => TransvCZAlmostGood.Joined τ c)) := by
      intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
      have hlt : a < c := lt_of_le_of_ne hc.1 (fun h => by rw [h] at hc; omega)
      obtain ⟨τ, hτ, haτ⟩ := exists_facet_between hY hlt
      apply Finset.mem_biUnion.mpr
      refine ⟨τ, ?_, by simpa using hτ⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨haτ, by have := hτ.2; omega⟩
    refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
    calc ∑ τ ∈ Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j),
          (Finset.univ.filter (fun c => TransvCZAlmostGood.Joined τ c)).card
        ≤ ∑ τ ∈ Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j), w :=
          Finset.sum_le_sum fun τ _ => hw τ
      _ = (Finset.univ.filter (fun τ => a ≤ τ ∧ dim τ = dim a + j)).card * w := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ w ^ j * w := Nat.mul_le_mul_right _ (ih a)
      _ = w ^ (j + 1) := by rw [pow_succ]


lemma card_above_N (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w)
    (a : Y) (N : ℕ) : (Finset.univ.filter (fun c => a ≤ c ∧ dim c = N)).card ≤ (w + 1) ^ N := by
  by_cases h : dim a ≤ N
  · obtain ⟨j, hj⟩ : ∃ j, N = dim a + j := ⟨N - dim a, by omega⟩
    have := card_above_eq hY w hw j a
    rw [hj]
    calc (Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + j)).card ≤ w ^ j := this
      _ ≤ (w + 1) ^ j := Nat.pow_le_pow_left (Nat.le_succ w) j
      _ ≤ (w + 1) ^ (dim a + j) := Nat.pow_le_pow_right (Nat.succ_pos w) (by omega)
  · have : Finset.univ.filter (fun c => a ≤ c ∧ dim c = N) = ∅ := by
      apply Finset.filter_false_of_mem
      intro c _ hc
      have := dim_le_of_le hY hc.1
      omega
    rw [this, Finset.card_empty]; exact Nat.zero_le _

lemma card_above_bdd (w : ℕ)
    (hw : ∀ σ : Y, (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w)
    (D : ℕ) (hD : ∀ σ : Y, dim σ ≤ D) (a : Y) :
    (Finset.univ.filter (fun c => a ≤ c)).card ≤ Bd w D := by
  have hsub : Finset.univ.filter (fun c => a ≤ c) ⊆
      (Finset.range (D + 1)).biUnion (fun j => Finset.univ.filter (fun c => a ≤ c ∧ dim c = dim a + j)) := by
    intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    have h1 := dim_le_of_le hY hc
    have h2 := hD c
    apply Finset.mem_biUnion.mpr
    refine ⟨dim c - dim a, by simp only [Finset.mem_range]; omega, ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc, by omega⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  unfold Bd
  exact Finset.sum_le_sum fun j _ => card_above_eq hY w hw j a

omit hY in
lemma card_carrier_eq (c : Y) :
    (Finset.univ.filter (fun ρ : SD Y => carrier ρ = c)).card ≤ 2 ^ (Finset.univ.filter (· ≤ c)).card := by
  rw [← Finset.card_powerset]
  apply Finset.card_le_card_of_injOn (fun ρ : SD Y => ρ.1)
  · intro ρ hρ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hρ
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hρ]; exact le_carrier ρ hx
  · intro ρ1 _ ρ2 _ h
    exact Subtype.ext h


omit hY in
lemma dim_sd (ρ : SD Y) : dim ρ = ρ.1.card - 1 := rfl

omit hY in
lemma card_pos_sd (ρ : SD Y) : 0 < ρ.1.card := Finset.card_pos.mpr ρ.2.1

omit hY in
lemma joined_sd {ρ ρ' : SD Y} :
    TransvCZAlmostGood.Joined ρ' ρ ↔ ρ'.1 ⊂ ρ.1 ∧ ρ.1.card = ρ'.1.card + 1 := by
  unfold TransvCZAlmostGood.Joined
  rw [dim_sd, dim_sd]
  have h1 := card_pos_sd ρ
  have h2 := card_pos_sd ρ'
  constructor
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩
  · rintro ⟨h, h'⟩; exact ⟨h, by omega⟩

omit hY in
lemma sd_cofaces (ρ : SD Y) :
    (Finset.univ.filter (fun τ : SD Y => TransvCZAlmostGood.Joined ρ τ)).card ≤
      (Finset.univ.filter (· ≤ carrier ρ)).card + (Finset.univ.filter (fun x => carrier ρ ≤ x)).card := by
  refine le_trans ?_ (Finset.card_union_le _ _)
  apply Finset.card_le_card_of_injOn
    (fun τ : SD Y => if h : (τ.1 \ ρ.1).Nonempty then h.choose else carrier ρ)
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ
    rw [joined_sd] at hτ
    have hne : (τ.1 \ ρ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hτ.1.not_subset h)
    simp only [dif_pos hne, Finset.coe_union, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_union, Set.mem_setOf_eq]
    have hx := hne.choose_spec
    have hxτ : hne.choose ∈ τ.1 := (Finset.mem_sdiff.mp hx).1
    have hcτ : carrier ρ ∈ τ.1 := hτ.1.subset (carrier_mem ρ)
    by_cases he : hne.choose = carrier ρ
    · left; rw [he]
    · rcases τ.2.2 hxτ hcτ he with h | h
      · left; exact h
      · right; exact h
  · intro τ1 h1 τ2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    rw [joined_sd] at h1 h2
    have hne1 : (τ1.1 \ ρ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h1.1.not_subset h)
    have hne2 : (τ2.1 \ ρ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h2.1.not_subset h)
    simp only [dif_pos hne1, dif_pos hne2] at heq
    have key : ∀ (τ : SD Y) (hτ : ρ.1 ⊂ τ.1 ∧ τ.1.card = ρ.1.card + 1) (hne : (τ.1 \ ρ.1).Nonempty),
        τ.1 = insert hne.choose ρ.1 := by
      intro τ hτ hne
      have hx := Finset.mem_sdiff.mp hne.choose_spec
      symm
      apply Finset.eq_of_subset_of_card_le
      · exact Finset.insert_subset hx.1 hτ.1.subset
      · rw [Finset.card_insert_of_notMem hx.2]; omega
    apply Subtype.ext
    rw [key τ1 h1 hne1, key τ2 h2 hne2, heq]

omit hY in
lemma sd_faces (ρ : SD Y) :
    (Finset.univ.filter (fun τ : SD Y => TransvCZAlmostGood.Joined τ ρ)).card ≤ ρ.1.card := by
  apply Finset.card_le_card_of_injOn
    (fun τ : SD Y => if h : (ρ.1 \ τ.1).Nonempty then h.choose else carrier ρ)
  · intro τ hτ
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hτ
    rw [joined_sd] at hτ
    have hne : (ρ.1 \ τ.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hτ.1.not_subset h)
    simp only [dif_pos hne, Finset.mem_coe]
    exact (Finset.mem_sdiff.mp hne.choose_spec).1
  · intro τ1 h1 τ2 h2 heq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at h1 h2
    rw [joined_sd] at h1 h2
    have hne1 : (ρ.1 \ τ1.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h1.1.not_subset h)
    have hne2 : (ρ.1 \ τ2.1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => h2.1.not_subset h)
    simp only [dif_pos hne1, dif_pos hne2] at heq
    have key : ∀ (τ : SD Y) (hτ : τ.1 ⊂ ρ.1 ∧ ρ.1.card = τ.1.card + 1) (hne : (ρ.1 \ τ.1).Nonempty),
        τ.1 = ρ.1.erase hne.choose := by
      intro τ hτ hne
      have hx := Finset.mem_sdiff.mp hne.choose_spec
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        exact Finset.mem_erase.mpr ⟨fun h => hx.2 (h ▸ hy), hτ.1.subset hy⟩
      · rw [Finset.card_erase_of_mem hx.1]; omega
    apply Subtype.ext
    rw [key τ1 h1 hne1, key τ2 h2 hne2, heq]

lemma chain_card_le (D : ℕ) (hD : ∀ σ : Y, dim σ ≤ D) (ρ : SD Y) : ρ.1.card ≤ D + 1 := by
  have : ρ.1.card ≤ (Finset.range (D + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => dim x)
    · intro x _
      simp only [Finset.coe_range, Set.mem_Iio]
      have := hD x; omega
    · intro x hx y hy hxy
      by_contra hne
      rcases ρ.2.2 hx hy hne with h | h
      · have := hY.dim_strictMono (lt_of_le_of_ne h hne); simp at hxy; omega
      · have := hY.dim_strictMono (lt_of_le_of_ne h (Ne.symm hne)); simp at hxy; omega
  simpa using this


/-! ### Sparsity of cup and cap products -/

section products

omit hY

variable {K : Type} [Field K] (A : (SD Y → K) →ₗ[K] (Y → K))

lemma approxCo_congr (F : PSheaf K Y) (α α' : Cochain F) (ρ : SD Y)
    (h : ∀ σ ≤ carrier ρ, α σ = α' σ) : sheafApproxCo A F α ρ = sheafApproxCo A F α' ρ := by
  simp only [sheafApproxCo, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases hσ : σ ≤ carrier ρ
  · simp only [hσ, ↓reduceDIte]
    show Acoef A ρ σ • F.map hσ (α σ) = Acoef A ρ σ • F.map hσ (α' σ)
    rw [h σ hσ]
  · simp only [hσ, ↓reduceDIte]
    rfl

lemma simpCup_congr (p q : ℕ) (F G : PSheaf K (SD Y)) (α α' : Cochain F) (β β' : Cochain G)
    (ρ : SD Y) (hα : ∀ ρ' ≤ ρ, α ρ' = α' ρ') (hβ : ∀ ρ' ≤ ρ, β ρ' = β' ρ') :
    simpCup (sdOSC Y) p q F G α β ρ = simpCup (sdOSC Y) p q F G α' β' ρ := by
  unfold simpCup
  by_cases h0 : ρ.1.card = p + q + 1
  · simp only [h0, ↓reduceIte]
    by_cases h1 : frontFace ρ.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : backFace ρ.1 p ∈ (sdOSC Y).faces
      · simp only [h2, ↓reduceDIte]
        have e1 := hα (⟨frontFace ρ.1 p, h1⟩ : (sdOSC Y).Simp) (Finset.filter_subset _ _)
        have e2 := hβ (⟨backFace ρ.1 p, h2⟩ : (sdOSC Y).Simp) (Finset.filter_subset _ _)
        rw [e1, e2]
      · simp only [h2, ↓reduceDIte]
    · simp only [h1, ↓reduceDIte]
  · simp only [h0, ↓reduceIte]

lemma subdivCo_congr (F : PSheaf K Y) (γ γ' : Cochain (sdSheaf F)) (c : Y)
    (h : ∀ ρ : SD Y, carrier ρ = c → dim ρ = dim c → γ ρ = γ' ρ) :
    sheafSubdivCo F γ c = sheafSubdivCo F γ' c := by
  simp only [sheafSubdivCo, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hρ : carrier ρ = c ∧ dim ρ = dim c
  · simp only [hρ, and_self, ↓reduceDIte]
    show F.map _ (γ ρ) = F.map _ (γ' ρ)
    rw [h ρ hρ.1 hρ.2]
  · simp only [hρ, ↓reduceDIte]
    rfl

lemma cup_congr (p q : ℕ) (F G : PSheaf K Y) (α α' : Cochain F) (β β' : Cochain G) (c : Y)
    (hα : ∀ σ ≤ c, α σ = α' σ) (hβ : ∀ σ ≤ c, β σ = β' σ) :
    cellCup A p q F G α β c = cellCup A p q F G α' β' c := by
  unfold cellCup
  apply subdivCo_congr
  intro ρ hρ _
  apply simpCup_congr
  · intro ρ' hρ'
    apply approxCo_congr
    intro σ hσ
    exact hα σ (le_trans hσ (hρ ▸ carrier_monotone hρ'))
  · intro ρ' hρ'
    apply approxCo_congr
    intro σ hσ
    exact hβ σ (le_trans hσ (hρ ▸ carrier_monotone hρ'))

lemma cup_zero (p q : ℕ) (F G : PSheaf K Y) (α : Cochain F) (β : Cochain G) (c : Y)
    (hc : dim c ≠ p + q) : cellCup A p q F G α β c = 0 := by
  unfold cellCup
  have key : ∀ γ : Cochain (sdSheaf (F.tensor G)),
      (∀ ρ : SD Y, carrier ρ = c → dim ρ = dim c → γ ρ = 0) → sheafSubdivCo (F.tensor G) γ c = 0 := by
    intro γ hγ
    rw [subdivCo_congr (F.tensor G) γ 0 c hγ, map_zero]
    rfl
  apply key
  intro ρ _ hdim
  have hne : ¬ (ρ.1.card = p + q + 1) := by
    intro h
    apply hc
    rw [← hdim, dim_sd]
    omega
  unfold simpCup
  rw [if_neg hne]
  rfl


lemma approx_congr (G : PSheaf K Y) (y y' : Chain (sdSheaf G)) (σ : Y)
    (h : ∀ ρ : SD Y, σ ≤ carrier ρ → y ρ = y' ρ) : sheafApprox A G y σ = sheafApprox A G y' σ := by
  simp only [sheafApprox, LinearMap.pi_apply, LinearMap.coe_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro ρ _
  by_cases hσ : σ ≤ carrier ρ
  · simp only [hσ, ↓reduceDIte]
    show Acoef A ρ σ • (G.map hσ).dualMap (y ρ) = Acoef A ρ σ • (G.map hσ).dualMap (y' ρ)
    rw [h ρ hσ]
  · simp only [hσ, ↓reduceDIte]
    rfl

lemma simpCap_congr (p q : ℕ) (F G : PSheaf K (SD Y)) (α α' : Cochain F) (x x' : Chain (F.tensor G))
    (τ : SD Y)
    (hx : ∀ ρ' : SD Y, ρ'.1.card = p + q + 1 → backFace ρ'.1 p = τ.1 → x ρ' = x' ρ')
    (hα : ∀ ρ' : SD Y, ρ'.1.card = p + q + 1 → backFace ρ'.1 p = τ.1 → x ρ' ≠ 0 →
      ∀ ρ'' ≤ ρ', α ρ'' = α' ρ'') :
    simpCap (sdOSC Y) p q F G α x τ = simpCap (sdOSC Y) p q F G α' x' τ := by
  unfold simpCap
  apply Finset.sum_congr rfl
  intro ρ' _
  by_cases h0 : ρ'.1.card = p + q + 1 ∧ backFace ρ'.1 p = τ.1
  · simp only [h0, and_self, ↓reduceDIte]
    by_cases h1 : frontFace ρ'.1 p ∈ (sdOSC Y).faces
    · simp only [h1, ↓reduceDIte]
      have ex := hx ρ' h0.1 h0.2
      by_cases hz : x ρ' = 0
      · have hz' : x' ρ' = 0 := by rw [← ex]; exact hz
        rw [hz, hz']
        rfl
      · have e1 := hα ρ' h0.1 h0.2 hz (⟨frontFace ρ'.1 p, h1⟩ : (sdOSC Y).Simp) (Finset.filter_subset _ _)
        rw [ex, e1]
    · simp only [h1, ↓reduceDIte]
  · simp only [h0, ↓reduceDIte]

lemma subdiv_apply (F : PSheaf K Y) (x : Chain F) (ρ : SD Y) (h : dim ρ = dim (carrier ρ)) :
    sheafSubdiv F x ρ = x (carrier ρ) := by
  simp only [sheafSubdiv, LinearMap.pi_apply]
  simp only [h, ↓reduceIte]
  rfl

lemma subdiv_apply_zero (F : PSheaf K Y) (x : Chain F) (ρ : SD Y) (h : ¬ dim ρ = dim (carrier ρ)) :
    sheafSubdiv F x ρ = 0 := by
  simp only [sheafSubdiv, LinearMap.pi_apply]
  simp only [h, ↓reduceIte]
  rfl

lemma cap_congr (p q : ℕ) (F G : PSheaf K Y) (α α' : Cochain F) (x x' : Chain (F.tensor G)) (σ : Y)
    (hx : ∀ c : Y, σ ≤ c → dim c = p + q → x c = x' c)
    (hα : ∀ a c : Y, σ ≤ c → dim c = p + q → a ≤ c → α a = α' a) :
    cellCap A p q F G α x σ = cellCap A p q F G α' x' σ := by
  unfold cellCap
  apply approx_congr
  intro ρ hρ
  apply simpCap_congr
  · intro ρ' hcard hback
    have hsub : ρ ≤ ρ' := by
      show ρ.1 ⊆ ρ'.1
      rw [← hback]; exact Finset.filter_subset _ _
    have hσc : σ ≤ carrier ρ' := le_trans hρ (carrier_monotone hsub)
    by_cases hd : dim ρ' = dim (carrier ρ')
    · rw [subdiv_apply _ _ _ hd, subdiv_apply _ _ _ hd]
      apply hx _ hσc
      rw [← hd, dim_sd, hcard]; omega
    · rw [subdiv_apply_zero _ _ _ hd, subdiv_apply_zero _ _ _ hd]
  · intro ρ' hcard hback hne ρ'' hρ''
    have hsub : ρ ≤ ρ' := by
      show ρ.1 ⊆ ρ'.1
      rw [← hback]; exact Finset.filter_subset _ _
    have hσc : σ ≤ carrier ρ' := le_trans hρ (carrier_monotone hsub)
    have hd : dim ρ' = dim (carrier ρ') := by
      by_contra hd
      exact hne (subdiv_apply_zero _ _ _ hd)
    apply approxCo_congr
    intro a ha
    apply hα a (carrier ρ') hσc
    · rw [← hd, dim_sd, hcard]; omega
    · exact le_trans ha (carrier_monotone hρ'')

end products

end P315

open P315 in
theorem solution {K : Type} [Field K] [Fintype K] [CharP K 2] (X : ℕ → Type)
    [∀ n, PartialOrder (X n)] [∀ n, Fintype (X n)] [∀ n, CellPoset (X n)]
    (hreg : ∀ n, IsRegularCellPoset (X n)) (w : ℕ) (hsp : SparseFamily X w) :
    (∀ D : ℕ, (∀ n (σ : X n), dim σ ≤ D) →
      ∃ w' : ℕ, SparseFamily (fun n => SD (X n)) w' ∧
        (∀ n, LinSparse (subdivMap K (X n)) w') ∧
        ∀ A : (n : ℕ) → (SD (X n) → K) →ₗ[K] (X n → K), (∀ n, IsApproxInverse (A n)) →
          ∀ n, LinSparse (A n) w') ∧
    ∀ p q : ℕ, ∃ w' : ℕ,
      ∀ A : (n : ℕ) → (SD (X n) → K) →ₗ[K] (X n → K), (∀ n, IsApproxInverse (A n)) →
        ∀ (F G : (n : ℕ) → PSheaf K (X n)) (n : ℕ),
          BilinSparse (cellCup (A n) p q (F n) (G n)) w' ∧
            BilinSparse (cellCap (A n) p q (F n) (G n)) w' := by
  have hfac : ∀ n (σ : X n), (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined τ σ)).card ≤ w :=
    fun n σ => (hsp n σ).2
  have hcof : ∀ n (σ : X n), (Finset.univ.filter (fun τ => TransvCZAlmostGood.Joined σ τ)).card ≤ w :=
    fun n σ => (hsp n σ).1
  constructor
  · intro D hD
    refine ⟨2 * (Bd w D) + D + 1 + (Bd w D) * 2 ^ (Bd w D) + 2 ^ (Bd w D), ?_, ?_, ?_⟩
    · intro n ρ
      constructor
      · refine le_trans (sd_cofaces ρ) ?_
        have h1 := le_trans (card_below (hreg n) w (hfac n) (carrier ρ)) (Bd_mono w (hD n _))
        have h2 := card_above_bdd (hreg n) w (hcof n) D (hD n) (carrier ρ)
        (generalize (2:ℕ) ^ Bd w D = T at *; omega)
      · refine le_trans (sd_faces ρ) ?_
        have := chain_card_le (hreg n) D (hD n) ρ
        (generalize (2:ℕ) ^ Bd w D = T at *; omega)
    · intro n
      constructor
      · intro ρ
        have : (Finset.univ.filter (fun a => subdivMap K (X n) (Pi.single a 1) ρ ≠ 0)) ⊆ {carrier ρ} := by
          intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          simp only [subdivMap, LinearMap.coe_mk, AddHom.coe_mk] at ha
          rw [Finset.mem_singleton]
          by_contra hne
          apply ha
          split_ifs
          · simp [Pi.single_apply, Ne.symm hne]
          · rfl
        have h1 := Finset.card_le_card this
        rw [Finset.card_singleton] at h1
        (generalize (2:ℕ) ^ Bd w D = T at *; omega)
      · intro a
        have hsub : (Finset.univ.filter (fun ρ => subdivMap K (X n) (Pi.single a 1) ρ ≠ 0)) ⊆
            Finset.univ.filter (fun ρ : SD (X n) => carrier ρ = a) := by
          intro ρ hρ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
          simp only [subdivMap, LinearMap.coe_mk, AddHom.coe_mk] at hρ
          by_contra hne
          apply hρ
          split_ifs
          · simp [Pi.single_apply, hne]
          · rfl
        have h1 := le_trans (Finset.card_le_card hsub) (card_carrier_eq a)
        have h2 : 2 ^ (Finset.univ.filter (· ≤ a)).card ≤ 2 ^ (Bd w D) :=
          Nat.pow_le_pow_right (by norm_num)
            (le_trans (card_below (hreg n) w (hfac n) a) (Bd_mono w (hD n _)))
        (generalize (2:ℕ) ^ Bd w D = T at *; omega)
    · intro A hA n
      constructor
      · intro σ
        have hsub : (Finset.univ.filter (fun ρ => A n (Pi.single ρ 1) σ ≠ 0)) ⊆
            (Finset.univ.filter (fun c => σ ≤ c)).biUnion
              (fun c => Finset.univ.filter (fun ρ : SD (X n) => carrier ρ = c)) := by
          intro ρ hρ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ
          have := ((hA n).carrier_cond ρ σ hρ).1
          apply Finset.mem_biUnion.mpr
          exact ⟨carrier ρ, by simpa using this, by simp⟩
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        calc ∑ c ∈ Finset.univ.filter (fun c => σ ≤ c),
              (Finset.univ.filter (fun ρ : SD (X n) => carrier ρ = c)).card
            ≤ ∑ c ∈ Finset.univ.filter (fun c => σ ≤ c), 2 ^ (Bd w D) := by
              apply Finset.sum_le_sum
              intro c _
              refine le_trans (card_carrier_eq c) ?_
              exact Nat.pow_le_pow_right (by norm_num)
                (le_trans (card_below (hreg n) w (hfac n) c) (Bd_mono w (hD n _)))
          _ = (Finset.univ.filter (fun c => σ ≤ c)).card * 2 ^ (Bd w D) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (Bd w D) * 2 ^ (Bd w D) := Nat.mul_le_mul_right _ (card_above_bdd (hreg n) w (hcof n) D (hD n) σ)
          _ ≤ 2 * (Bd w D) + D + 1 + (Bd w D) * 2 ^ (Bd w D) + 2 ^ (Bd w D) := by (generalize (2:ℕ) ^ Bd w D = T at *; omega)
      · intro ρ
        have hsub : (Finset.univ.filter (fun σ => A n (Pi.single ρ 1) σ ≠ 0)) ⊆
            Finset.univ.filter (· ≤ carrier ρ) := by
          intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
          exact ((hA n).carrier_cond ρ σ hσ).1
        have h1 := le_trans (Finset.card_le_card hsub)
          (le_trans (card_below (hreg n) w (hfac n) (carrier ρ)) (Bd_mono w (hD n _)))
        (generalize (2:ℕ) ^ Bd w D = T at *; omega)
  · intro p q
    refine ⟨((w + 1) ^ (p + q)) * (Bd w (p + q)) + ((w + 1) ^ (p + q)) + (Bd w (p + q)), ?_⟩
    intro A hA F G n
    constructor
    · -- the cup product
      refine ⟨fun c => if dim c = p + q then Finset.univ.filter (· ≤ c) else ∅,
        fun c => if dim c = p + q then Finset.univ.filter (· ≤ c) else ∅, ?_, ?_, ?_, ?_⟩
      · intro c
        by_cases hc : dim c = p + q
        · simp only [hc, ↓reduceIte]
          have := card_below (hreg n) w (hfac n) c
          rw [hc] at this
          constructor <;> (generalize (w + 1) ^ (p + q) = U at *; omega)
        · simp only [hc, ↓reduceIte, Finset.card_empty]
          constructor <;> (generalize (w + 1) ^ (p + q) = U at *; omega)
      · intro a
        dsimp only
        have hsub : Finset.univ.filter (fun c => a ∈ (if dim c = p + q then
            Finset.univ.filter (· ≤ c) else ∅)) ⊆ Finset.univ.filter (fun c => a ≤ c ∧ dim c = p + q) := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          split_ifs at hc with h
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            exact ⟨hc, h⟩
          · simp at hc
        have := le_trans (Finset.card_le_card hsub) (card_above_N (hreg n) w (hcof n) a (p + q))
        (generalize (w + 1) ^ (p + q) = U at *; omega)
      · intro a
        dsimp only
        have hsub : Finset.univ.filter (fun c => a ∈ (if dim c = p + q then
            Finset.univ.filter (· ≤ c) else ∅)) ⊆ Finset.univ.filter (fun c => a ≤ c ∧ dim c = p + q) := by
          intro c hc
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
          split_ifs at hc with h
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
            exact ⟨hc, h⟩
          · simp at hc
        have := le_trans (Finset.card_le_card hsub) (card_above_N (hreg n) w (hcof n) a (p + q))
        (generalize (w + 1) ^ (p + q) = U at *; omega)
      · intro c α α' β β' hα hβ
        by_cases hc : dim c = p + q
        · apply cup_congr
          · intro σ hσ
            apply hα
            simp only [hc, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hσ
          · intro σ hσ
            apply hβ
            simp only [hc, ↓reduceIte, Finset.mem_filter, Finset.mem_univ, true_and]
            exact hσ
        · rw [cup_zero _ _ _ _ _ _ _ _ hc, cup_zero _ _ _ _ _ _ _ _ hc]
    · -- the cap product
      refine ⟨fun σ => (Finset.univ.filter (fun c => σ ≤ c ∧ dim c = p + q)).biUnion
          (fun c => Finset.univ.filter (· ≤ c)),
        fun σ => Finset.univ.filter (fun c => σ ≤ c ∧ dim c = p + q), ?_, ?_, ?_, ?_⟩
      · intro σ
        dsimp only
        have h2 := card_above_N (hreg n) w (hcof n) σ (p + q)
        constructor
        · refine le_trans Finset.card_biUnion_le ?_
          calc ∑ c ∈ Finset.univ.filter (fun c => σ ≤ c ∧ dim c = p + q),
                (Finset.univ.filter (· ≤ c)).card
              ≤ ∑ c ∈ Finset.univ.filter (fun c => σ ≤ c ∧ dim c = p + q), (Bd w (p + q)) := by
                apply Finset.sum_le_sum
                intro c hc
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
                have := card_below (hreg n) w (hfac n) c
                rw [hc.2] at this
                exact this
            _ = (Finset.univ.filter (fun c => σ ≤ c ∧ dim c = p + q)).card * (Bd w (p + q)) := by
                rw [Finset.sum_const, smul_eq_mul]
            _ ≤ ((w + 1) ^ (p + q)) * (Bd w (p + q)) := Nat.mul_le_mul_right _ h2
            _ ≤ ((w + 1) ^ (p + q)) * (Bd w (p + q)) + ((w + 1) ^ (p + q)) + (Bd w (p + q)) := by (generalize (w + 1) ^ (p + q) = U at *; omega)
        · (generalize (w + 1) ^ (p + q) = U at *; omega)
      · intro a
        dsimp only
        have hsub : Finset.univ.filter (fun σ => a ∈ (Finset.univ.filter
            (fun c => σ ≤ c ∧ dim c = p + q)).biUnion (fun c => Finset.univ.filter (· ≤ c))) ⊆
            (Finset.univ.filter (fun c => a ≤ c ∧ dim c = p + q)).biUnion
              (fun c => Finset.univ.filter (· ≤ c)) := by
          intro σ hσ
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hσ ⊢
          obtain ⟨c, ⟨h1, h2⟩, h3⟩ := hσ
          exact ⟨c, ⟨h3, h2⟩, h1⟩
        refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
        calc ∑ c ∈ Finset.univ.filter (fun c => a ≤ c ∧ dim c = p + q),
              (Finset.univ.filter (· ≤ c)).card
            ≤ ∑ c ∈ Finset.univ.filter (fun c => a ≤ c ∧ dim c = p + q), (Bd w (p + q)) := by
              apply Finset.sum_le_sum
              intro c hc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
              have := card_below (hreg n) w (hfac n) c
              rw [hc.2] at this
              exact this
          _ = (Finset.univ.filter (fun c => a ≤ c ∧ dim c = p + q)).card * (Bd w (p + q)) := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ((w + 1) ^ (p + q)) * (Bd w (p + q)) := Nat.mul_le_mul_right _ (card_above_N (hreg n) w (hcof n) a (p + q))
          _ ≤ ((w + 1) ^ (p + q)) * (Bd w (p + q)) + ((w + 1) ^ (p + q)) + (Bd w (p + q)) := by (generalize (w + 1) ^ (p + q) = U at *; omega)
      · intro b
        dsimp only
        by_cases hb : dim b = p + q
        · have hsub : Finset.univ.filter (fun σ => b ∈ Finset.univ.filter
              (fun c => σ ≤ c ∧ dim c = p + q)) ⊆ Finset.univ.filter (· ≤ b) := by
            intro σ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
            exact hσ.1
          have := card_below (hreg n) w (hfac n) b
          rw [hb] at this
          have := le_trans (Finset.card_le_card hsub) this
          (generalize (w + 1) ^ (p + q) = U at *; omega)
        · have : Finset.univ.filter (fun σ => b ∈ Finset.univ.filter
              (fun c => σ ≤ c ∧ dim c = p + q)) = ∅ := by
            apply Finset.filter_false_of_mem
            intro σ _ hσ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
            exact hb hσ.2
          rw [this, Finset.card_empty]
          exact Nat.zero_le _
      · intro σ α α' x x' hα hx
        apply cap_congr
        · intro c h1 h2
          apply hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h1, h2⟩
        · intro a c h1 h2 h3
          apply hα
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨c, ⟨h1, h2⟩, h3⟩
