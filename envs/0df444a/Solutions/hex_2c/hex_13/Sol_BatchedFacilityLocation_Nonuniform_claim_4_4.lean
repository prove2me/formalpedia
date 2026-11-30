-- Prove2me | solution 1 for BatchedFacilityLocation.Nonuniform.claim_4_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:35:30.804419+00:00
-- url     : https://prove2.me/submissions/01eb03b0-f936-4098-a392-3539051a877a

import Mathlib
import Definitions.hex_50.hex_6e.Def_BFL_Step
open MeasureTheory
open scoped ENNReal
open BatchedFacilityLocation.Nonuniform BatchedFacilityLocation.Nonuniform.Lib
noncomputable section
open Classical
namespace BFLClaimT
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem Mset_eq_of_no_level (f : S → ℝ) {T₁ T₂ : ℝ} (h12 : T₁ ≤ T₂)
    (h : ∀ t : Lev f, ¬ (T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)) : Mset f T₁ = Mset f T₂ := by
  ext y
  simp only [Mset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hy; exact hy.trans h12
  · intro hy
    by_contra hlt
    push Not at hlt
    exact h ⟨fhat f y, fhat_mem_levels f y⟩ ⟨hlt, hy⟩
theorem tele_aux (f : S → ℝ) (Φ : Finset S → ℝ≥0∞) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A) :
    ∀ (n : ℕ) (T₁ T₂ : ℝ), T₁ ≤ T₂ →
      (Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).card = n →
      ∑ t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂),
          (Φ (MsetLt f t) - Φ (Mset f t)) = Φ (Mset f T₁) - Φ (Mset f T₂) := by
  intro n
  induction n with
  | zero =>
    intro T₁ T₂ h12 hc
    rw [Finset.card_eq_zero] at hc
    rw [hc, Finset.sum_empty]
    have hM : Mset f T₁ = Mset f T₂ := by
      apply Mset_eq_of_no_level f h12
      intro t ht
      have hmem : t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩
      rw [hc] at hmem
      simp at hmem
    rw [hM, tsub_self]
  | succ n ih =>
    intro T₁ T₂ h12 hc
    have hne : (Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).Nonempty := by
      rw [← Finset.card_pos, hc]; omega
    obtain ⟨t₀, ht₀def⟩ : ∃ t₀, t₀ =
        (Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).min' hne := ⟨_, rfl⟩
    have ht₀s : t₀ ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂) := by
      rw [ht₀def]; exact Finset.min'_mem _ hne
    have ht₀' : T₁ < (t₀ : ℝ) ∧ (t₀ : ℝ) ≤ T₂ := (Finset.mem_filter.1 ht₀s).2
    have hmin : ∀ t : Lev f, T₁ < (t : ℝ) → (t : ℝ) ≤ T₂ → (t₀ : ℝ) ≤ t := by
      intro t h1 h2
      have : t₀ ≤ t := by
        rw [ht₀def]; exact Finset.min'_le _ t (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)
      exact_mod_cast this
    have hss : Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂) =
        insert t₀ (Finset.univ.filter (fun t : Lev f => (t₀ : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T₂)) := by
      ext t
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases hte : t = t₀
        · exact Or.inl hte
        · right
          refine ⟨?_, h2⟩
          have hle := hmin t h1 h2
          have hne' : (t₀ : ℝ) ≠ t := fun h => hte (Subtype.ext h.symm)
          exact lt_of_le_of_ne hle hne'
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ht₀'
        · exact ⟨ht₀'.1.trans h1, h2⟩
    have hnot : t₀ ∉ Finset.univ.filter (fun t : Lev f => (t₀ : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T₂) := by
      simp
    have hc' : (Finset.univ.filter (fun t : Lev f => (t₀ : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T₂)).card
        = n := by
      have := Finset.card_insert_of_notMem hnot
      rw [← hss, hc] at this; omega
    have hLt : MsetLt f t₀ = Mset f T₁ := by
      ext y
      simp only [MsetLt, Mset, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        by_contra hle
        push Not at hle
        have := hmin ⟨fhat f y, fhat_mem_levels f y⟩ hle (hy.le.trans ht₀'.2)
        simp only at this
        linarith
      · intro hy; exact lt_of_le_of_lt hy ht₀'.1
    rw [hss, Finset.sum_insert hnot, ih (t₀ : ℝ) T₂ ht₀'.2 hc', hLt]
    exact tsub_add_tsub_cancel (hΦ _ _ (Mset_mono f ht₀'.1.le)) (hΦ _ _ (Mset_mono f ht₀'.2))
theorem tele (f : S → ℝ) (Φ : Finset S → ℝ≥0∞) (hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A)
    (T₁ T₂ : ℝ) (h12 : T₁ ≤ T₂) :
    ∑ t ∈ Finset.univ.filter (fun t : Lev f => T₁ < (t : ℝ) ∧ (t : ℝ) ≤ T₂),
        (Φ (MsetLt f t) - Φ (Mset f t)) = Φ (Mset f T₁) - Φ (Mset f T₂) :=
  tele_aux f Φ hΦ _ T₁ T₂ h12 rfl
def Ttop (f : S → ℝ) : ℝ := ∑ y, fhat f y
theorem fhat_le_Ttop (f : S → ℝ) (y : S) : fhat f y ≤ Ttop f :=
  Finset.single_le_sum (f := fun y => fhat f y) (fun z _ => (fhat_pos f z).le) (Finset.mem_univ y)
theorem lev_le_Ttop (f : S → ℝ) (t : Lev f) : (t : ℝ) ≤ Ttop f := by
  obtain ⟨y, -, hy⟩ := Finset.mem_image.1 t.2
  rw [← hy]; exact fhat_le_Ttop f y
theorem Mset_Ttop (f : S → ℝ) : Mset f (Ttop f) = Finset.univ := by
  ext y; simp [Mset, fhat_le_Ttop]
theorem Mset_zero (f : S → ℝ) : Mset f 0 = ∅ := by
  ext y; simp [Mset, not_le.2 (fhat_pos f y)]
theorem zero_le_Ttop (f : S → ℝ) : (0 : ℝ) ≤ Ttop f :=
  Finset.sum_nonneg (fun z _ => (fhat_pos f z).le)
theorem dset_univ (x : S) : dset x (Finset.univ : Finset S) = 0 := by
  apply le_antisymm _ bot_le
  exact (dset_le_of_mem x (Finset.mem_univ x)).trans (by simp)
theorem filter_pos_le (f : S → ℝ) (T : ℝ) :
    Finset.univ.filter (fun t : Lev f => (0 : ℝ) < (t : ℝ) ∧ (t : ℝ) ≤ T) =
      Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ T) := by
  ext t; simp [lev_pos f t]
theorem filter_gt_Ttop (f : S → ℝ) (T : ℝ) :
    Finset.univ.filter (fun t : Lev f => T < (t : ℝ) ∧ (t : ℝ) ≤ Ttop f) =
      Finset.univ.filter (fun t : Lev f => T < (t : ℝ)) := by
  ext t; simp [lev_le_Ttop f t]
theorem mul_min_div (T a : ℝ≥0∞) (h0 : T ≠ 0) (htop : T ≠ ⊤) :
    T * min 1 (a / T) = min T a := by
  have hm : Monotone (fun y : ℝ≥0∞ => T * y) := fun a b h => by simp only; gcongr
  have := hm.map_min (a := 1) (b := a / T)
  rw [this, mul_one, ENNReal.mul_div_cancel h0 htop]
theorem lev_ofReal_ne_zero (f : S → ℝ) (t : Lev f) : ENNReal.ofReal (t : ℝ) ≠ 0 := by
  simp [lev_pos f t]
theorem gap_bound (g T : ℝ≥0∞) (h0 : T ≠ 0) (htop : T ≠ ⊤) :
    g * (1 - min 1 (g / T)) ≤ T * min 1 (g / T) := by
  rw [mul_min_div T g h0 htop]
  by_cases h : 1 ≤ g / T
  · rw [min_eq_left h, tsub_self, mul_zero]; exact bot_le
  · push Not at h
    have hgT : g ≤ T := by
      have := (ENNReal.div_lt_iff (Or.inl h0) (Or.inl htop)).1 h
      rw [one_mul] at this; exact this.le
    rw [min_eq_right hgT]
    calc g * (1 - min 1 (g / T)) ≤ g * 1 := by gcongr; exact tsub_le_self
      _ = g := mul_one g
end BFLClaimT
namespace BFLClaimT
variable {S : Type*} [Fintype S] [MetricSpace S]
theorem min_add_le' (T a e : ℝ≥0∞) : min T (a + e) ≤ min T a + e := by
  rcases le_total T a with h | h
  · rw [min_eq_left h]; exact (min_le_left _ _).trans le_self_add
  · rw [min_eq_right h]; exact min_le_right _ _
theorem min_sub_eq (a b C : ℝ≥0∞) (hba : b ≤ a) : min a C - b = min C a - min C b := by
  by_cases hCb : C ≤ b
  · rw [min_eq_left hCb, min_eq_left (hCb.trans hba), tsub_self]
    exact tsub_eq_zero_of_le ((min_le_right _ _).trans hCb)
  · push Not at hCb
    rw [min_eq_right hCb.le, min_comm]
theorem psi_mono (C D a b : ℝ≥0∞) (hCD : C ≤ D) (hab : a ≤ b) :
    min D a - min C a ≤ min D b - min C b := by
  by_cases haC : a ≤ C
  · rw [min_eq_right (haC.trans hCD), min_eq_right haC, tsub_self]; exact bot_le
  · push Not at haC
    rw [min_eq_left haC.le, min_eq_left (haC.le.trans hab)]
    exact tsub_le_tsub_right (min_le_min le_rfl hab) _
theorem claim44 (f : S → ℝ) (hf : ∀ y, 0 < f y) (c : S) (F : Finset S) (x : S) :
    ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t ≤
      ∫⁻ u, Ystep f c F x u ∂(stepLaw f) + 3 * ENNReal.ofReal (dist c x) := by
  set DF := dset x F with hDF
  set C := dset c F - ENNReal.ofReal (dist c x) with hC
  set d := ENNReal.ofReal (dist c x) with hd
  have hCD : C ≤ DF := by
    rw [hC, tsub_le_iff_left]
    have := dset_le_add c x F
    rw [hd]; exact this
  have hDC : DF - C ≤ 2 * d := by
    rw [tsub_le_iff_right]
    have h1 := dset_le_add x c F
    have h2 : dset c F ≤ C + d := by rw [hC, hd]; exact le_tsub_add
    rw [dist_comm] at h1
    calc DF ≤ d + dset c F := h1
      _ ≤ d + (C + d) := by gcongr
      _ = 2 * d + C := by ring
  set fc := fhat f c with hfc
  have hmc : ∀ t : Lev f, Measurable
      (fun u : Lev f → ℝ => if certStep f c F x u t then (1 : ℝ≥0∞) else 0) :=
    fun t => Measurable.ite (measurableSet_certStep f c F x t) measurable_const measurable_const
  have hY : ∫⁻ u, Ystep f c F x u ∂(stepLaw f) =
      ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fc),
        min (ENNReal.ofReal (t : ℝ)) (min C (dset x (MsetLt f t)) - min C (dset x (Mset f t))) := by
    unfold Ystep
    rw [lintegral_finsetSum _ (fun t _ => (hmc t).const_mul _)]
    apply Finset.sum_congr rfl; intro t _
    rw [lintegral_const_mul _ (hmc t), lintegral_certStep f hf c F x t,
      mul_min_div _ _ (lev_ofReal_ne_zero f t) ENNReal.ofReal_ne_top,
      min_sub_eq _ _ _ (dset_anti x (MsetLt_subset_Mset f t))]
  have hp : ∀ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t =
      min (ENNReal.ofReal (t : ℝ)) (min DF (dset x (MsetLt f t)) - min DF (dset x (Mset f t))) :=
    fun t => mul_min_div _ _ (lev_ofReal_ne_zero f t) ENNReal.ofReal_ne_top
  let Ψ : Finset S → ℝ≥0∞ := fun M => min DF (dset x M) - min C (dset x M)
  have hΨ : ∀ A B, A ⊆ B → Ψ B ≤ Ψ A := fun A B h => psi_mono C DF _ _ hCD (dset_anti x h)
  have hlow : ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fc),
        ENNReal.ofReal (t : ℝ) * pLottery f F x t ≤
      ∫⁻ u, Ystep f c F x u ∂(stepLaw f) + 2 * d := by
    rw [hY]
    calc ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fc),
          ENNReal.ofReal (t : ℝ) * pLottery f F x t
        ≤ ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fc),
            (min (ENNReal.ofReal (t : ℝ)) (min C (dset x (MsetLt f t)) - min C (dset x (Mset f t)))
              + (Ψ (MsetLt f t) - Ψ (Mset f t))) := by
          apply Finset.sum_le_sum; intro t _
          rw [hp t]
          refine le_trans ?_ (min_add_le' _ _ _)
          apply min_le_min le_rfl
          have ea : min DF (dset x (MsetLt f t)) =
              min C (dset x (MsetLt f t)) + Ψ (MsetLt f t) :=
            (add_tsub_cancel_of_le (min_le_min hCD le_rfl)).symm
          have eb : min DF (dset x (Mset f t)) =
              min C (dset x (Mset f t)) + Ψ (Mset f t) :=
            (add_tsub_cancel_of_le (min_le_min hCD le_rfl)).symm
          rw [ea, eb]
          exact add_tsub_add_le_tsub_add_tsub
      _ = (∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fc),
            min (ENNReal.ofReal (t : ℝ)) (min C (dset x (MsetLt f t)) - min C (dset x (Mset f t))))
          + ∑ t ∈ Finset.univ.filter (fun t : Lev f => (t : ℝ) ≤ fc),
            (Ψ (MsetLt f t) - Ψ (Mset f t)) := Finset.sum_add_distrib
      _ ≤ _ := by
          gcongr
          rw [← filter_pos_le f fc, tele f Ψ hΨ 0 fc (fhat_pos f c).le, Mset_zero]
          calc Ψ ∅ - Ψ (Mset f fc) ≤ Ψ ∅ := tsub_le_self
            _ = DF - C := by simp [Ψ, dset_empty]
            _ ≤ 2 * d := hDC
  have hhigh : ∑ t ∈ Finset.univ.filter (fun t : Lev f => ¬ (t : ℝ) ≤ fc),
        ENNReal.ofReal (t : ℝ) * pLottery f F x t ≤ d := by
    let Φ : Finset S → ℝ≥0∞ := fun M => min DF (dset x M)
    have hΦ : ∀ A B, A ⊆ B → Φ B ≤ Φ A := fun A B h => min_le_min le_rfl (dset_anti x h)
    have hfilt : Finset.univ.filter (fun t : Lev f => ¬ (t : ℝ) ≤ fc) =
        Finset.univ.filter (fun t : Lev f => fc < (t : ℝ) ∧ (t : ℝ) ≤ Ttop f) := by
      rw [filter_gt_Ttop]; ext t; simp
    rw [hfilt]
    calc ∑ t ∈ Finset.univ.filter (fun t : Lev f => fc < (t : ℝ) ∧ (t : ℝ) ≤ Ttop f),
          ENNReal.ofReal (t : ℝ) * pLottery f F x t
        ≤ ∑ t ∈ Finset.univ.filter (fun t : Lev f => fc < (t : ℝ) ∧ (t : ℝ) ≤ Ttop f),
            (Φ (MsetLt f t) - Φ (Mset f t)) := by
          apply Finset.sum_le_sum; intro t _
          rw [hp t]; exact min_le_right _ _
      _ = Φ (Mset f fc) - Φ (Mset f (Ttop f)) := tele f Φ hΦ fc (Ttop f) (fhat_le_Ttop f c)
      _ ≤ Φ (Mset f fc) := tsub_le_self
      _ ≤ dset x (Mset f fc) := min_le_right _ _
      _ ≤ ENNReal.ofReal (dist x c) := dset_le_of_mem x (mem_Mset_fhat f c)
      _ = d := by rw [hd, dist_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Lev f => (t : ℝ) ≤ fc)]
  calc _ ≤ (∫⁻ u, Ystep f c F x u ∂(stepLaw f) + 2 * d) + d := add_le_add hlow hhigh
    _ = _ := by ring
end BFLClaimT
theorem solution {S : Type*} [Fintype S] [MetricSpace S] (f : S → ℝ)
    (hf : ∀ y, 0 < f y) (c : S) (F : Finset S) (x : S) :
    ∑ t : Lev f, ENNReal.ofReal (t : ℝ) * pLottery f F x t ≤
      ∫⁻ u, Ystep f c F x u ∂(stepLaw f) + 3 * ENNReal.ofReal (dist c x) :=
  BFLClaimT.claim44 f hf c F x
