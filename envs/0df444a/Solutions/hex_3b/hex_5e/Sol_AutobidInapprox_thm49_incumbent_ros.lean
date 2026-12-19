-- Prove2me | solution 1 for AutobidInapprox.thm49_incumbent_ros
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:17:40.937824+00:00
-- url     : https://prove2.me/submissions/dd65361d-f609-475a-90b8-4aeeed6d2844

import Mathlib
import Definitions.hex_2d.hex_47.Def_AutobidInapprox_WelfareCspInstance
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_12.hex_27.Thm_AutobidInapprox_wcsp_restrict_seq
import Theorems.hex_b4.hex_ca.Thm_AutobidInapprox_thm49_clause_msafe

noncomputable section
open Classical
open AutobidInapprox

namespace WIR

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem ho_le {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ) (i : N)
    (j : S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i', i' ≠ i → I.bid m i' j ≤ c) :
    I.highestOther m i j ≤ c :=
  (Finset.fold_max_le _).2 ⟨hc, fun i' hi' => h i' (by simp at hi'; exact hi')⟩

theorem bid_le_ho {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (m : N → ℝ)
    {i i' : N} (h : i' ≠ i) (j : S) : I.bid m i' j ≤ I.highestOther m i j :=
  (Finset.le_fold_max _).2 (Or.inr ⟨i', by simp [h], le_rfl⟩)

variable (d : ℕ) (L ι : Type) [Fintype L] [Fintype ι] (cl : ι → Finset (Fin d × L))
  (η M K ε : ℝ)

lemma vown_pos (hε : 0 < ε) (c : ι) (k : Fin 2) :
    0 < (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, k)) (Sum.inr (c, k)) := by
  fin_cases k
  · simp [wcspInstance]; linarith
  · simp [wcspInstance]

lemma vJ_other (c c' : ι) (k : Fin 2) (h : (c', k) ≠ (c, 1)) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, 1)) (Sum.inr (c', k)) = 0 := by
  by_cases hc : c = c'
  · subst hc
    fin_cases k
    · simp [wcspInstance]
    · exact absurd rfl h
  · simp [wcspInstance, hc]

lemma vJJ (c : ι) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, 1)) (Sum.inr (c, 1)) = 1 := by
  simp [wcspInstance]

lemma vCJ (c : ι) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c, 0)) (Sum.inr (c, 1)) = (1 + ε) / M := by
  simp [wcspInstance]

lemma vL_inc (p : Fin d × L) (c : ι) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inl p) (Sum.inr (c, 1)) = 0 := by
  simp [wcspInstance]

lemma vO_inc (c c' : ι) (a : Fin 2) (h : c' ≠ c) :
    (wcspInstance d L ι cl η M K ε).val (Sum.inr (c', a)) (Sum.inr (c, 1)) = 0 := by
  simp [wcspInstance, h]

end WIR

open WIR in
theorem solution (d : ℕ) (L ι : Type) [Fintype L] [Nonempty L] [Fintype ι]
    (cl : ι → Finset (Fin d × L)) (η M K ε α β μ : ℝ) (hη : 0 < η) (hK : 0 < K) (hε : 0 < ε)
    (hεM : 1 + ε < M) (hμ : 0 ≤ μ) (T : ℕ) (m : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → ℝ)
    (x : ℕ → (Fin d × L) ⊕ (ι × Fin 2) → (Fin d × Option L) ⊕ (ι × Fin 2) → ℝ)
    (hresp : (wcspInstance d L ι cl η M K ε).IsResponsive T α β μ m x) (c : ι) (t₁ : ℕ)
    (ht₁ : t₁ ≤ T) :
    μ * t₁ + ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) ≥
      ∑ τ ∈ Finset.Icc (t₁ + 1) T, (1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) *
        ((1 + ε) / M * m τ (Sum.inr (c, 0))) - β * T := by
  have hM0 : 0 < M := by linarith
  obtain ⟨hseq, hsafe, _⟩ := hresp
  obtain ⟨hz1, hz2, _⟩ :=
    wcsp_restrict_seq d L ι cl η M K ε β hη hK (by linarith) hε T m x hseq
  obtain ⟨hT, hauc, hros⟩ := hseq
  set W := wcspInstance d L ι cl η M K ε with hW
  have hIM : W.M = M := rfl
  have hms := (thm49_clause_msafe d L ι cl η M K ε μ hη hK hε hεM c).2
  have hCJ : (Sum.inr (c, 0) : (Fin d × L) ⊕ (ι × Fin 2)) ≠ Sum.inr (c, 1) := by simp
  -- the incumbent's value and payment in every round
  have hround : ∀ τ ∈ Finset.Icc 1 T,
      (∑ j, x τ (Sum.inr (c, 1)) j * W.val (Sum.inr (c, 1)) j =
        1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) ∧
      (∑ j, x τ (Sum.inr (c, 1)) j * W.highestOther (m τ) (Sum.inr (c, 1)) j =
        (1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1))) * ((1 + ε) / M * m τ (Sum.inr (c, 0)))) := by
    intro τ hτ
    obtain ⟨hm, hx, htop, hcol⟩ := hauc τ hτ
    have hmJ := (hm (Sum.inr (c, 1))).1
    -- the incumbent wins nothing but the incumbent clause item
    have hJz : ∀ j, j ≠ (Sum.inr (c, 1) : (Fin d × Option L) ⊕ (ι × Fin 2)) →
        x τ (Sum.inr (c, 1)) j = 0 := by
      rintro (q | ⟨c', k⟩) hj
      · exact hz1 τ hτ _ q
      · by_contra hne
        have hpos := lt_of_le_of_ne (hx (Sum.inr (c, 1)) _).1 (Ne.symm hne)
        have hck : (c', k) ≠ (c, 1) := fun h => hj (by rw [h])
        have h1 := htop _ _ hpos (Sum.inr (c', k))
        simp only [Instance.bid] at h1
        rw [vJ_other d L ι cl η M K ε c c' k hck, mul_zero] at h1
        have hv := vown_pos d L ι cl η M K ε hε c' k
        have hm1 := (hm (Sum.inr (c', k))).1
        nlinarith
    -- only `C` and `J` share the incumbent clause item
    have hshare : x τ (Sum.inr (c, 1)) (Sum.inr (c, 1)) =
        1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1)) := by
      have h := hcol (Sum.inr (c, 1))
      rw [Fintype.sum_eq_add (Sum.inr (c, 0)) (Sum.inr (c, 1)) hCJ] at h
      · linarith
      · rintro (p | ⟨c', a⟩) ⟨h0, h1⟩
        · exact hz2 τ hτ p _
        · have hc' : c' ≠ c := by
            intro h; subst h
            fin_cases a
            · exact h0 rfl
            · exact h1 rfl
          by_contra hne
          have hpos := lt_of_le_of_ne (hx (Sum.inr (c', a)) _).1 (Ne.symm hne)
          have h2 := htop _ _ hpos (Sum.inr (c, 1))
          simp only [Instance.bid] at h2
          rw [vO_inc d L ι cl η M K ε c c' a hc', mul_zero, vJJ] at h2
          linarith
    -- the price the incumbent faces is `C`'s bid
    have hho : W.highestOther (m τ) (Sum.inr (c, 1)) (Sum.inr (c, 1)) =
        (1 + ε) / M * m τ (Sum.inr (c, 0)) := by
      have hmC := (hm (Sum.inr (c, 0))).1
      apply le_antisymm
      · apply ho_le _ _ _ _ (by positivity)
        rintro (p | ⟨c', a⟩) hne
        · simp only [Instance.bid]; rw [vL_inc, mul_zero]; positivity
        · by_cases hc : c' = c
          · subst hc
            fin_cases a
            · simp only [Instance.bid, Fin.zero_eta]; rw [vCJ]; ring_nf; exact le_rfl
            · exact absurd rfl hne
          · simp only [Instance.bid]; rw [vO_inc d L ι cl η M K ε c c' a hc, mul_zero]
            positivity
      · have := bid_le_ho W (m τ) hCJ (Sum.inr (c, 1))
        simp only [Instance.bid] at this
        rw [vCJ] at this
        linarith
    constructor
    · rw [Fintype.sum_eq_single (Sum.inr (c, 1)) (fun j hj => by rw [hJz j hj, zero_mul]),
        hshare, vJJ, mul_one]
    · rw [Fintype.sum_eq_single (Sum.inr (c, 1)) (fun j hj => by rw [hJz j hj, zero_mul]),
        hshare, hho]
  -- the incumbent's time-average RoS constraint, multiplied by `T`
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  set v : ℕ → ℝ := fun τ => 1 - x τ (Sum.inr (c, 0)) (Sum.inr (c, 1)) with hv
  set P : ℕ → ℝ := fun τ => v τ * ((1 + ε) / M * m τ (Sum.inr (c, 0))) with hP
  have hros' : ∑ τ ∈ Finset.Icc 1 T, P τ - β * T ≤ ∑ τ ∈ Finset.Icc 1 T, v τ := by
    have h := hros (Sum.inr (c, 1))
    rw [Finset.sum_congr rfl (fun τ hτ => (hround τ hτ).1),
      Finset.sum_congr rfl (fun τ hτ => (hround τ hτ).2)] at h
    have h2 := mul_le_mul_of_nonneg_left (ge_iff_le.mp h) hTpos.le
    have e1 : (T : ℝ) * (1 / T * ∑ τ ∈ Finset.Icc 1 T, v τ) = ∑ τ ∈ Finset.Icc 1 T, v τ := by
      field_simp
    have e2 : (T : ℝ) * (1 / T * ∑ τ ∈ Finset.Icc 1 T, P τ - β) =
        ∑ τ ∈ Finset.Icc 1 T, P τ - β * T := by
      field_simp
    rw [e1, e2] at h2
    exact h2
  -- split `[1, T]` at `t₁`
  have hI : Finset.Icc 1 T = Finset.Ioc 0 T := by ext τ; simp; omega
  have hI1 : Finset.Icc 1 t₁ = Finset.Ioc 0 t₁ := by ext τ; simp; omega
  have hI2 : Finset.Icc (t₁ + 1) T = Finset.Ioc t₁ T := by ext τ; simp
  have hsplit : ∀ f : ℕ → ℝ, ∑ τ ∈ Finset.Icc 1 T, f τ =
      ∑ τ ∈ Finset.Icc 1 t₁, f τ + ∑ τ ∈ Finset.Icc (t₁ + 1) T, f τ := by
    intro f
    rw [hI, hI1, hI2, Finset.sum_Ioc_consecutive f (Nat.zero_le t₁) ht₁]
  -- in the first `t₁` rounds the incumbent gains at most `μ` per round
  have hfirst : ∑ τ ∈ Finset.Icc 1 t₁, (v τ - P τ) ≤ μ * t₁ := by
    calc ∑ τ ∈ Finset.Icc 1 t₁, (v τ - P τ) ≤ ∑ _τ ∈ Finset.Icc 1 t₁, μ := by
          apply Finset.sum_le_sum
          intro τ hτ
          have hτT : τ ∈ Finset.Icc 1 T := by simp only [Finset.mem_Icc] at hτ ⊢; omega
          obtain ⟨hm, hx, _, _⟩ := hauc τ hτT
          have hx01 := hx (Sum.inr (c, 0)) (Sum.inr (c, 1))
          have hsC := hsafe (Sum.inr (c, 0)) τ hτT
          have hbid : 1 - μ ≤ (1 + ε) / M * m τ (Sum.inr (c, 0)) := by
            rw [← hms]
            have := mul_le_mul_of_nonneg_right hsC (by positivity : (0 : ℝ) ≤ (1 + ε) / M)
            linarith
          have hv0 : 0 ≤ v τ := by simp only [hv]; linarith [hx01.2]
          have hv1 : v τ ≤ 1 := by simp only [hv]; linarith [hx01.1]
          show v τ - v τ * ((1 + ε) / M * m τ (Sum.inr (c, 0))) ≤ μ
          nlinarith
      _ = μ * t₁ := by rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [mul_comm]
  have hsv := hsplit v
  have hsP := hsplit P
  have hdiff : ∑ τ ∈ Finset.Icc 1 t₁, (v τ - P τ) =
      ∑ τ ∈ Finset.Icc 1 t₁, v τ - ∑ τ ∈ Finset.Icc 1 t₁, P τ := Finset.sum_sub_distrib _ _
  show μ * t₁ + ∑ τ ∈ Finset.Icc (t₁ + 1) T, v τ ≥ ∑ τ ∈ Finset.Icc (t₁ + 1) T, P τ - β * T
  linarith
