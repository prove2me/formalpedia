-- Prove2me | solution 1 for NLTMGauged.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:19:31.53915+00:00
-- url     : https://prove2.me/submissions/1f84c703-8374-4275-a7ce-ed060e741037

import Mathlib
import Definitions.hex_1d.hex_98.Def_NLTMGauged_Cone

open Matrix

open NLTMGauged

namespace W77L12

variable {F : Type} [Field F]

lemma fwt_add_le {ι : Type} [Fintype ι] (x y : ι → F) : fwt (x + y) ≤ fwt x + fwt y := by
  classical
  unfold fwt
  calc (Finset.univ.filter fun i => (x + y) i ≠ 0).card
      ≤ ((Finset.univ.filter fun i => x i ≠ 0) ∪ (Finset.univ.filter fun i => y i ≠ 0)).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Pi.add_apply] at hi ⊢
        by_contra h
        rw [not_or, not_not, not_not] at h
        exact hi (by rw [h.1, h.2, add_zero])
    _ ≤ _ := Finset.card_union_le _ _

lemma fwt_neg {ι : Type} [Fintype ι] (x : ι → F) : fwt (-x) = fwt x := by
  classical
  unfold fwt
  congr 1
  apply Finset.filter_congr
  intro i _
  simp

lemma fwt_sub_le {ι : Type} [Fintype ι] (x y : ι → F) : fwt (x - y) ≤ fwt x + fwt y := by
  rw [sub_eq_add_neg]
  calc fwt (x + -y) ≤ fwt x + fwt (-y) := fwt_add_le _ _
    _ = fwt x + fwt y := by rw [fwt_neg]

lemma fwt_le_card {ι : Type} [Fintype ι] (x : ι → F) : fwt x ≤ Fintype.card ι := by
  classical
  unfold fwt
  exact (Finset.card_filter_le _ _).trans (by simp)

lemma fwt_sum {α β : Type} [Fintype α] [Fintype β] (z : α ⊕ β → F) :
    fwt z = fwt (z ∘ Sum.inl) + fwt (z ∘ Sum.inr) := by
  classical
  unfold fwt
  rw [← Finset.card_disjSum]
  congr 1
  ext i
  cases i <;> simp

lemma fwt_elim {α β : Type} [Fintype α] [Fintype β] (f : α → F) (g : β → F) :
    fwt (Sum.elim f g) = fwt f + fwt g := by
  rw [fwt_sum]
  rfl

lemma fwt_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Fin m → F) : fwt (w ∘ σ) = fwt w := by
  classical
  unfold fwt
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simpa using hj

lemma permMat_mulVec {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Fin m → F) :
    permMat σ *ᵥ w = w ∘ σ := by
  ext i
  simp [permMat, Matrix.mulVec, dotProduct]

lemma permMat_transpose_mulVec {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Fin m → F) :
    (permMat σ)ᵀ *ᵥ w = w ∘ σ.symm := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, permMat, Matrix.of_apply,
    Function.comp]
  rw [Finset.sum_eq_single (σ.symm i)]
  · simp
  · intro j _ hj
    rw [if_neg, zero_mul]
    intro h
    apply hj
    rw [h]
    simp
  · simp

lemma fwt_oneSubPerm_le {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Fin m → F) :
    (fwt ((1 - permMat σ) *ᵥ w) : ℝ) ≤ 2 * fwt w := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, permMat_mulVec]
  have h := fwt_sub_le w (w ∘ σ)
  rw [fwt_comp_perm] at h
  have h' : (fwt (w - w ∘ σ) : ℝ) ≤ (fwt w : ℝ) + fwt w := by exact_mod_cast h
  linarith

lemma fwt_oneSubPermT_le {m : ℕ} (σ : Equiv.Perm (Fin m)) (w : Fin m → F) :
    (fwt ((1 - permMat σ)ᵀ *ᵥ w) : ℝ) ≤ 2 * fwt w := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mulVec, Matrix.one_mulVec,
    permMat_transpose_mulVec]
  have h := fwt_sub_le w (w ∘ σ.symm)
  rw [fwt_comp_perm] at h
  have h' : (fwt (w - w ∘ σ.symm) : ℝ) ≤ (fwt w : ℝ) + fwt w := by exact_mod_cast h
  linarith


lemma elim_eq_zero {α β : Type} {f : α → F} {g : β → F} (h : Sum.elim f g = 0) :
    f = 0 ∧ g = 0 :=
  ⟨funext fun i => by simpa using congrFun h (Sum.inl i),
    funext fun i => by simpa using congrFun h (Sum.inr i)⟩

/-- Core of the distance estimate for a cone-type (lower triangular) differential. -/
lemma dist_core {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁]
    [Fintype β₂] [Fintype γ₁] [Fintype γ₂]
    (a : Matrix β₁ α₁ F) (p : Matrix β₂ α₁ F) (b : Matrix β₂ α₂ F)
    (a' : Matrix γ₁ β₁ F) (p' : Matrix γ₂ β₁ F) (b' : Matrix γ₂ β₂ F)
    (hrel : ∀ w, b' *ᵥ (p *ᵥ w) = p' *ᵥ (a *ᵥ w))
    (hp : ∀ w, (fwt (p *ᵥ w) : ℝ) ≤ 2 * fwt w)
    (h2 : ∀ t : γ₂ → F, t + t = 0)
    (D ε : ℝ) (hε : 0 < ε)
    (hNa : NontrivialWeightGE a a' D) (hXa : ExpansionGE a ε) (hNb : NontrivialWeightGE b b' D)
    (u : β₁ → F) (w : β₂ → F) (hu : a' *ᵥ u = 0) (huw : p' *ᵥ u + b' *ᵥ w = 0)
    (hnt : ¬ ∃ u' w', a *ᵥ u' = u ∧ p *ᵥ u' + b *ᵥ w' = w) :
    ε * D ≤ (ε + 2) * ((fwt u : ℝ) + fwt w) := by
  have hu0 : (0:ℝ) ≤ fwt u := Nat.cast_nonneg _
  have hw0 : (0:ℝ) ≤ fwt w := Nat.cast_nonneg _
  by_cases hr : ∃ y, a *ᵥ y = u
  · obtain ⟨y, rfl⟩ := hr
    obtain ⟨k, hk, hk'⟩ := hXa y
    have hau' : a *ᵥ (y - k) = a *ᵥ y := by rw [Matrix.mulVec_sub, hk, sub_zero]
    have hb'w'' : b' *ᵥ (w - p *ᵥ (y - k)) = 0 := by
      have e : b' *ᵥ (w - p *ᵥ (y - k)) =
          (p' *ᵥ (a *ᵥ y) + b' *ᵥ w) - (p' *ᵥ (a *ᵥ y) + p' *ᵥ (a *ᵥ y)) := by
        rw [Matrix.mulVec_sub, hrel, hau']
        abel
      rw [e, huw, h2, sub_zero]
    have hnt' : ¬ ∃ w', b *ᵥ w' = w - p *ᵥ (y - k) := by
      rintro ⟨w', hw'⟩
      exact hnt ⟨y - k, w', hau', by rw [hw']; abel⟩
    have hD := hNb _ hb'w'' hnt'
    have h1 := fwt_sub_le w (p *ᵥ (y - k))
    have h1' : (fwt (w - p *ᵥ (y - k)) : ℝ) ≤ fwt w + fwt (p *ᵥ (y - k)) := by exact_mod_cast h1
    have h3 := hp (y - k)
    have hyk : (0:ℝ) ≤ fwt (y - k) := Nat.cast_nonneg _
    have hDle : D ≤ fwt w + 2 * fwt (y - k) := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hDle hε.le]
  · have hD := hNa u hu hr
    nlinarith

/-- Core of the expansion estimate for a cone-type (lower triangular) differential. -/
lemma exp_core {α₁ α₂ β₁ β₂ γ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [Fintype γ]
    (a : Matrix β₁ α₁ F) (p : Matrix β₂ α₁ F) (b : Matrix β₂ α₂ F)
    (b' : Matrix γ β₂ F) (p' : Matrix γ β₁ F)
    (hrel : ∀ w, b' *ᵥ (p *ᵥ w) = p' *ᵥ (a *ᵥ w)) (hbb : ∀ w, b' *ᵥ (b *ᵥ w) = 0)
    (hp : ∀ w, (fwt (p *ᵥ w) : ℝ) ≤ 2 * fwt w)
    (ε D L εE : ℝ) (hε : 0 < ε) (hεE : 0 ≤ εE)
    (hXa : ExpansionGE a ε) (hXb : ExpansionGE b ε) (hNb : NontrivialWeightGE b b' D)
    (hcard : (Fintype.card α₁ : ℝ) + Fintype.card α₂ ≤ L)
    (hE1 : εE * (ε + 2) ≤ ε ^ 2) (hE2 : εE * L * (ε + 2) ≤ ε * D)
    (u : α₁ → F) (w : α₂ → F) :
    ∃ u₀ w₀, a *ᵥ u₀ = 0 ∧ p *ᵥ u₀ + b *ᵥ w₀ = 0 ∧
      εE * ((fwt (u - u₀) : ℝ) + fwt (w - w₀)) ≤
        (fwt (a *ᵥ u) : ℝ) + fwt (p *ᵥ u + b *ᵥ w) := by
  obtain ⟨k, hk, hk'⟩ := hXa u
  have hb'z : b' *ᵥ (p *ᵥ k + b *ᵥ w) = 0 := by
    rw [Matrix.mulVec_add, hrel, hk, Matrix.mulVec_zero, zero_add, hbb]
  have hzle : (fwt (p *ᵥ k + b *ᵥ w) : ℝ) ≤ fwt (p *ᵥ u + b *ᵥ w) + 2 * fwt (u - k) := by
    have e : p *ᵥ k + b *ᵥ w = (p *ᵥ u + b *ᵥ w) - p *ᵥ (u - k) := by
      rw [Matrix.mulVec_sub]; abel
    rw [e]
    have h1 := fwt_sub_le (p *ᵥ u + b *ᵥ w) (p *ᵥ (u - k))
    have h1' : (fwt ((p *ᵥ u + b *ᵥ w) - p *ᵥ (u - k)) : ℝ) ≤
        fwt (p *ᵥ u + b *ᵥ w) + fwt (p *ᵥ (u - k)) := by exact_mod_cast h1
    have h2 := hp (u - k)
    linarith
  have hA0 : (0:ℝ) ≤ fwt (a *ᵥ u) := Nat.cast_nonneg _
  have hB0 : (0:ℝ) ≤ fwt (p *ᵥ u + b *ᵥ w) := Nat.cast_nonneg _
  have hx0 : (0:ℝ) ≤ fwt (u - k) := Nat.cast_nonneg _
  by_cases hr : ∃ w₁, b *ᵥ w₁ = p *ᵥ k + b *ᵥ w
  · obtain ⟨w₁, hw₁⟩ := hr
    obtain ⟨k', hk'0, hk''⟩ := hXb w₁
    have hbw : b *ᵥ (w₁ - k') = p *ᵥ k + b *ᵥ w := by
      rw [Matrix.mulVec_sub, hk'0, sub_zero, hw₁]
    refine ⟨k, w - (w₁ - k'), hk, ?_, ?_⟩
    · rw [Matrix.mulVec_sub, hbw]; abel
    · have e1 : w - (w - (w₁ - k')) = w₁ - k' := by abel
      rw [e1]
      have hk3 : ε * (fwt (w₁ - k') : ℝ) ≤ fwt (p *ᵥ k + b *ᵥ w) := by
        rw [← hw₁]; exact hk''
      have hy0 : (0:ℝ) ≤ fwt (w₁ - k') := Nat.cast_nonneg _
      have s1 : ε ^ 2 * ((fwt (u - k) : ℝ) + fwt (w₁ - k')) ≤
          (ε + 2) * ((fwt (a *ᵥ u) : ℝ) + fwt (p *ᵥ u + b *ᵥ w)) := by
        nlinarith [mul_le_mul_of_nonneg_left hk' hε.le, mul_le_mul_of_nonneg_left hk3 hε.le,
          mul_le_mul_of_nonneg_left hzle hε.le]
      have s2 : εE * (ε + 2) * ((fwt (u - k) : ℝ) + fwt (w₁ - k')) ≤
          ε ^ 2 * ((fwt (u - k) : ℝ) + fwt (w₁ - k')) :=
        mul_le_mul_of_nonneg_right hE1 (by positivity)
      have s3 : (ε + 2) * (εE * ((fwt (u - k) : ℝ) + fwt (w₁ - k'))) ≤
          (ε + 2) * ((fwt (a *ᵥ u) : ℝ) + fwt (p *ᵥ u + b *ᵥ w)) := by
        nlinarith
      exact le_of_mul_le_mul_left s3 (by linarith)
  · refine ⟨0, 0, Matrix.mulVec_zero _, by simp, ?_⟩
    have hD := hNb _ hb'z hr
    simp only [sub_zero]
    have hu := fwt_le_card u
    have hw := fwt_le_card w
    have hu' : (fwt u : ℝ) ≤ Fintype.card α₁ := by exact_mod_cast hu
    have hw' : (fwt w : ℝ) ≤ Fintype.card α₂ := by exact_mod_cast hw
    have s1 : ε * D ≤ (ε + 2) * ((fwt (a *ᵥ u) : ℝ) + fwt (p *ᵥ u + b *ᵥ w)) := by
      nlinarith [mul_le_mul_of_nonneg_left hk' hε.le, mul_le_mul_of_nonneg_left hzle hε.le]
    have s2 : εE * ((fwt u : ℝ) + fwt w) ≤ εE * L :=
      mul_le_mul_of_nonneg_left (by linarith) hεE
    have s3 : (ε + 2) * (εE * ((fwt u : ℝ) + fwt w)) ≤
        (ε + 2) * ((fwt (a *ᵥ u) : ℝ) + fwt (p *ᵥ u + b *ᵥ w)) := by
      nlinarith
    exact le_of_mul_le_mul_left s3 (by linarith)


lemma dist_lower {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁]
    [Fintype β₂] [Fintype γ₁] [Fintype γ₂]
    (a : Matrix β₁ α₁ F) (p : Matrix β₂ α₁ F) (b : Matrix β₂ α₂ F)
    (a' : Matrix γ₁ β₁ F) (p' : Matrix γ₂ β₁ F) (b' : Matrix γ₂ β₂ F)
    (hrel : ∀ w, b' *ᵥ (p *ᵥ w) = p' *ᵥ (a *ᵥ w))
    (hp : ∀ w, (fwt (p *ᵥ w) : ℝ) ≤ 2 * fwt w)
    (h2 : ∀ t : γ₂ → F, t + t = 0)
    (D ε : ℝ) (hε : 0 < ε)
    (hNa : NontrivialWeightGE a a' D) (hXa : ExpansionGE a ε) (hNb : NontrivialWeightGE b b' D) :
    NontrivialWeightGE (fromBlocks a 0 p b) (fromBlocks a' 0 p' b') (ε * D / (ε + 2)) := by
  intro z hz hnt
  rw [Matrix.fromBlocks_mulVec] at hz
  simp only [Matrix.zero_mulVec, add_zero] at hz
  obtain ⟨hz1, hz2⟩ := elim_eq_zero hz
  have key := dist_core a p b a' p' b' hrel hp h2 D ε hε hNa hXa hNb (z ∘ Sum.inl)
    (z ∘ Sum.inr) hz1 hz2 (by
      rintro ⟨u', w', h1, h2'⟩
      apply hnt
      refine ⟨Sum.elim u' w', ?_⟩
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, h1, h2']
      exact Sum.elim_comp_inl_inr z)
  rw [fwt_sum z]
  push_cast
  rw [div_le_iff₀ (by linarith)]
  nlinarith [key]

lemma dist_upper {α₁ α₂ β₁ β₂ γ₁ γ₂ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁]
    [Fintype β₂] [Fintype γ₁] [Fintype γ₂]
    (a : Matrix β₁ α₁ F) (p : Matrix β₂ α₁ F) (b : Matrix β₂ α₂ F)
    (a' : Matrix γ₁ β₁ F) (p' : Matrix γ₂ β₁ F) (b' : Matrix γ₂ β₂ F)
    (hrel : ∀ w, b' *ᵥ (p *ᵥ w) = p' *ᵥ (a *ᵥ w))
    (hp : ∀ w, (fwt (p *ᵥ w) : ℝ) ≤ 2 * fwt w)
    (h2 : ∀ t : γ₂ → F, t + t = 0)
    (D ε : ℝ) (hε : 0 < ε)
    (hNa : NontrivialWeightGE a a' D) (hXa : ExpansionGE a ε) (hNb : NontrivialWeightGE b b' D) :
    NontrivialWeightGE (fromBlocks b p 0 a) (fromBlocks b' p' 0 a') (ε * D / (ε + 2)) := by
  intro z hz hnt
  rw [Matrix.fromBlocks_mulVec] at hz
  simp only [Matrix.zero_mulVec, zero_add] at hz
  obtain ⟨hz1, hz2⟩ := elim_eq_zero hz
  have key := dist_core a p b a' p' b' hrel hp h2 D ε hε hNa hXa hNb (z ∘ Sum.inr)
    (z ∘ Sum.inl) hz2 (by rw [add_comm]; exact hz1) (by
      rintro ⟨u', w', h1, h2'⟩
      apply hnt
      refine ⟨Sum.elim w' u', ?_⟩
      rw [Matrix.fromBlocks_mulVec]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, h1]
      rw [add_comm, h2']
      exact Sum.elim_comp_inl_inr z)
  rw [fwt_sum z]
  push_cast
  rw [div_le_iff₀ (by linarith)]
  nlinarith [key]

lemma exp_lower {α₁ α₂ β₁ β₂ γ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [Fintype γ]
    (a : Matrix β₁ α₁ F) (p : Matrix β₂ α₁ F) (b : Matrix β₂ α₂ F)
    (b' : Matrix γ β₂ F) (p' : Matrix γ β₁ F)
    (hrel : ∀ w, b' *ᵥ (p *ᵥ w) = p' *ᵥ (a *ᵥ w)) (hbb : ∀ w, b' *ᵥ (b *ᵥ w) = 0)
    (hp : ∀ w, (fwt (p *ᵥ w) : ℝ) ≤ 2 * fwt w)
    (ε D L εE : ℝ) (hε : 0 < ε) (hεE : 0 ≤ εE)
    (hXa : ExpansionGE a ε) (hXb : ExpansionGE b ε) (hNb : NontrivialWeightGE b b' D)
    (hcard : (Fintype.card α₁ : ℝ) + Fintype.card α₂ ≤ L)
    (hE1 : εE * (ε + 2) ≤ ε ^ 2) (hE2 : εE * L * (ε + 2) ≤ ε * D) :
    ExpansionGE (fromBlocks a 0 p b) εE := by
  intro z
  obtain ⟨u₀, w₀, h1, h2, h3⟩ := exp_core a p b b' p' hrel hbb hp ε D L εE hε hεE hXa hXb hNb
    hcard hE1 hE2 (z ∘ Sum.inl) (z ∘ Sum.inr)
  refine ⟨Sum.elim u₀ w₀, ?_, ?_⟩
  · rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, add_zero, h1, h2]
    exact Sum.elim_zero_zero
  · rw [Matrix.fromBlocks_mulVec, fwt_elim, fwt_sum]
    simp only [Matrix.zero_mulVec, add_zero]
    have e1 : (z - Sum.elim u₀ w₀) ∘ Sum.inl = z ∘ Sum.inl - u₀ := by ext i; simp
    have e2 : (z - Sum.elim u₀ w₀) ∘ Sum.inr = z ∘ Sum.inr - w₀ := by ext i; simp
    rw [e1, e2]
    push_cast
    exact h3

lemma exp_upper {α₁ α₂ β₁ β₂ γ : Type} [Fintype α₁] [Fintype α₂] [Fintype β₁] [Fintype β₂]
    [Fintype γ]
    (a : Matrix β₁ α₁ F) (p : Matrix β₂ α₁ F) (b : Matrix β₂ α₂ F)
    (b' : Matrix γ β₂ F) (p' : Matrix γ β₁ F)
    (hrel : ∀ w, b' *ᵥ (p *ᵥ w) = p' *ᵥ (a *ᵥ w)) (hbb : ∀ w, b' *ᵥ (b *ᵥ w) = 0)
    (hp : ∀ w, (fwt (p *ᵥ w) : ℝ) ≤ 2 * fwt w)
    (ε D L εE : ℝ) (hε : 0 < ε) (hεE : 0 ≤ εE)
    (hXa : ExpansionGE a ε) (hXb : ExpansionGE b ε) (hNb : NontrivialWeightGE b b' D)
    (hcard : (Fintype.card α₁ : ℝ) + Fintype.card α₂ ≤ L)
    (hE1 : εE * (ε + 2) ≤ ε ^ 2) (hE2 : εE * L * (ε + 2) ≤ ε * D) :
    ExpansionGE (fromBlocks b p 0 a) εE := by
  intro z
  obtain ⟨u₀, w₀, h1, h2, h3⟩ := exp_core a p b b' p' hrel hbb hp ε D L εE hε hεE hXa hXb hNb
    hcard hE1 hE2 (z ∘ Sum.inr) (z ∘ Sum.inl)
  refine ⟨Sum.elim w₀ u₀, ?_, ?_⟩
  · rw [Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec, zero_add, h1]
    rw [add_comm, h2]
    exact Sum.elim_zero_zero
  · rw [Matrix.fromBlocks_mulVec, fwt_elim, fwt_sum]
    simp only [Matrix.zero_mulVec, zero_add]
    have e1 : (z - Sum.elim w₀ u₀) ∘ Sum.inl = z ∘ Sum.inl - w₀ := by ext i; simp
    have e2 : (z - Sum.elim w₀ u₀) ∘ Sum.inr = z ∘ Sum.inr - u₀ := by ext i; simp
    rw [e1, e2, add_comm (b *ᵥ _) (p *ᵥ _)]
    push_cast
    nlinarith [h3]

end W77L12

open W77L12 in
theorem solution (F : Type) [Field F] [Fintype F] [CharP F 2] (K c ε : ℝ) (hK : 0 < K)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ cE εE : ℝ, 0 < cE ∧ 0 < εE ∧
      ∀ (C : CochainCx F) (ρ : (j : ℕ) → Equiv.Perm (Fin (C.dim j))) (v : ℕ),
        (∀ j, C.d (j + 1) * C.d j = 0) →
        (∀ j (x : Fin (C.dim j) → F),
          C.d j *ᵥ (permMat (ρ j) *ᵥ x) = permMat (ρ (j + 1)) *ᵥ (C.d j *ᵥ x)) →
        (∀ j ≤ 4, (C.dim j : ℝ) ≤ K * v) →
        NontrivialWeightGE (C.d 1) (C.d 2) (c * v) → NontrivialWeightGE (C.d 2) (C.d 3) (c * v) →
        NontrivialWeightGE (C.d 1)ᵀ (C.d 0)ᵀ (c * v) →
        NontrivialWeightGE (C.d 2)ᵀ (C.d 1)ᵀ (c * v) →
        NontrivialWeightGE (C.d 3)ᵀ (C.d 2)ᵀ (c * v) →
        ExpansionGE (C.d 1) ε → ExpansionGE (C.d 2) ε → ExpansionGE (C.d 3) ε →
        ExpansionGE (C.d 1)ᵀ ε → ExpansionGE (C.d 2)ᵀ ε →
        NontrivialWeightGE (coneMat C ρ 1) (coneMat C ρ 2) (cE * v) ∧
        NontrivialWeightGE (coneMat C ρ 1)ᵀ (coneMat C ρ 0)ᵀ (cE * v) ∧
        NontrivialWeightGE (coneMat C ρ 2)ᵀ (coneMat C ρ 1)ᵀ (cE * v) ∧
        ExpansionGE (coneMat C ρ 1) εE ∧ ExpansionGE (coneMat C ρ 2) εE ∧
        ExpansionGE (coneMat C ρ 1)ᵀ εE := by
  set εE : ℝ := min (ε ^ 2 / (ε + 2)) (ε * c / (2 * K * (ε + 2))) with hεEdef
  have hεE0 : 0 < εE := lt_min (by positivity) (by positivity)
  refine ⟨ε * c / (ε + 2), εE, by positivity, hεE0, ?_⟩
  intro C ρ v hcx hcomm hdim hN12 hN23 hT10 hT21 hT32 hX1 hX2 hX3 hXT1 hXT2
  have h2 : ∀ {ι : Type} (t : ι → F), t + t = 0 := by
    intro ι t
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero (t i)
  have hmat : ∀ j, C.d j * permMat (ρ j) = permMat (ρ (j + 1)) * C.d j := by
    intro j
    ext i k
    have h := hcomm j (Pi.single k 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h
    exact congrFun h i
  have hrelL : ∀ j (w : Fin (C.dim (j + 1)) → F),
      C.d (j + 1) *ᵥ ((1 - permMat (ρ (j + 1))) *ᵥ w) =
        (1 - permMat (ρ (j + 1 + 1))) *ᵥ (C.d (j + 1) *ᵥ w) := by
    intro j w
    rw [Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.one_mulVec, hcomm, Matrix.sub_mulVec,
      Matrix.one_mulVec]
  have hrelT : ∀ j (w : Fin (C.dim (j + 1)) → F),
      (C.d j)ᵀ *ᵥ ((1 - permMat (ρ (j + 1)))ᵀ *ᵥ w) =
        (1 - permMat (ρ j))ᵀ *ᵥ ((C.d j)ᵀ *ᵥ w) := by
    intro j w
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
      ← Matrix.transpose_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
    erw [hmat j]
    rfl
  have hzeroL : ∀ j (w : Fin (C.dim j) → F), C.d (j + 1) *ᵥ (C.d j *ᵥ w) = 0 := by
    intro j w
    rw [Matrix.mulVec_mulVec, hcx, Matrix.zero_mulVec]
  have hzeroT : ∀ j (w : Fin (C.dim (j + 1 + 1)) → F),
      (C.d j)ᵀ *ᵥ ((C.d (j + 1))ᵀ *ᵥ w) = 0 := by
    intro j w
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, hcx, Matrix.transpose_zero,
      Matrix.zero_mulVec]
  have hv0 : (0:ℝ) ≤ v := Nat.cast_nonneg v
  have hd : ∀ j ≤ 4, (Fintype.card (Fin (C.dim j)) : ℝ) ≤ K * v := by
    intro j hj
    rw [Fintype.card_fin]
    exact hdim j hj
  have hE1 : εE * (ε + 2) ≤ ε ^ 2 := by
    have h := min_le_left (ε ^ 2 / (ε + 2)) (ε * c / (2 * K * (ε + 2)))
    rw [← hεEdef, le_div_iff₀ (by linarith)] at h
    exact h
  have hE2 : εE * (2 * K * v) * (ε + 2) ≤ ε * (c * v) := by
    have h := min_le_right (ε ^ 2 / (ε + 2)) (ε * c / (2 * K * (ε + 2)))
    rw [← hεEdef, le_div_iff₀ (by positivity)] at h
    nlinarith [mul_le_mul_of_nonneg_right h hv0]
  have hcE : ε * c / (ε + 2) * v = ε * (c * v) / (ε + 2) := by ring
  rw [hcE]
  have eT1 : (coneMat C ρ 1)ᵀ = fromBlocks (C.d 2)ᵀ (1 - permMat (ρ 2))ᵀ 0 (C.d 1)ᵀ := by
    unfold coneMat
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  have eT0 : (coneMat C ρ 0)ᵀ = fromBlocks (C.d 1)ᵀ (1 - permMat (ρ 1))ᵀ 0 (C.d 0)ᵀ := by
    unfold coneMat
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  have eT2 : (coneMat C ρ 2)ᵀ = fromBlocks (C.d 3)ᵀ (1 - permMat (ρ 3))ᵀ 0 (C.d 2)ᵀ := by
    unfold coneMat
    rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact dist_lower (C.d 2) (1 - permMat (ρ 2)) (C.d 1) (C.d 3) (1 - permMat (ρ 3)) (C.d 2)
      (hrelL 1) (fwt_oneSubPerm_le (ρ 2)) h2 (c * v) ε hε hN23 hX2 hN12
  · rw [eT1, eT0]
    exact dist_upper (C.d 1)ᵀ (1 - permMat (ρ 2))ᵀ (C.d 2)ᵀ (C.d 0)ᵀ (1 - permMat (ρ 1))ᵀ
      (C.d 1)ᵀ (hrelT 1) (fwt_oneSubPermT_le (ρ 2)) h2 (c * v) ε hε hT10 hXT1 hT21
  · rw [eT2, eT1]
    exact dist_upper (C.d 2)ᵀ (1 - permMat (ρ 3))ᵀ (C.d 3)ᵀ (C.d 1)ᵀ (1 - permMat (ρ 2))ᵀ
      (C.d 2)ᵀ (hrelT 2) (fwt_oneSubPermT_le (ρ 3)) h2 (c * v) ε hε hT21 hXT2 hT32
  · exact exp_lower (C.d 2) (1 - permMat (ρ 2)) (C.d 1) (C.d 2) (1 - permMat (ρ 3))
      (hrelL 1) (hzeroL 1) (fwt_oneSubPerm_le (ρ 2)) ε (c * v) (2 * K * v) εE hε hεE0.le
      hX2 hX1 hN12 (by linarith [hd 2 (by norm_num), hd 1 (by norm_num)]) hE1 hE2
  · exact exp_lower (C.d 3) (1 - permMat (ρ 3)) (C.d 2) (C.d 3) (1 - permMat (ρ 4))
      (hrelL 2) (hzeroL 2) (fwt_oneSubPerm_le (ρ 3)) ε (c * v) (2 * K * v) εE hε hεE0.le
      hX3 hX2 hN23 (by linarith [hd 3 (by norm_num), hd 2 (by norm_num)]) hE1 hE2
  · rw [eT1]
    exact exp_upper (C.d 1)ᵀ (1 - permMat (ρ 2))ᵀ (C.d 2)ᵀ (C.d 1)ᵀ (1 - permMat (ρ 1))ᵀ
      (hrelT 1) (hzeroT 1) (fwt_oneSubPermT_le (ρ 2)) ε (c * v) (2 * K * v) εE hε hεE0.le
      hXT1 hXT2 hT21 (by linarith [hd 2 (by norm_num), hd 3 (by norm_num)]) hE1 hE2
