-- Prove2me | solution 1 for CondBasedProd.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T06:06:55.275174+00:00
-- url     : https://prove2.me/submissions/ded8602e-0c48-433c-973f-122682c45b9b

import Mathlib
import Definitions.hex_ca.hex_a8.Def_CondBasedProd_Policy
import Theorems.hex_bf.hex_8c.Thm_CondBasedProd_lemma_1

open Set Filter

namespace CondBasedProdLem2

open CondBasedProd

private noncomputable def ham (M : Model) (y : ℝ) : ℝ :=
  sSup ((fun s => M.r s - M.f s * y) '' Icc 0 M.sbar)

private lemma f_nonneg {M : Model} {s : ℝ} (hs : s ∈ Icc 0 M.sbar) : 0 ≤ M.f s := by
  rw [← M.f_zero]; exact M.f_mono ⟨le_rfl, M.sbar_pos.le⟩ hs hs.1

private lemma isGreatest_ham (M : Model) (lam d : ℝ) :
    IsGreatest ((fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar) (ham M (lam * d)) := by
  have hne : (Icc 0 M.sbar).Nonempty := ⟨0, le_rfl, M.sbar_pos.le⟩
  have hcont : ContinuousOn (fun s => M.r s - M.f s * (lam * d)) (Icc 0 M.sbar) :=
    M.r_cont.sub (M.f_cont.mul continuousOn_const)
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hgr : IsGreatest ((fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar)
      (M.r s₀ - M.f s₀ * (lam * d)) :=
    ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmax hs⟩
  have heq : ham M (lam * d) = M.r s₀ - M.f s₀ * (lam * d) := hgr.csSup_eq
  have himg : (fun s => M.r s - lam * M.f s * d) '' Icc 0 M.sbar =
      (fun s => M.r s - M.f s * (lam * d)) '' Icc 0 M.sbar := by
    congr 1; ext s; ring
  rw [himg, heq]; exact hgr

private lemma ham_antitone (M : Model) : Antitone (ham M) := by
  intro y₁ y₂ hy
  have hgr₁ := isGreatest_ham M 1 y₁
  have hgr₂ := isGreatest_ham M 1 y₂
  simp only [one_mul] at hgr₁ hgr₂
  obtain ⟨s, hs, hs₂⟩ := hgr₂.1
  have hs₁ : M.r s - M.f s * y₁ ≤ ham M y₁ := hgr₁.2 ⟨s, hs, rfl⟩
  have hmul : M.f s * y₁ ≤ M.f s * y₂ := mul_le_mul_of_nonneg_left hy (f_nonneg hs)
  linarith

private lemma r_zero_le_ham (M : Model) (y : ℝ) : M.r 0 ≤ ham M y := by
  have hgr := isGreatest_ham M 1 y
  simp only [one_mul] at hgr
  have h0 := hgr.2 ⟨0, ⟨le_rfl, M.sbar_pos.le⟩, rfl⟩
  simpa [M.f_zero] using h0

private lemma nonpos_of_deriv_nonpos_when_nonneg {w w' : ℝ → ℝ}
    (hw0 : w 0 ≤ 0)
    (hder : ∀ t, 0 ≤ t → HasDerivWithinAt w (w' t) (Ici 0) t)
    (hcond : ∀ t, 0 ≤ t → 0 ≤ w t → w' t ≤ 0) :
    ∀ t, 0 ≤ t → w t ≤ 0 := by
  intro t₁ ht₁
  by_contra hpos; push Not at hpos
  let S : Set ℝ := {t ∈ Icc 0 t₁ | w t ≤ 0}
  have hcont : ContinuousOn w (Ici 0) := fun t ht => (hder t ht).continuousWithinAt
  have hS_ne : S.Nonempty := ⟨0, ⟨le_rfl, ht₁⟩, hw0⟩
  have hS_bdd : BddAbove S := ⟨t₁, fun _ ht => ht.1.2⟩
  have hS_cl : IsClosed S :=
    (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  set t₀ : ℝ := sSup S
  have ht₀_mem : t₀ ∈ S := hS_cl.csSup_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < t₁ := lt_of_le_of_ne ht₀_mem.1.2 (fun h => by linarith [h ▸ ht₀_mem.2])
  have hpos_on : ∀ t ∈ Ioc t₀ t₁, 0 < w t := fun t ht => by
    by_contra hle; push Not at hle
    have htS : t ∈ S := ⟨⟨ht₀_mem.1.1.trans ht.1.le, ht.2⟩, hle⟩
    exact not_lt_of_ge (le_csSup hS_bdd htS) ht.1
  have hanti : AntitoneOn w (Icc t₀ t₁) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := w') (convex_Icc t₀ t₁)
      (hcont.mono fun t ht => ht₀_mem.1.1.trans ht.1)
      (fun t ht => ?_) (fun t ht => ?_)
    · rw [interior_Icc] at ht
      exact (hder t (ht₀_mem.1.1.trans ht.1.le)).mono (fun s hs => ht₀_mem.1.1.trans (interior_subset hs).1)
    · rw [interior_Icc] at ht
      exact hcond t (ht₀_mem.1.1.trans ht.1.le) (hpos_on t ⟨ht.1, ht.2.le⟩).le
  have hle := hanti ⟨le_rfl, ht₀_lt.le⟩ ⟨ht₀_lt.le, le_rfl⟩ ht₀_lt.le
  linarith [ht₀_mem.2]

end CondBasedProdLem2

open CondBasedProd

theorem solution (M : Model) :
    (∀ lam, 0 ≤ lam → ∀ x < M.ξ, ∀ t, 0 ≤ t → optValue M lam (x + 1) t ≤ optValue M lam x t) ∧
    (∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ, MonotoneOn (fun t => optValue M lam x t - M.r 0 * t) (Ici 0)) ∧
    (∀ lam lam', 0 ≤ lam → lam ≤ lam' → ∀ x ≤ M.ξ, ∀ t, 0 ≤ t → optValue M lam' x t ≤ optValue M lam x t) := by
  have hder_opt : ∀ lam, 0 ≤ lam → ∀ y < M.ξ, ∀ τ, 0 ≤ τ →
      HasDerivWithinAt (optValue M lam y)
        (CondBasedProdLem2.ham M (lam * delta M lam y τ)) (Ici 0) τ := fun lam hlam y hy τ hτ => by
    obtain ⟨v, hv_gr, hv_der⟩ := (lemma_1 M lam hlam).1.2.1 y hy τ hτ
    have heq : v = CondBasedProdLem2.ham M (lam * delta M lam y τ) :=
      hv_gr.unique (CondBasedProdLem2.isGreatest_ham M lam (delta M lam y τ))
    rwa [← heq]
  -- 1. Decreasing in `x`
  have hdec_x : ∀ lam, 0 ≤ lam → ∀ x < M.ξ, ∀ t, 0 ≤ t → optValue M lam (x + 1) t ≤ optValue M lam x t := by
    intro lam hlam x hx t ht
    have hHJB := (lemma_1 M lam hlam).1
    suffices h : ∀ d : ℕ, d + 1 ≤ M.ξ → ∀ τ, 0 ≤ τ →
        optValue M lam (M.ξ - (d + 1) + 1) τ ≤ optValue M lam (M.ξ - (d + 1)) τ by
      have h1 := h (M.ξ - (x + 1)) (by omega) t ht
      have h2 : M.ξ - (M.ξ - (x + 1) + 1) = x := by omega
      rwa [h2] at h1
    intro d; induction d with
    | zero =>
      intro h1 τ hτ
      set y : ℕ := M.ξ - 1
      let w : ℝ → ℝ := fun s => optValue M lam (y + 1) s - optValue M lam y s
      let w' : ℝ → ℝ := fun s => M.r 0 - CondBasedProdLem2.ham M (lam * delta M lam y s)
      have hw0 : w 0 ≤ 0 := by
        dsimp only [w]; rw [hHJB.1 (y + 1) (by omega), hHJB.1 y (by omega)]
        linarith [M.cm_mono y (by omega)]
      have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs => by
        have hξ : HasDerivWithinAt (optValue M lam (y + 1)) (M.r 0) (Ici 0) s := by
          rw [show y + 1 = M.ξ by omega]; exact hHJB.2.2 s hs
        exact hξ.sub (hder_opt lam hlam y (by omega) s hs)
      have hw_cond : ∀ s, 0 ≤ s → 0 ≤ w s → w' s ≤ 0 := fun s _ _ =>
        sub_nonpos.mpr (CondBasedProdLem2.r_zero_le_ham M _)
      have hres := CondBasedProdLem2.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der hw_cond τ hτ
      dsimp only [w] at hres; linarith
    | succ d ih =>
      intro h2 τ hτ
      set y : ℕ := M.ξ - (d + 2)
      have hy_ih : ∀ s, 0 ≤ s → 0 ≤ delta M lam (y + 1) s := fun s hs => by
        have h1 := ih (by omega) s hs
        have hEq : M.ξ - (d + 1) = y + 1 := by omega
        rw [hEq] at h1; dsimp only [delta]; linarith
      let w : ℝ → ℝ := fun s => optValue M lam (y + 1) s - optValue M lam y s
      let w' : ℝ → ℝ := fun s =>
        CondBasedProdLem2.ham M (lam * delta M lam (y + 1) s) -
          CondBasedProdLem2.ham M (lam * delta M lam y s)
      have hw0 : w 0 ≤ 0 := by
        dsimp only [w]; rw [hHJB.1 (y + 1) (by omega), hHJB.1 y (by omega)]
        linarith [M.cm_mono y (by omega)]
      have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs =>
        (hder_opt lam hlam (y + 1) (by omega) s hs).sub (hder_opt lam hlam y (by omega) s hs)
      have hw_cond : ∀ s, 0 ≤ s → 0 ≤ w s → w' s ≤ 0 := fun s hs hws => by
        have hle : lam * delta M lam y s ≤ lam * delta M lam (y + 1) s := by
          have hd_neg : delta M lam y s ≤ 0 := by dsimp only [w] at hws; dsimp only [delta]; linarith
          exact mul_le_mul_of_nonneg_left (hd_neg.trans (hy_ih s hs)) hlam
        exact sub_nonpos.mpr (CondBasedProdLem2.ham_antitone M hle)
      have hres := CondBasedProdLem2.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der hw_cond τ hτ
      dsimp only [w] at hres; linarith
  -- 2. `J*(x, t) - r(0) * t` increasing in `t`
  have hinc_t : ∀ lam, 0 ≤ lam → ∀ x ≤ M.ξ, MonotoneOn (fun t => optValue M lam x t - M.r 0 * t) (Ici 0) := by
    intro lam hlam x hx
    have hHJB := (lemma_1 M lam hlam).1
    have hlin : ∀ τ : ℝ, HasDerivWithinAt (fun s : ℝ => M.r 0 * s) (M.r 0) (Ici 0) τ := fun τ => by
      simpa using ((hasDerivAt_id τ).const_mul (M.r 0)).hasDerivWithinAt
    by_cases hxeq : x = M.ξ
    · subst hxeq
      have hder : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun s => optValue M lam M.ξ s - M.r 0 * s) 0 (Ici 0) τ :=
        fun τ hτ => by
          have h1 := (hHJB.2.2 τ hτ).sub (hlin τ)
          rw [sub_self] at h1; exact h1
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun τ hτ => (hder τ hτ).continuousWithinAt)
        (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset) (fun _ _ => le_rfl)
    · have hxlt : x < M.ξ := lt_of_le_of_ne hx hxeq
      have hder : ∀ τ, 0 ≤ τ → HasDerivWithinAt (fun s => optValue M lam x s - M.r 0 * s)
          (CondBasedProdLem2.ham M (lam * delta M lam x τ) - M.r 0) (Ici 0) τ :=
        fun τ hτ => (hder_opt lam hlam x hxlt τ hτ).sub (hlin τ)
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
        (fun τ hτ => (hder τ hτ).continuousWithinAt)
        (fun τ hτ => (hder τ (interior_subset hτ)).mono interior_subset)
        (fun τ _ => sub_nonneg.mpr (CondBasedProdLem2.r_zero_le_ham M _))
  -- 3. Decreasing in `lam`
  have hdec_lam : ∀ lam lam', 0 ≤ lam → lam ≤ lam' → ∀ x ≤ M.ξ, ∀ t, 0 ≤ t →
      optValue M lam' x t ≤ optValue M lam x t := by
    intro lam lam' hlam hle x hx t ht
    have hlam' : 0 ≤ lam' := hlam.trans hle
    have hHJB := (lemma_1 M lam hlam).1
    have hHJB' := (lemma_1 M lam' hlam').1
    suffices h : ∀ d : ℕ, d ≤ M.ξ → ∀ τ, 0 ≤ τ →
        optValue M lam' (M.ξ - d) τ ≤ optValue M lam (M.ξ - d) τ by
      have h1 := h (M.ξ - x) (Nat.sub_le M.ξ x) t ht
      rwa [Nat.sub_sub_self hx] at h1
    intro d; induction d with
    | zero =>
      intro _ τ hτ
      let w : ℝ → ℝ := fun s => optValue M lam' M.ξ s - optValue M lam M.ξ s
      have hw0 : w 0 ≤ 0 := by dsimp only [w]; rw [hHJB'.1 M.ξ le_rfl, hHJB.1 M.ξ le_rfl, sub_self]
      have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w 0 (Ici 0) s := fun s hs => by
        have h1 := (hHJB'.2.2 s hs).sub (hHJB.2.2 s hs)
        rw [sub_self] at h1; exact h1
      have hres := CondBasedProdLem2.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der (fun _ _ _ => le_rfl) τ hτ
      rw [Nat.sub_zero]; dsimp only [w] at hres; linarith
    | succ d ih =>
      intro hd τ hτ
      set y : ℕ := M.ξ - (d + 1)
      have hy_lt : y < M.ξ := by omega
      have hy_ih : ∀ s, 0 ≤ s → optValue M lam' (y + 1) s ≤ optValue M lam (y + 1) s := fun s hs => by
        have h1 := ih (by omega) s hs
        have hEq : M.ξ - d = y + 1 := by omega
        rwa [hEq] at h1
      let w : ℝ → ℝ := fun s => optValue M lam' y s - optValue M lam y s
      let w' : ℝ → ℝ := fun s =>
        CondBasedProdLem2.ham M (lam' * delta M lam' y s) -
          CondBasedProdLem2.ham M (lam * delta M lam y s)
      have hw0 : w 0 ≤ 0 := by dsimp only [w]; rw [hHJB'.1 y hy_lt.le, hHJB.1 y hy_lt.le, sub_self]
      have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs =>
        (hder_opt lam' hlam' y hy_lt s hs).sub (hder_opt lam hlam y hy_lt s hs)
      have hw_cond : ∀ s, 0 ≤ s → 0 ≤ w s → w' s ≤ 0 := fun s hs hws => by
        have hΔ_nn : 0 ≤ delta M lam y s := by
          dsimp only [delta]; linarith [hdec_x lam hlam y hy_lt s hs]
        have hΔ_le : delta M lam y s ≤ delta M lam' y s := by
          dsimp only [w] at hws; dsimp only [delta]; linarith [hy_ih s hs]
        have hmul : lam * delta M lam y s ≤ lam' * delta M lam' y s :=
          mul_le_mul hle hΔ_le hΔ_nn hlam'
        exact sub_nonpos.mpr (CondBasedProdLem2.ham_antitone M hmul)
      have hres := CondBasedProdLem2.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der hw_cond τ hτ
      dsimp only [w] at hres; linarith
  exact ⟨hdec_x, hinc_t, hdec_lam⟩
