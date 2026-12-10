-- Prove2me | solution 1 for CondBasedProd.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-10T06:06:49.50238+00:00
-- url     : https://prove2.me/submissions/fd97c343-ab6b-4186-b6c1-109226b7eaf1

import Mathlib
import Definitions.hex_ca.hex_a8.Def_CondBasedProd_Policy
import Theorems.hex_bf.hex_8c.Thm_CondBasedProd_lemma_1

open Set Filter

namespace CondBasedProdProp1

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

end CondBasedProdProp1

open CondBasedProd

theorem solution (M : Model) (lam : ℝ) (hlam : 0 ≤ lam) (x : ℕ) (hx : x + 2 ≤ M.ξ)
    (t : ℝ) (ht : 0 ≤ t) :
    delta M lam x t ≤ delta M lam (x + 1) t := by
  have hHJB := (lemma_1 M lam hlam).1
  have hder_opt : ∀ y < M.ξ, ∀ τ, 0 ≤ τ →
      HasDerivWithinAt (optValue M lam y)
        (CondBasedProdProp1.ham M (lam * delta M lam y τ)) (Ici 0) τ := fun y hy τ hτ => by
    obtain ⟨v, hv_gr, hv_der⟩ := hHJB.2.1 y hy τ hτ
    have heq : v = CondBasedProdProp1.ham M (lam * delta M lam y τ) :=
      hv_gr.unique (CondBasedProdProp1.isGreatest_ham M lam (delta M lam y τ))
    rwa [← heq]
  suffices h : ∀ d : ℕ, d + 2 ≤ M.ξ → ∀ τ, 0 ≤ τ →
      delta M lam (M.ξ - (d + 2)) τ ≤ delta M lam (M.ξ - (d + 2) + 1) τ by
    have h1 := h (M.ξ - (x + 2)) (by omega) t ht
    have h2 : M.ξ - (M.ξ - (x + 2) + 2) = x := by omega
    rwa [h2] at h1
  intro d
  induction d with
  | zero =>
    intro h2 τ hτ
    set y : ℕ := M.ξ - 2
    have hy1 : y + 1 < M.ξ := by omega
    have hy2 : y + 2 = M.ξ := by omega
    let w : ℝ → ℝ := fun s => delta M lam y s - delta M lam (y + 1) s
    let w' : ℝ → ℝ := fun s =>
      (CondBasedProdProp1.ham M (lam * delta M lam y s) - CondBasedProdProp1.ham M (lam * delta M lam (y + 1) s)) -
      (CondBasedProdProp1.ham M (lam * delta M lam (y + 1) s) - M.r 0)
    have hw0 : w 0 ≤ 0 := by
      dsimp only [w, delta]
      rw [hHJB.1 y (by omega), hHJB.1 (y + 1) (by omega), hHJB.1 (y + 1 + 1) (by omega)]
      have hconv := M.cm_convex y (by omega)
      linarith
    have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs => by
      have hd1 : HasDerivWithinAt (delta M lam y)
          (CondBasedProdProp1.ham M (lam * delta M lam y s) - CondBasedProdProp1.ham M (lam * delta M lam (y + 1) s))
          (Ici 0) s := (hder_opt y (by omega) s hs).sub (hder_opt (y + 1) hy1 s hs)
      have hd2 : HasDerivWithinAt (delta M lam (y + 1))
          (CondBasedProdProp1.ham M (lam * delta M lam (y + 1) s) - M.r 0) (Ici 0) s := by
        have hξ : HasDerivWithinAt (optValue M lam (y + 1 + 1)) (M.r 0) (Ici 0) s := by
          rw [show y + 1 + 1 = M.ξ by omega]; exact hHJB.2.2 s hs
        exact (hder_opt (y + 1) hy1 s hs).sub hξ
      exact hd1.sub hd2
    have hw_cond : ∀ s, 0 ≤ s → 0 ≤ w s → w' s ≤ 0 := fun s _ hws => by
      have hle : lam * delta M lam (y + 1) s ≤ lam * delta M lam y s :=
        mul_le_mul_of_nonneg_left (by dsimp only [w] at hws; linarith) hlam
      have hH1 := CondBasedProdProp1.ham_antitone M hle
      have hH2 := CondBasedProdProp1.r_zero_le_ham M (lam * delta M lam (y + 1) s)
      dsimp only [w']; linarith
    have hres := CondBasedProdProp1.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der hw_cond τ hτ
    dsimp only [w] at hres; linarith
  | succ d ih =>
    intro h3 τ hτ
    set y : ℕ := M.ξ - (d + 3)
    have hy_lt : y < M.ξ := by omega
    have hy1_lt : y + 1 < M.ξ := by omega
    have hy2_lt : y + 2 < M.ξ := by omega
    have hy_ih : ∀ s, 0 ≤ s → delta M lam (y + 1) s ≤ delta M lam (y + 2) s := fun s hs => by
      have h1 := ih (by omega) s hs
      have hEq : M.ξ - (d + 2) = y + 1 := by omega
      rw [hEq] at h1; exact h1
    let w : ℝ → ℝ := fun s => delta M lam y s - delta M lam (y + 1) s
    let w' : ℝ → ℝ := fun s =>
      (CondBasedProdProp1.ham M (lam * delta M lam y s) - CondBasedProdProp1.ham M (lam * delta M lam (y + 1) s)) -
      (CondBasedProdProp1.ham M (lam * delta M lam (y + 1) s) - CondBasedProdProp1.ham M (lam * delta M lam (y + 2) s))
    have hw0 : w 0 ≤ 0 := by
      dsimp only [w, delta]
      rw [hHJB.1 y (by omega), hHJB.1 (y + 1) (by omega), hHJB.1 (y + 1 + 1) (by omega)]
      have hconv := M.cm_convex y (by omega)
      linarith
    have hw_der : ∀ s, 0 ≤ s → HasDerivWithinAt w (w' s) (Ici 0) s := fun s hs => by
      have hd1 := (hder_opt y hy_lt s hs).sub (hder_opt (y + 1) hy1_lt s hs)
      have hd2 := (hder_opt (y + 1) hy1_lt s hs).sub (hder_opt (y + 2) hy2_lt s hs)
      exact hd1.sub hd2
    have hw_cond : ∀ s, 0 ≤ s → 0 ≤ w s → w' s ≤ 0 := fun s hs hws => by
      have h1 : lam * delta M lam (y + 1) s ≤ lam * delta M lam y s :=
        mul_le_mul_of_nonneg_left (by dsimp only [w] at hws; linarith) hlam
      have h2 : lam * delta M lam (y + 1) s ≤ lam * delta M lam (y + 2) s :=
        mul_le_mul_of_nonneg_left (hy_ih s hs) hlam
      have hH1 := CondBasedProdProp1.ham_antitone M h1
      have hH2 := CondBasedProdProp1.ham_antitone M h2
      dsimp only [w']; linarith
    have hres := CondBasedProdProp1.nonpos_of_deriv_nonpos_when_nonneg hw0 hw_der hw_cond τ hτ
    dsimp only [w] at hres; linarith
