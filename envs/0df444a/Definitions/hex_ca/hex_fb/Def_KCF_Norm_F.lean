-- Prove2me | Definitions.hex_ca.hex_fb.Def_KCF_Norm_F
-- name    : KCF_Norm_F
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:57:43.829292+00:00
-- url     : https://prove2.me/theorems/cafb9780-123e-42ce-b3e7-493a51232085
-- title:
--   Normalization program: the neighbour loop body
-- statement:
--   Correctness of the neighbour-loop body: deleted vertices and non-neighbours are skipped, using the adjacency bit read from the input encoding.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_47.hex_9d.Def_KCF_Norm_E

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance) {bk : ℕ → Option ℤ}

theorem eval_eADJ (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (v u : ℕ) (hv : v < I.n) (hu : u < I.n)
    (hF : Frame I bk σ) (h21 : σ 21 = v) (h22 : σ 22 = u) :
    eADJ.eval σ = (if I.G.Adj ⟨v, hv⟩ ⟨u, hu⟩ then 1 else 0) ∧ eADJ.ok W σ := by
  have hBg := sq_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hvn : v * I.n ≤ LL I * LL I := Nat.mul_le_mul (by omega) hnL
  have hσsq : (LL I + 1) * (LL I + 1) ≤ (σx I + 1) * (σx I + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hiB' : iB I = 16 * LL I + 64 := by unfold iB inBase; ring
  have hnn : 1 + v * I.n + u < LL I := by
    have h1 : 1 + I.n * I.n ≤ LL I := by
      have := offN_mono I (Nat.zero_le I.n); rw [offN_n] at this
      have h0 : offN I 0 = 1 + I.n * I.n := by simp [offN]
      omega
    have : v * I.n + u < I.n * I.n := by
      have : (v + 1) * I.n ≤ I.n * I.n := Nat.mul_le_mul_right _ hv
      rw [add_mul, one_mul] at this; omega
    omega
  obtain ⟨⟨f16, f17, f18, f20, f30, f31, f32, fin⟩, _⟩ := hF
  have hv' : ∀ z : ℕ, z ≤ 100 * ((σx I + 1) * (σx I + 1)) → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz; rw [Int.natAbs_natCast]
    exact lt_of_le_of_lt (le_trans hz hBg) hW
  have hLL : iB I + (1 + v * I.n + u) ≤ 100 * ((σx I + 1) * (σx I + 1)) := by nlinarith
  have ea : ((iB I : ℤ) + (1 + (v : ℤ) * (I.n : ℤ) + (u : ℤ))).toNat = iB I + (1 + v * I.n + u) := by
    rw [show ((iB I : ℤ) + (1 + (v : ℤ) * (I.n : ℤ) + (u : ℤ))) = ((iB I + (1 + v * I.n + u) : ℕ) : ℤ) by
      push_cast; ring, Int.toNat_natCast]
  constructor
  · simp only [eADJ, eIN, Ex.eval, f17, f20, h21, h22]
    rw [ea, fin _ hnn, encList_adj I v u hv hu]
  · simp only [eADJ, eIN, Ex.ok, Ex.eval, f17, f20, h21, h22]
    refine ⟨⟨by norm_num, ⟨⟨hv' 1 (le_trans (by omega) hLL), ⟨by norm_num, by norm_num, ?_⟩, ?_⟩, by norm_num, ?_⟩, ?_⟩, ?_⟩
    · have := hv' (v * I.n) (le_trans (by omega) hLL); push_cast at this; exact this
    · have := hv' (1 + v * I.n) (le_trans (by omega) hLL); push_cast at this; exact this
    · have := hv' (1 + v * I.n + u) (le_trans (by omega) hLL); push_cast at this; exact this
    · have := hv' (iB I + (1 + v * I.n + u)) hLL; push_cast at this; exact this
    · rw [show ((iB I : ℤ) + (1 + (v : ℤ) * (I.n : ℤ) + (u : ℤ))) = ((iB I + (1 + v * I.n + u) : ℕ) : ℤ) by
        push_cast; ring]
      have := iB_ge I σ
      exact_mod_cast (show 16 ≤ iB I + (1 + v * I.n + u) by omega)

theorem forCost_mono {N N' : ℕ} (S Tb : ℕ) (h : N ≤ N') : forCost N S Tb ≤ forCost N' S Tb := by
  unfold forCost
  have := Nat.mul_le_mul_right (Tb + 4 + (1 + (S + 2)) + 2) h
  omega

theorem szN_le_LL (u : ℕ) (hu : u < I.n) : szN I u ≤ LL I := by
  have := offN_mono I (show u + 1 ≤ I.n by omega); rw [offN_succ, offN_n] at this; omega

theorem eval_eDEAD22 (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I bk σ)
    (h : σ 22 = u) :
    (eDEAD (.v 22)).eval σ = σ (EE I + I.n + u) ∧ (eDEAD (.v 22)).ok W σ := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hv : ∀ z : ℕ, z ≤ EE I + 4 * LL I + 2 → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz; rw [Int.natAbs_natCast]
    generalize Bg I = B at hW hBg; omega
  have e : ((EE I : ℤ) + I.n + u) = ((EE I + I.n + u : ℕ) : ℤ) := by push_cast; ring
  constructor
  · simp only [eDEAD, Ex.eval, h, hF.1.2.2.2.2.1]
    rw [e, Int.toNat_natCast]
  · simp only [eDEAD, Ex.ok, Ex.eval, h, hF.1.2.2.2.2.1]
    refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_⟩
    · rw [e]; exact hv _ (by omega)
    · rw [e]; exact_mod_cast (show 16 ≤ EE I + I.n + u by omega)

noncomputable def UBc : ℕ := 40 + forCost (LL I) 1 100

theorem UBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ)
    (hu : u < I.n) (hNE : ¬ t.HasEmpty)
    (hsubT : ∀ w (hw : w < I.n), (⟨w, hw⟩ : Fin I.n) ∈ t.S → t.L ⟨w, hw⟩ ⊆ LN I w) :
    SHT W UBODY (fun σ => UI I bk t v c0 u σ ∧ σ 22 = u) (fun σ => UI I bk t v c0 (u + 1) σ ∧ σ 22 = u)
      (UBc I) := by
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have h1W : ((1 : ℤ)).natAbs < 2 ^ W := by
    have := lin_le_Bg I 100 (by norm_num); change 1 < 2 ^ W; generalize Bg I = B at hW this
    omega
  have hskip : ¬ ((⟨u, hu⟩ : Fin I.n) ∈ t.S ∧ I.G.Adj v ⟨u, hu⟩) →
      ∀ σ, UI I bk t v c0 u σ ∧ σ 22 = u → UI I bk t v c0 (u + 1) σ ∧ σ 22 = u := by
    intro hn σ h
    have e := tU_succ_skip I t v c0 u hu hn
    refine ⟨?_, h.2⟩
    have h1 := h.1
    unfold UI at h1 ⊢; rw [e]; exact h1
  have hU := UPROC_ht (bk := bk) I W hW t v c0 u hu
  refine SHT.cost_le (SHT.ite (T1 := (Ex.c 1).size + eADJ.size + (5 + (5 + forCost (szN I u) 1 100) + 0 + 2))
    (T2 := 0) (by decide) (by decide) ?_ ?_ ?_) ?_
  · rintro σ ⟨hUI, h22⟩
    exact ⟨(eval_eDEAD22 I W hW σ u hu hUI.1 h22).2, h0W⟩
  · refine SHT.ite (T1 := 5 + (5 + forCost (szN I u) 1 100)) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_
    · rintro σ ⟨⟨hUI, h22⟩, _⟩
      exact ⟨h1W, (eval_eADJ I W hW σ v.val u v.isLt hu hUI.1 hUI.2.1 h22).2⟩
    · by_cases hA : (⟨u, hu⟩ : Fin I.n) ∈ t.S.erase v ∧ I.G.Adj v ⟨u, hu⟩
      · exact (hU hA.1 hA.2 hNE hsubT).mono (fun σ h => h.1.1) (fun _ h => h) le_rfl
      · rintro σ ⟨⟨⟨hUI, h22⟩, hd⟩, ha⟩
        exfalso; apply hA
        have ed := eval_eDEAD22 I W hW σ u hu hUI.1 h22
        have ea := eval_eADJ I W hW σ v.val u v.isLt hu hUI.1 hUI.2.1 h22
        rw [ed.1, hUI.2.2.2.1 u hu] at hd
        rw [ea.1] at ha
        simp only [Ex.eval] at ha hd
        refine ⟨?_, ?_⟩
        · by_contra hc; rw [if_neg hc] at hd; omega
        · by_contra hc; rw [if_neg hc] at ha; omega
    · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
      rintro σ ⟨⟨⟨hUI, h22⟩, hd⟩, ha⟩
      apply hskip _ σ ⟨hUI, h22⟩
      rintro ⟨_, hadj⟩
      have ea := eval_eADJ I W hW σ v.val u v.isLt hu hUI.1 hUI.2.1 h22
      rw [ea.1] at ha; simp only [Ex.eval] at ha
      rw [if_pos hadj] at ha; exact ha le_rfl
  · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
    rintro σ ⟨⟨hUI, h22⟩, hd⟩
    apply hskip _ σ ⟨hUI, h22⟩
    rintro ⟨hS, hadj⟩
    have ed := eval_eDEAD22 I W hW σ u hu hUI.1 h22
    rw [ed.1, hUI.2.2.2.1 u hu] at hd
    simp only [Ex.eval] at hd
    have hne : (⟨u, hu⟩ : Fin I.n) ≠ v := fun e => I.G.irrefl (e ▸ hadj)
    rw [if_pos (Finset.mem_erase.mpr ⟨hne, hS⟩)] at hd
    exact hd le_rfl
  · have := forCost_mono 1 100 (szN_le_LL I u hu)
    simp only [UBc, Ex.size, eDEAD, eADJ, eIN]
    omega

end KColoringFaster.ListBootstrap.Norm


