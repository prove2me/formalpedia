-- Prove2me | Definitions.hex_47.hex_9d.Def_KCF_Norm_E
-- name    : KCF_Norm_E
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:08:48.421162+00:00
-- url     : https://prove2.me/theorems/479d128a-5360-4b6e-ad96-90bb4486792a
-- title:
--   Normalization program: processing one neighbour
-- statement:
--   Correctness of the code that processes one remaining neighbour $u$ of the fixed vertex $v$ during a propagation step.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_43.hex_a8.Def_KCF_Norm_D

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance) {bk : ℕ → Option ℤ}

/-- Invariant of the neighbour loop: neighbours `w < u` processed. -/
def UI (bk : ℕ → Option ℤ) (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) (u : ℕ) (σ : ℕ → ℤ) : Prop :=
  Frame I bk σ ∧ σ 21 = v.val ∧ σ 26 = c0 ∧
  (∀ w (hw : w < I.n), σ (EE I + I.n + w) = if (⟨w, hw⟩ : Fin I.n) ∈ t.S.erase v then 0 else 1) ∧
  (∀ w (hw : w < I.n), (⟨w, hw⟩ : Fin I.n) ∈ t.S.erase v →
    (tU I t v c0 u).L ⟨w, hw⟩ = curSet I σ w ∧
      σ (EE I + I.n + I.n + w) = ((tU I t v c0 u).L ⟨w, hw⟩).card) ∧
  σ 25 = (if (tU I t v c0 u).HasEmpty then 1 else 0) ∧
  Bits I σ

theorem tU_L_self (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (hu : u < I.n) :
    (tU I t v c0 u).L ⟨u, hu⟩ = t.L ⟨u, hu⟩ := by
  simp [tU]

theorem tU_L_ne (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (w : Fin I.n) (hw : w.val ≠ u) :
    (tU I t v c0 (u + 1)).L w = (tU I t v c0 u).L w := by
  simp only [tU]
  have : w.val < u + 1 ↔ w.val < u := by omega
  simp only [this]

theorem tU_succ_skip (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (hu : u < I.n)
    (h : ¬ ((⟨u, hu⟩ : Fin I.n) ∈ t.S ∧ I.G.Adj v ⟨u, hu⟩)) :
    tU I t v c0 (u + 1) = tU I t v c0 u := by
  simp only [tU, PropState.mk.injEq, true_and]
  funext w
  by_cases hw : w.val = u
  · have hwu : w = ⟨u, hu⟩ := Fin.ext hw
    subst hwu
    simp only [lt_add_iff_pos_right, Nat.lt_irrefl, false_and, if_false]
    rw [if_neg]; tauto
  · have : w.val < u + 1 ↔ w.val < u := by omega
    simp only [this]

theorem tU_succ_adj (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (hu : u < I.n)
    (h : (⟨u, hu⟩ : Fin I.n) ∈ t.S ∧ I.G.Adj v ⟨u, hu⟩) :
    (tU I t v c0 (u + 1)).L ⟨u, hu⟩ = t.L ⟨u, hu⟩ \ {c0} := by
  simp only [tU]; rw [if_pos ⟨by simp, h⟩]

theorem eval_eOFF (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I bk σ) (h : σ 22 = u) :
    (eOFF (.v 22)).eval σ = offN I u := by
  simp only [eOFF, Ex.eval, h, hF.1.2.2.1]
  rw [show ((EE I : ℤ) + u).toNat = EE I + u by omega, hF.2.1 u hu]

theorem eval_eIN33 (σ : ℕ → ℤ) (u : ℕ) (hu : u < I.n) (hF : Frame I bk σ) (h : σ 33 = offN I u) :
    (eIN (.v 33)).eval σ = szN I u := by
  simp only [eIN, Ex.eval, h, hF.1.2.1]
  have := offN_mono I (show u + 1 ≤ I.n by omega); rw [offN_succ, offN_n] at this
  rw [show ((iB I : ℤ) + offN I u).toNat = iB I + offN I u by omega,
    hF.1.2.2.2.2.2.2.2 _ (by omega), encList_size I u hu]


/-- Memory facts survive a scalar register update. -/
theorem Bits_upd (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (ha : a < 64) (h : Bits I σ) :
    Bits I (Function.update σ a z) := by
  intro w hw k hk
  have := DA_lt I w k hw hk
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  rw [Function.update_of_ne (by omega)]; exact h w hw k hk

theorem curSet_upd_scalar (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (ha : a < 64) (w : ℕ) (hw : w < I.n) :
    curSet I (Function.update σ a z) w = curSet I σ w := by
  apply curSet_upd
  intro k hk
  have := DA_lt I w k hw hk
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  omega

theorem UI_upd (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ)
    (ha : a < 64) (h16 : 16 ≤ a) (h1 : a ≠ 16) (h2 : a ≠ 17) (h3 : a ≠ 18) (h4 : a ≠ 20)
    (h5 : a ≠ 21) (h6 : a ≠ 25) (h7 : a ≠ 26) (h8 : a ≠ 30) (h9 : a ≠ 31) (h10 : a ≠ 32)
    (h : UI I bk t v c0 u σ) : UI I bk t v c0 u (Function.update σ a z) := by
  obtain ⟨hF, h21, h26, hdead, hl, h25, hb⟩ := h
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  refine ⟨Frame_upd I σ a z hF h1 h2 h3 h4 h8 h9 h10 (Or.inl (by omega)) (Or.inl (by have := BB_ge64 I; omega)), ?_, ?_, ?_, ?_, ?_,
    Bits_upd I σ a z ha hb⟩
  · rw [Function.update_of_ne (Ne.symm h5)]; exact h21
  · rw [Function.update_of_ne (Ne.symm h7)]; exact h26
  · intro w hw; rw [Function.update_of_ne (by omega)]; exact hdead w hw
  · intro w hw hS
    rw [curSet_upd_scalar I σ a z ha w hw, Function.update_of_ne (by omega)]; exact hl w hw hS
  · rw [Function.update_of_ne (Ne.symm h6)]; exact h25

theorem KI_upd (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (hu : u < I.n) (k : ℕ) (σ : ℕ → ℤ)
    (a : ℕ) (z : ℤ) (ha : a < 64) (h16 : 16 ≤ a) (h1 : a ≠ 16) (h2 : a ≠ 17) (h3 : a ≠ 18)
    (h4 : a ≠ 20) (h5 : a ≠ 21) (h6 : a ≠ 25) (h7 : a ≠ 26) (h8 : a ≠ 30) (h9 : a ≠ 31)
    (h10 : a ≠ 32) (h11 : a ≠ 22) (h12 : a ≠ 33) (h13 : a ≠ 34)
    (h : KI I bk t v c0 u hu k σ) : KI I bk t v c0 u hu k (Function.update σ a z) := by
  obtain ⟨hF, h21, h26, h22, h33, h34, hdead, hoth, hcur, hcnt, h25, hb⟩ := h
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  refine ⟨Frame_upd I σ a z hF h1 h2 h3 h4 h8 h9 h10 (Or.inl (by omega)) (Or.inl (by have := BB_ge64 I; omega)), ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, Bits_upd I σ a z ha hb⟩
  · rw [Function.update_of_ne (Ne.symm h5)]; exact h21
  · rw [Function.update_of_ne (Ne.symm h7)]; exact h26
  · rw [Function.update_of_ne (Ne.symm h11)]; exact h22
  · rw [Function.update_of_ne (Ne.symm h12)]; exact h33
  · rw [Function.update_of_ne (Ne.symm h13)]; exact h34
  · intro w hw; rw [Function.update_of_ne (by omega)]; exact hdead w hw
  · intro w hw hS hwu
    rw [curSet_upd_scalar I σ a z ha w hw, Function.update_of_ne (by omega)]; exact hoth w hw hS hwu
  · rw [curSet_upd_scalar I σ a z ha u hu]; exact hcur
  · rw [curSet_upd_scalar I σ a z ha u hu, Function.update_of_ne (by omega)]; exact hcnt
  · rw [curSet_upd_scalar I σ a z ha u hu, Function.update_of_ne (Ne.symm h6)]; exact h25

theorem UPROC_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ)
    (hu : u < I.n) (huS : (⟨u, hu⟩ : Fin I.n) ∈ t.S.erase v) (hadj : I.G.Adj v ⟨u, hu⟩)
    (hNE : ¬ t.HasEmpty)
    (hsubT : ∀ w (hw : w < I.n), (⟨w, hw⟩ : Fin I.n) ∈ t.S → t.L ⟨w, hw⟩ ⊆ LN I w) :
    SHT W UPROC (fun σ => UI I bk t v c0 u σ ∧ σ 22 = u) (fun σ => UI I bk t v c0 (u + 1) σ ∧ σ 22 = u)
      (5 + (5 + forCost (szN I u) 1 100)) := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hv : ∀ z : ℕ, z ≤ EE I + 4 * LL I + 2 → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz; rw [Int.natAbs_natCast]
    generalize Bg I = B at hW hBg; omega
  have hoff : offN I u + 1 + szN I u ≤ LL I := by
    have := offN_mono I (show u + 1 ≤ I.n by omega); rw [offN_succ, offN_n] at this; omega
  have hiB := iB_ge I (fun _ => 0)
  have hEE : EE I = iB I + LL I := rfl
  have hne : t.L ⟨u, hu⟩ ≠ ∅ := fun h => hNE ⟨⟨u, hu⟩, (Finset.mem_erase.mp huS).2, h⟩
  have a1 : SHT W (.asg 33 (eOFF (.v 22))) (fun σ => UI I bk t v c0 u σ ∧ σ 22 = u)
      (fun σ => UI I bk t v c0 u σ ∧ σ 22 = u ∧ σ 33 = offN I u) 5 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hUI, h22⟩
    have e := eval_eOFF I σ u hu hUI.1 h22
    refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, ?_⟩
    · simp only [Ex.eval, h22, hUI.1.1.2.2.1]; have := hv (EE I + u) (by omega); push_cast at this; exact this
    · simp only [Ex.eval, h22, hUI.1.1.2.2.1]; push_cast; omega
    · rw [e]
      refine ⟨UI_upd I t v c0 u σ 33 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hUI, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h22
      · rw [Function.update_self]
  have a2 : SHT W (.asg 34 (eIN (.v 33))) (fun σ => UI I bk t v c0 u σ ∧ σ 22 = u ∧ σ 33 = offN I u)
      (fun σ => UI I bk t v c0 u σ ∧ σ 22 = u ∧ σ 33 = offN I u ∧ σ 34 = szN I u) 5 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hUI, h22, h33⟩
    have e := eval_eIN33 I σ u hu hUI.1 h33
    refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, ?_⟩
    · simp only [Ex.eval, h33, hUI.1.1.2.1]; have := hv (iB I + offN I u) (by omega); push_cast at this; exact this
    · simp only [Ex.eval, h33, hUI.1.1.2.1]; push_cast; omega
    · rw [e]
      refine ⟨UI_upd I t v c0 u σ 34 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hUI, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h22
      · rw [Function.update_of_ne (by norm_num)]; exact h33
      · rw [Function.update_self]
  have hN : szN I u + 2 < 2 ^ W := by have := hv (szN I u + 2) (by omega); rwa [Int.natAbs_natCast] at this
  have hl := SHT.forL (W := W) (i := 23) (hi := .v 34) (body := KBODY)
    (P := fun σ => UI I bk t v c0 u σ ∧ σ 22 = u ∧ σ 33 = offN I u ∧ σ 34 = szN I u)
    (szN I u) (KI I bk t v c0 u hu) (by norm_num) (by decide) hN
    (fun σ ⟨⟨hF, h21, h26, hdead, hl, h25, hb⟩, h22, h33, h34⟩ => by
      apply KI_upd I t v c0 u hu 0 σ 23 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have hlu := hl u hu huS
      rw [tU_L_self] at hlu
      refine ⟨hF, h21, h26, h22, h33, h34, hdead, fun w hw hS _ => hl w hw hS, ?_, ?_, ?_, hb⟩
      · simp [← hlu.1]
      · rw [← hlu.1]; exact hlu.2
      · rw [h25, ← hlu.1]; simp [hne])
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.2.2.2.2.2.1]⟩)
    (fun j σ z hI => KI_upd I t v c0 u hu j σ 23 z (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hI)
    (fun j hj => KBODY_ht I W hW t v c0 u hu j hj)
  refine SHT.seq a1 (SHT.seq a2 (hl.mono (fun _ h => h) ?_ le_rfl))
  rintro σ ⟨⟨hF, h21, h26, h22, h33, h34, hdead, hoth, hcur, hcnt, h25, hb⟩, _⟩
  have hsub : t.L ⟨u, hu⟩ ⊆ LN I u := hsubT u hu (Finset.mem_erase.mp huS).2
  have hfin : curSet I σ u = t.L ⟨u, hu⟩ \ {c0} := by
    rw [hcur, image_colN]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx2⟩; exact ⟨hx, fun e => hx2 ⟨e, hsub hx⟩⟩
    · rintro ⟨hx, hx2⟩; exact ⟨hx, fun ⟨e, _⟩ => hx2 e⟩
  have hadjS : (⟨u, hu⟩ : Fin I.n) ∈ t.S ∧ I.G.Adj v ⟨u, hu⟩ := ⟨(Finset.mem_erase.mp huS).2, hadj⟩
  refine ⟨⟨hF, h21, h26, hdead, fun w hw hS => ?_, ?_, hb⟩, h22⟩
  · by_cases hwu : w = u
    · subst hwu
      rw [tU_succ_adj I t v c0 w hw hadjS, ← hfin]
      exact ⟨rfl, by rw [hcnt]⟩
    · rw [tU_L_ne I t v c0 u ⟨w, hw⟩ hwu]; exact hoth w hw hS hwu
  · rw [h25]
    congr 1
    apply propext
    simp only [PropState.HasEmpty]
    constructor
    · rintro (⟨w, hwS, hw0⟩ | h0)
      · by_cases hwu : w.val = u
        · exfalso
          have : w = ⟨u, hu⟩ := Fin.ext hwu
          subst this
          simp only [tU] at hw0
          rw [if_neg (by simp)] at hw0; exact hne hw0
        · exact ⟨w, hwS, by rw [tU_L_ne I t v c0 u w hwu]; exact hw0⟩
      · exact ⟨⟨u, hu⟩, huS, by rw [tU_succ_adj I t v c0 u hu hadjS, ← hfin]; exact h0⟩
    · rintro ⟨w, hwS, hw0⟩
      by_cases hwu : w.val = u
      · have : w = ⟨u, hu⟩ := Fin.ext hwu
        subst this
        right; rw [hfin, ← tU_succ_adj I t v c0 u hu hadjS]; exact hw0
      · left; exact ⟨w, hwS, by rw [← tU_L_ne I t v c0 u w hwu]; exact hw0⟩
end KColoringFaster.ListBootstrap.Norm


