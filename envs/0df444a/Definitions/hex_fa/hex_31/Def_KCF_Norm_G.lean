-- Prove2me | Definitions.hex_fa.hex_31.Def_KCF_Norm_G
-- name    : KCF_Norm_G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T22:23:40.875205+00:00
-- url     : https://prove2.me/theorems/fa3120b9-3aed-4e56-b999-f49380680aeb
-- title:
--   Normalization program: one propagation step
-- statement:
--   Correctness of one full propagation step: if the current state $t$ has no empty list and $L_t(v) = \{c\}$ for a remaining vertex $v$, the program transforms the representation of $t$ into the representation of the state obtained by one step of rule (ii) at $v$.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_ca.hex_fb.Def_KCF_Norm_F

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance) {bk : ℕ → Option ℤ}

theorem Rep_upd_scalar (t : PropState I.n) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (ha : a < 64) (h25 : a ≠ 25)
    (h : Rep I t σ) : Rep I t (Function.update σ a z) := by
  obtain ⟨hd, hl, h5, hb⟩ := h
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  refine ⟨fun w hw => ?_, fun w hw hS => ?_, ?_, Bits_upd I σ a z ha hb⟩
  · rw [Function.update_of_ne (by omega)]; exact hd w hw
  · rw [curSet_upd_scalar I σ a z ha w hw, Function.update_of_ne (by omega)]; exact hl w hw hS
  · rw [Function.update_of_ne (Ne.symm h25)]; exact h5

/-- Invariant of the search loop for the colour of the singleton list of `v`. -/
def FI (bk : ℕ → Option ℤ) (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) (j : ℕ) (σ : ℕ → ℤ) : Prop :=
  Frame I bk σ ∧ Rep I t σ ∧ σ 21 = v.val ∧ σ 33 = offN I v.val ∧ σ 34 = szN I v.val ∧
  ((∃ k, k < j ∧ σ (DA I v.val k) = 0) → σ 26 = c0)

theorem DA_ge (w k : ℕ) : EE I + I.n + I.n + I.n ≤ DA I w k := by unfold DA; omega

theorem FI_upd23 (t : PropState I.n) (v : Fin I.n) (c0 j : ℕ) (σ : ℕ → ℤ) (z : ℤ)
    (h : FI I bk t v c0 j σ) : FI I bk t v c0 j (Function.update σ 23 z) := by
  obtain ⟨hF, hR, h21, h33, h34, hc⟩ := h
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  refine ⟨Frame_upd I σ 23 z hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by have := BB_ge64 I; omega)), Rep_upd_scalar I t σ 23 z (by norm_num) (by norm_num) hR,
    ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by norm_num)]; exact h21
  · rw [Function.update_of_ne (by norm_num)]; exact h33
  · rw [Function.update_of_ne (by norm_num)]; exact h34
  · intro ⟨k, hk, h0⟩
    have := DA_ge I v.val k
    rw [Function.update_of_ne (by omega)] at h0
    rw [Function.update_of_ne (by norm_num)]; exact hc ⟨k, hk, h0⟩

theorem FBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (v : Fin I.n) (c0 : ℕ)
    (hvS : v ∈ t.S) (hv : t.L v = {c0}) (j : ℕ) (hj : j < szN I v.val) :
    SHT W FBODY (fun σ => FI I bk t v c0 j σ ∧ σ 23 = j) (fun σ => FI I bk t v c0 (j + 1) σ ∧ σ 23 = j) 60 := by
  have h0W : ((0 : ℤ)).natAbs < 2 ^ W := by simp
  have hvS' : (⟨v.val, v.isLt⟩ : Fin I.n) ∈ t.S := hvS
  refine SHT.cost_le (SHT.ite (T1 := (eIN kIdx).size + 1) (T2 := 0) (by decide) (by decide) ?_ ?_ ?_)
    (by decide)
  · rintro σ ⟨hFI, h23⟩
    exact ⟨(ok_kIdx I W hW σ v.val j v.isLt hj hFI.1 hFI.2.2.2.1 h23).1, h0W⟩
  · apply SHT.asg (by decide)
    rintro σ ⟨⟨hFI, h23⟩, hle⟩
    obtain ⟨hF, hR, h21, h33, h34, hc⟩ := hFI
    rw [eval_eDEL I σ v.val j hF h33 h23] at hle; simp only [Ex.eval] at hle
    have hb := hR.2.2.2 v.val v.isLt j hj
    have h0 : σ (DA I v.val j) = 0 := by unfold DA at hle ⊢; omega
    have hmem := colN_mem_curSet I σ v.val j hj h0
    rw [← (hR.2.1 v.val v.isLt hvS').1] at hmem
    have hv' : t.L ⟨v.val, v.isLt⟩ = {c0} := hv
    rw [hv', Finset.mem_singleton] at hmem
    have hiB := iB_ge I σ
    have hEE : EE I = iB I + LL I := rfl
    refine ⟨by norm_num, (ok_kIdx I W hW σ v.val j v.isLt hj hF h33 h23).2.1, ?_⟩
    rw [eval_eIN_kIdx I σ v.val j v.isLt hj hF h33 h23, hmem]
    refine ⟨⟨Frame_upd I σ 26 _ hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by have := BB_ge64 I; omega)),
      Rep_upd_scalar I t σ 26 _ (by norm_num) (by norm_num) hR, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Function.update_of_ne (by norm_num)]; exact h21
    · rw [Function.update_of_ne (by norm_num)]; exact h33
    · rw [Function.update_of_ne (by norm_num)]; exact h34
    · intro _; rw [Function.update_self]
    · rw [Function.update_of_ne (by norm_num)]; exact h23
  · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
    rintro σ ⟨⟨hFI, h23⟩, hle⟩
    obtain ⟨hF, hR, h21, h33, h34, hc⟩ := hFI
    rw [eval_eDEL I σ v.val j hF h33 h23] at hle; simp only [Ex.eval] at hle
    refine ⟨⟨hF, hR, h21, h33, h34, ?_⟩, h23⟩
    rintro ⟨k, hk, h0⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · exact hc ⟨k, hk, h0⟩
    · subst hk; omega

/-- The state after one propagation step at `v` with colour `c0`. -/
noncomputable def stepSt (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) : PropState I.n :=
  ⟨t.S.erase v, fun u => if u ∈ t.S ∧ I.G.Adj v u then t.L u \ {c0} else t.L u⟩

theorem tU_n (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) : tU I t v c0 I.n = stepSt I t v c0 := by
  simp only [tU, stepSt, PropState.mk.injEq, true_and]
  funext w; simp [w.isLt]

theorem UI_n_Rep (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) (σ : ℕ → ℤ) (h : UI I bk t v c0 I.n σ) :
    Frame I bk σ ∧ Rep I (stepSt I t v c0) σ ∧ σ 21 = v.val := by
  obtain ⟨hF, h21, _, hd, hl, h25, hb⟩ := h
  rw [tU_n] at hl h25
  exact ⟨hF, ⟨hd, hl, h25, hb⟩, h21⟩

theorem UI_zero (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) (σ : ℕ → ℤ) (hNE : ¬ t.HasEmpty)
    (hvS : v ∈ t.S) (hF : Frame I bk σ) (hR : Rep I t σ) (h21 : σ 21 = v.val) (h26 : σ 26 = c0) :
    UI I bk t v c0 0 (Function.update σ (EE I + I.n + v.val) 1) := by
  obtain ⟨hd, hl, h25, hb⟩ := hR
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  have hvn := v.isLt
  have htU : ∀ w, (tU I t v c0 0).L w = t.L w := fun w => by simp [tU]
  refine ⟨Frame_upd I σ _ 1 hF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr (by omega)) (Or.inl (by have := BB_ge64 I; have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl; omega)), ?_, ?_, fun w hw => ?_, fun w hw hS => ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h21
  · rw [Function.update_of_ne (by omega)]; exact h26
  · by_cases hwv : w = v.val
    · subst hwv; rw [Function.update_self, if_neg (by simp)]
    · have hne : (⟨w, hw⟩ : Fin I.n) ≠ v := fun e => hwv (by rw [← e])
      rw [Function.update_of_ne (by omega), hd w hw]
      simp only [Finset.mem_erase, hne, ne_eq, not_false_eq_true, true_and]
  · have hS' := (Finset.mem_erase.mp hS).2
    rw [htU, curSet_upd I σ w _ 1 (fun k hk => by have := DA_ge I w k; omega),
      Function.update_of_ne (by omega)]
    exact hl w hw hS'
  · rw [Function.update_of_ne (by omega), h25, if_neg hNE, if_neg]
    rintro ⟨w, hw, he⟩
    exact hNE ⟨w, (Finset.mem_erase.mp hw).2, by rw [← htU]; exact he⟩
  · intro w hw k hk
    have := DA_ge I w k
    rw [Function.update_of_ne (by omega)]; exact hb w hw k hk

noncomputable def STc : ℕ := 15 + forCost (LL I) 1 60 + forCost I.n 1 (UBc I)

theorem STEP_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (v : Fin I.n) (c0 : ℕ)
    (hvS : v ∈ t.S) (hv : t.L v = {c0}) (hNE : ¬ t.HasEmpty)
    (hsubT : ∀ w (hw : w < I.n), (⟨w, hw⟩ : Fin I.n) ∈ t.S → t.L ⟨w, hw⟩ ⊆ LN I w) :
    SHT W STEP (fun σ => Frame I bk σ ∧ Rep I t σ ∧ σ 21 = v.val)
      (fun σ => Frame I bk σ ∧ Rep I (stepSt I t v c0) σ ∧ σ 21 = v.val) (STc I) := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hval : ∀ z : ℕ, z ≤ EE I + 4 * LL I + 2 → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz; rw [Int.natAbs_natCast]
    generalize Bg I = B at hW hBg; omega
  have hvn := v.isLt
  have hoff : offN I v.val + 1 + szN I v.val ≤ LL I := by
    have := offN_mono I (show v.val + 1 ≤ I.n by omega); rw [offN_succ, offN_n] at this; omega
  have hiB := iB_ge I (fun _ => 0)
  have hEE : EE I = iB I + LL I := rfl
  have hvS' : (⟨v.val, v.isLt⟩ : Fin I.n) ∈ t.S := hvS
  -- step 1: o := OFF[v]
  have a1 : SHT W (.asg 33 (eOFF (.v 21))) (fun σ => Frame I bk σ ∧ Rep I t σ ∧ σ 21 = v.val)
      (fun σ => Frame I bk σ ∧ Rep I t σ ∧ σ 21 = v.val ∧ σ 33 = offN I v.val) 5 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hR, h21⟩
    have e : (eOFF (.v 21)).eval σ = offN I v.val := by
      simp only [eOFF, Ex.eval, h21, hF.1.2.2.1]
      rw [show ((EE I : ℤ) + (v.val : ℤ)).toNat = EE I + v.val by omega, hF.2.1 v.val hvn]
    refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, ?_⟩
    · simp only [Ex.eval, h21, hF.1.2.2.1]; have := hval (EE I + v.val) (by omega); push_cast at this; exact this
    · simp only [Ex.eval, h21, hF.1.2.2.1]; push_cast; omega
    · rw [e]
      refine ⟨Frame_upd I σ 33 _ hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by have := BB_ge64 I; omega)), Rep_upd_scalar I t σ 33 _ (by norm_num) (by norm_num) hR,
        ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h21
      · rw [Function.update_self]
  -- step 2: sz := IN[o]
  have a2 : SHT W (.asg 34 (eIN (.v 33)))
      (fun σ => Frame I bk σ ∧ Rep I t σ ∧ σ 21 = v.val ∧ σ 33 = offN I v.val)
      (fun σ => Frame I bk σ ∧ Rep I t σ ∧ σ 21 = v.val ∧ σ 33 = offN I v.val ∧ σ 34 = szN I v.val) 5 := by
    apply SHT.asg (by decide)
    rintro σ ⟨hF, hR, h21, h33⟩
    have e := eval_eIN33 I σ v.val hvn hF h33
    refine ⟨by norm_num, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, ?_⟩
    · simp only [Ex.eval, h33, hF.1.2.1]; have := hval (iB I + offN I v.val) (by omega); push_cast at this; exact this
    · simp only [Ex.eval, h33, hF.1.2.1]; push_cast; omega
    · rw [e]
      refine ⟨Frame_upd I σ 34 _ hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by have := BB_ge64 I; omega)), Rep_upd_scalar I t σ 34 _ (by norm_num) (by norm_num) hR,
        ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (by norm_num)]; exact h21
      · rw [Function.update_of_ne (by norm_num)]; exact h33
      · rw [Function.update_self]
  -- step 3: find the colour
  have hN : szN I v.val + 2 < 2 ^ W := by
    have := hval (szN I v.val + 2) (by omega); rwa [Int.natAbs_natCast] at this
  have a3 := SHT.forL (W := W) (i := 23) (hi := .v 34) (body := FBODY)
    (P := fun σ => Frame I bk σ ∧ Rep I t σ ∧ σ 21 = v.val ∧ σ 33 = offN I v.val ∧ σ 34 = szN I v.val)
    (szN I v.val) (FI I bk t v c0) (by norm_num) (by decide) hN
    (fun σ ⟨hF, hR, h21, h33, h34⟩ => FI_upd23 I t v c0 0 σ 0
      ⟨hF, hR, h21, h33, h34, fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.2.2.2.2.1]⟩)
    (fun j σ z hI => FI_upd23 I t v c0 j σ z hI)
    (fun j hj => FBODY_ht I W hW t v c0 hvS hv j hj)
  -- step 4: DEAD[v] := 1, step 5: neighbour loop
  have hn2 : I.n + 2 < 2 ^ W := by
    have := hval (I.n + 2) (by omega); rwa [Int.natAbs_natCast] at this
  have a5 := SHT.forL (W := W) (i := 22) (hi := .v 20) (body := UBODY)
    (P := UI I bk t v c0 0) I.n (UI I bk t v c0) (by norm_num) (by decide) hn2
    (fun σ h => UI_upd I t v c0 0 σ 22 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) h)
    (fun j σ _ hI => ⟨by simp [Ex.ok], by simp [Ex.eval, hI.1.1.2.2.2.1]⟩)
    (fun j σ z hI => UI_upd I t v c0 j σ 22 z (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hI)
    (fun j hj => UBODY_ht I W hW t v c0 j hj hNE hsubT)
  have a4 : SHT W (.wr (.add (.v 30) (.v 21)) (.c 1))
      (fun σ => FI I bk t v c0 (szN I v.val) σ ∧ σ 23 = szN I v.val) (UI I bk t v c0 0) 5 := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨⟨hF, hR, h21, h33, h34, hc⟩, _⟩
    have e : ((EE I : ℤ) + I.n + v.val) = ((EE I + I.n + v.val : ℕ) : ℤ) := by push_cast; ring
    have ea : ((Ex.add (.v 30) (.v 21)).eval σ) = ((EE I + I.n + v.val : ℕ) : ℤ) := by
      simp only [Ex.eval, h21, hF.1.2.2.2.2.1]; exact e
    refine ⟨⟨by simp [Ex.ok], by simp [Ex.ok], by rw [← Ex.eval, ea]; exact hval _ (by omega)⟩, ?_, ?_, ?_⟩
    · simp only [Ex.ok]; exact hval 1 (by omega)
    · rw [ea]; exact_mod_cast (show 16 ≤ EE I + I.n + v.val by omega)
    · rw [ea, Int.toNat_natCast]
      simp only [Ex.eval]
      apply UI_zero I t v c0 σ hNE hvS hF hR h21
      apply hc
      have hne : (t.L ⟨v.val, v.isLt⟩).Nonempty := by
        have hv' : t.L ⟨v.val, v.isLt⟩ = {c0} := hv
        rw [hv']; simp
      rw [(hR.2.1 v.val hvn hvS').1, curSet_eq] at hne
      obtain ⟨x, hx⟩ := hne
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hx
      obtain ⟨k, ⟨hk, h0⟩, _⟩ := hx
      exact ⟨k, hk, h0⟩
  refine SHT.cost_le (SHT.seq a1 (SHT.seq a2 (SHT.seq a3 (SHT.seq a4
    (a5.mono (fun _ h => h) (fun σ h => UI_n_Rep I t v c0 σ h.1) le_rfl))))) ?_
  have := forCost_mono 1 60 (szN_le_LL I v.val hvn)
  simp only [STc, Ex.size]
  omega

end KColoringFaster.ListBootstrap.Norm


