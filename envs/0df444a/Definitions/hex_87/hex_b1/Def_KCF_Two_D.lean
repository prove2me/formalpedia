-- Prove2me | Definitions.hex_87.hex_b1.Def_KCF_Two_D
-- name    : KCF_Two_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:12:07.177116+00:00
-- url     : https://prove2.me/theorems/87b10eb9-76c3-59be-a8e4-50d9c6dc3874
-- title:
--   Snapshot and restore of the mutable state
-- statement:
--   Two RAM copy loops: `SNAP` copies the mutable region of the normalization data structure (alive flags, list sizes and deletion flags, of total length $2n+L$) to a backup region above it, and `RESTORE` copies it back. The file proves their Hoare triples, and that the representation of a propagation state depends only on this region and on the conflict flag, so restoring the backup restores the represented state.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 5, proof of Theorem 5.2, base case k ≤ 2 (2-list-coloring via 2-SAT [APT79]), p. 26; and Section 3, Lemma 3.2 (Normalization), p. 8.

import Mathlib
import Definitions.hex_bb.hex_87.Def_KCF_Two_C
import Definitions.hex_fa.hex_4c.Def_KCF_Norm_L

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU
open KColoringFaster.ListBootstrap.Two

variable (I : ListInstance) {bk : ℕ → Option ℤ}

def eM : Ex := .add (.sub (.v 32) (.v 30)) (.v 16)

def eBB : Ex := .add (.add (.v 32) (.v 16)) (.c 16)

def SNAP : St := St.forL 35 eM (.wr (.add eBB (.v 35)) (.rd (.add (.v 30) (.v 35))))

def RESTORE : St := St.forL 35 eM (.wr (.add (.v 30) (.v 35)) (.rd (.add eBB (.v 35))))

def RST (d : ℤ) : St :=
  .seq (.wr (.add (.add (.v 32) (eOFF (.v 21))) (.c d)) (.c 1)) (.wr (.add (.v 31) (.v 21)) (.c 1))

noncomputable def MM : ℕ := I.n + I.n + LL I

def bkOf (g : ℕ → ℤ) (j : ℕ) : ℕ → Option ℤ := fun i => if i < j then some (g i) else none

def RegEq (g : ℕ → ℤ) (σ : ℕ → ℤ) : Prop := ∀ i, i < MM I → σ (EE I + I.n + i) = g i

theorem eval_eM (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (hF : Frame I bk σ) :
    eM.ok W σ ∧ eM.eval σ = (MM I : ℤ) := by
  obtain ⟨⟨f16, -, -, -, f30, -, f32, -⟩, -, -⟩ := hF
  have hv := hval_of I W hW
  have hnL := n_le_LL I
  have e1 : σ 32 - σ 30 = ((I.n + I.n : ℕ) : ℤ) := by rw [f32, f30]; push_cast; ring
  have e2 : σ 32 - σ 30 + σ 16 = ((MM I : ℕ) : ℤ) := by rw [e1, f16, MM]; push_cast; ring
  constructor
  · simp only [eM, Ex.ok, Ex.eval]
    refine ⟨⟨by norm_num, by norm_num, ?_⟩, by norm_num, ?_⟩
    · rw [e1]; exact hv _ (by omega)
    · rw [e2]; exact hv _ (by unfold MM; omega)
  · simp only [eM, Ex.eval]; exact e2

theorem eval_eBB (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (hF : Frame I bk σ) :
    eBB.ok W σ ∧ eBB.eval σ = (BB I : ℤ) := by
  obtain ⟨⟨f16, -, -, -, -, -, f32, -⟩, -, -⟩ := hF
  have hv := hval_of I W hW
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have e1 : σ 32 + σ 16 = ((EE I + I.n + I.n + I.n + LL I : ℕ) : ℤ) := by
    rw [f32, f16]; push_cast; ring
  have e2 : σ 32 + σ 16 + 16 = ((BB I : ℕ) : ℤ) := by rw [e1, BB]; push_cast; ring
  constructor
  · simp only [eBB, Ex.ok, Ex.eval]
    refine ⟨⟨by norm_num, by norm_num, ?_⟩, ?_, ?_⟩
    · rw [e1]; exact hv _ (by omega)
    · have := hv 16 (by omega); simpa using this
    · rw [e2]; exact hv _ (by unfold BB; omega)
  · simp only [eBB, Ex.eval]; exact e2

theorem Rep_congr (c : PropState I.n) (σ σ' : ℕ → ℤ) (h : Rep I c σ)
    (hreg : ∀ i, i < MM I → σ' (EE I + I.n + i) = σ (EE I + I.n + i)) (h25 : σ' 25 = σ 25) :
    Rep I c σ' := by
  obtain ⟨hd, hl, h5, hb⟩ := h
  have hMM : MM I = I.n + I.n + LL I := rfl
  have hcur : ∀ w, w < I.n → curSet I σ' w = curSet I σ w := by
    intro w hw
    rw [curSet_eq, curSet_eq]; congr 1; apply Finset.filter_congr; intro k hk
    have := DA_lt I w k hw (Finset.mem_range.mp hk)
    have e : DA I w k = EE I + I.n + (DA I w k - (EE I + I.n)) := by omega
    rw [e, hreg _ (by omega)]
  refine ⟨fun w hw => ?_, fun w hw hS => ?_, ?_, fun w hw k hk => ?_⟩
  · rw [hreg w (by omega)]; exact hd w hw
  · have e : EE I + I.n + I.n + w = EE I + I.n + (I.n + w) := by ring
    rw [hcur w hw, e, hreg _ (by omega), ← e]; exact hl w hw hS
  · rw [h25]; exact h5
  · have := entry_lt I w k hw hk
    have e : EE I + I.n + I.n + I.n + (offN I w + 1 + k) = EE I + I.n + (I.n + I.n + (offN I w + 1 + k)) := by
      ring
    rw [e, hreg _ (by omega), ← e]; exact hb w hw k hk

theorem Frame_weak (bk' : ℕ → Option ℤ) (σ : ℕ → ℤ) (h : Frame I bk σ)
    (hb : ∀ i z, bk' i = some z → bk i = some z) : Frame I bk' σ :=
  ⟨h.1, h.2.1, fun i z hz => h.2.2 i z (hb i z hz)⟩

theorem Frame_snap (g : ℕ → ℤ) (j : ℕ) (σ : ℕ → ℤ) (h : Frame I (bkOf g j) σ) :
    Frame I (bkOf g (j + 1)) (Function.update σ (BB I + j) (g j)) := by
  have hB := BB_ge64 I
  have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl
  have hEE : EE I = iB I + LL I := rfl
  refine ⟨F0_upd I σ _ _ h.1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (Or.inr (by omega)), fun v hv => ?_, fun i y hy => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.2.1 v hv
  · simp only [bkOf] at hy
    split_ifs at hy with hi
    · obtain rfl := Option.some_inj.mp hy
      by_cases hij : i = j
      · subst hij; simp
      · rw [Function.update_of_ne (by omega)]
        exact h.2.2 i (g i) (by simp only [bkOf]; rw [if_pos (by omega)])

theorem RegEq_upd (g : ℕ → ℤ) (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (h : RegEq I g σ)
    (ha : a < EE I + I.n ∨ EE I + I.n + MM I ≤ a) : RegEq I g (Function.update σ a z) := by
  intro i hi; rw [Function.update_of_ne (by omega)]; exact h i hi

theorem SNAP_ht (W : ℕ) (hW : Bg I < 2 ^ W) (g : ℕ → ℤ) (X : (ℕ → ℤ) → Prop)
    (hX35 : ∀ σ z, X σ → X (Function.update σ 35 z))
    (hXh : ∀ σ a z, BB I ≤ a → X σ → X (Function.update σ a z)) :
    SHT W SNAP (fun σ => Frame I bk σ ∧ RegEq I g σ ∧ X σ)
      (fun σ => Frame I (bkOf g (MM I)) σ ∧ RegEq I g σ ∧ X σ) (forCost (MM I) eM.size 12) := by
  have hv := hval_of I W hW
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl
  have hMM : MM I = I.n + I.n + LL I := rfl
  have hiB := iB_ge I (fun _ => 0)
  have h35 : ∀ (b : ℕ → Option ℤ) σ (z : ℤ), Frame I b σ → RegEq I g σ → X σ →
      Frame I b (Function.update σ 35 z) ∧ RegEq I g (Function.update σ 35 z) ∧
        X (Function.update σ 35 z) := by
    intro b σ z hF hR hX
    exact ⟨Frame_upd I σ 35 z hF (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by omega)),
      RegEq_upd I g σ 35 z hR (Or.inl (by omega)), hX35 σ z hX⟩
  have hN : MM I + 2 < 2 ^ W := by
    have := hv (MM I + 2) (by omega); rwa [Int.natAbs_natCast] at this
  have hl := SHT.forL (W := W) (i := 35) (hi := eM)
    (body := .wr (.add eBB (.v 35)) (.rd (.add (.v 30) (.v 35))))
    (P := fun σ => Frame I bk σ ∧ RegEq I g σ ∧ X σ) (MM I)
    (fun j σ => Frame I (bkOf g j) σ ∧ RegEq I g σ ∧ X σ) (Tb := 12) (by norm_num) (by decide) hN
    (fun σ ⟨hF, hR, hX⟩ => h35 _ σ 0
      (Frame_weak I _ σ hF (fun i z hz => by simp [bkOf] at hz)) hR hX)
    (fun j σ _ hI => eval_eM I W hW σ hI.1)
    (fun j σ z ⟨hF, hR, hX⟩ => h35 _ σ z hF hR hX)
    (fun j hj => by
      apply SHT.wr (by decide) (by decide)
      rintro σ ⟨⟨hF, hR, hX⟩, h35'⟩
      obtain ⟨hBok, hBev⟩ := eval_eBB I W hW σ hF
      have ea := eval_arr I W hW σ 30 35 j (EE I + I.n) (by norm_num) (by norm_num) hF.1.2.2.2.2.1
        h35' (by omega) (by omega)
      have eadr : (Ex.add eBB (.v 35)).eval σ = ((BB I + j : ℕ) : ℤ) := by
        simp only [Ex.eval, hBev, h35']; push_cast; ring
      refine ⟨⟨hBok, by simp [Ex.ok], ?_⟩, ea.2, ?_, ?_⟩
      · have := hv (BB I + j) (by omega)
        rw [show Ex.eval σ eBB + Ex.eval σ (Ex.v 35) = ((BB I + j : ℕ) : ℤ) from eadr]; exact this
      · rw [eadr]; exact_mod_cast (show 16 ≤ BB I + j by omega)
      · rw [eadr, Int.toNat_natCast, ea.1, hR j hj]
        refine ⟨⟨Frame_snap I g j σ hF, RegEq_upd I g σ _ _ hR (Or.inr (by omega)), hXh σ _ _ (by omega) hX⟩, ?_⟩
        rw [Function.update_of_ne (by omega)]; exact h35')
  exact hl.mono (fun _ h => h) (fun _ h => h.1) le_rfl

theorem RESTORE_ht (W : ℕ) (hW : Bg I < 2 ^ W) (g : ℕ → ℤ) :
    SHT W RESTORE (fun σ => Frame I (bkOf g (MM I)) σ)
      (fun σ => Frame I (bkOf g (MM I)) σ ∧ RegEq I g σ) (forCost (MM I) eM.size 12) := by
  have hv := hval_of I W hW
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl
  have hMM : MM I = I.n + I.n + LL I := rfl
  have hiB := iB_ge I (fun _ => 0)
  have hN : MM I + 2 < 2 ^ W := by
    have := hv (MM I + 2) (by omega); rwa [Int.natAbs_natCast] at this
  have hl := SHT.forL (W := W) (i := 35) (hi := eM)
    (body := .wr (.add (.v 30) (.v 35)) (.rd (.add eBB (.v 35))))
    (P := fun σ => Frame I (bkOf g (MM I)) σ) (MM I)
    (fun j σ => Frame I (bkOf g (MM I)) σ ∧ ∀ i, i < j → σ (EE I + I.n + i) = g i) (Tb := 12)
    (by norm_num) (by decide) hN
    (fun σ hF => ⟨Frame_upd I σ 35 0 hF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by omega)),
      fun i hi => absurd hi (by omega)⟩)
    (fun j σ _ hI => eval_eM I W hW σ hI.1)
    (fun j σ z ⟨hF, hR⟩ => ⟨Frame_upd I σ 35 z hF (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by omega)),
      fun i hi => by rw [Function.update_of_ne (by omega)]; exact hR i hi⟩)
    (fun j hj => by
      apply SHT.wr (by decide) (by decide)
      rintro σ ⟨⟨hF, hR⟩, h35'⟩
      obtain ⟨hBok, hBev⟩ := eval_eBB I W hW σ hF
      have f30 := hF.1.2.2.2.2.1
      have eadr : (Ex.add (.v 30) (.v 35)).eval σ = ((EE I + I.n + j : ℕ) : ℤ) := by
        simp only [Ex.eval, f30, h35']; push_cast; ring
      have eb : (Ex.add eBB (.v 35)).eval σ = ((BB I + j : ℕ) : ℤ) := by
        simp only [Ex.eval, hBev, h35']; push_cast; ring
      have hval : (Ex.rd (.add eBB (.v 35))).eval σ = g j := by
        simp only [Ex.eval] at eb ⊢
        rw [eb, Int.toNat_natCast]
        exact hF.2.2 j (g j) (by simp only [bkOf]; rw [if_pos hj])
      refine ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ⟨⟨hBok, by simp [Ex.ok], ?_⟩, ?_⟩, ?_, ?_⟩
      · rw [show Ex.eval σ (Ex.v 30) + Ex.eval σ (Ex.v 35) = ((EE I + I.n + j : ℕ) : ℤ) from eadr]
        exact hv _ (by omega)
      · rw [show Ex.eval σ eBB + Ex.eval σ (Ex.v 35) = ((BB I + j : ℕ) : ℤ) from eb]
        exact hv _ (by omega)
      · rw [show Ex.eval σ (eBB.add (Ex.v 35)) = ((BB I + j : ℕ) : ℤ) from eb]
        exact_mod_cast (show 16 ≤ BB I + j by omega)
      · rw [eadr]; exact_mod_cast (show 16 ≤ EE I + I.n + j by omega)
      · rw [eadr, Int.toNat_natCast, hval]
        refine ⟨⟨Frame_upd I σ _ _ hF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (Or.inr (by omega)) (Or.inl (by omega)), fun i hi => ?_⟩, ?_⟩
        · by_cases hij : i = j
          · subst hij; simp
          · rw [Function.update_of_ne (by omega)]; exact hR i (by omega)
        · rw [Function.update_of_ne (by omega)]; exact h35')
  exact hl.mono (fun _ h => h) (fun _ h => ⟨h.1.1, h.1.2⟩) le_rfl

end KColoringFaster.ListBootstrap.Norm


