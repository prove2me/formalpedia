-- Prove2me | Definitions.hex_43.hex_a8.Def_KCF_Norm_D
-- name    : KCF_Norm_D
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T20:48:02.101859+00:00
-- url     : https://prove2.me/theorems/43a894aa-057c-4b12-9c96-fc159838da0d
-- title:
--   Normalization program: deleting a colour from one list
-- statement:
--   Correctness of the inner loop that deletes a colour $c$ from the current list of a neighbour $u$ by setting the corresponding deletion flag, maintaining list sizes and the empty-list flag.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3, Lemma 3.2 (Normalization), part (ii), p. 8.

import Mathlib
import Definitions.hex_75.hex_07.Def_KCF_Norm_C

open Classical

namespace KColoringFaster.ListBootstrap.Norm
open KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc CongruencyTU

variable (I : ListInstance) {bk : ℕ → Option ℤ}

/-- Partially applied propagation step: neighbours `w < u` already processed. -/
noncomputable def tU (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) (u : ℕ) : PropState I.n :=
  ⟨t.S.erase v, fun w => if w.val < u ∧ w ∈ t.S ∧ I.G.Adj v w then t.L w \ {c0} else t.L w⟩

/-- Deletion flags are bits. -/
def Bits (σ : ℕ → ℤ) : Prop :=
  ∀ w, w < I.n → ∀ k, k < szN I w → σ (DA I w k) = 0 ∨ σ (DA I w k) = 1

/-- Invariant of the inner deletion loop at neighbour `u`, entry `k`. -/
def KI (bk : ℕ → Option ℤ) (t : PropState I.n) (v : Fin I.n) (c0 : ℕ) (u : ℕ) (hu : u < I.n) (k : ℕ)
    (σ : ℕ → ℤ) : Prop :=
  Frame I bk σ ∧ σ 21 = v.val ∧ σ 26 = c0 ∧ σ 22 = u ∧ σ 33 = offN I u ∧ σ 34 = szN I u ∧
  (∀ w (hw : w < I.n), σ (EE I + I.n + w) = if (⟨w, hw⟩ : Fin I.n) ∈ t.S.erase v then 0 else 1) ∧
  (∀ w (hw : w < I.n), (⟨w, hw⟩ : Fin I.n) ∈ t.S.erase v → w ≠ u →
    (tU I t v c0 u).L ⟨w, hw⟩ = curSet I σ w ∧
      σ (EE I + I.n + I.n + w) = ((tU I t v c0 u).L ⟨w, hw⟩).card) ∧
  curSet I σ u = t.L ⟨u, hu⟩ \ ({c0} ∩ (Finset.range k).image (colN I u)) ∧
  σ (EE I + I.n + I.n + u) = (curSet I σ u).card ∧
  σ 25 = (if (tU I t v c0 u).HasEmpty ∨ curSet I σ u = ∅ then 1 else 0) ∧
  Bits I σ

theorem KI_skip (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (hu : u < I.n) (k : ℕ)
    (hk : k < szN I u) (σ : ℕ → ℤ) (hI : KI I bk t v c0 u hu k σ)
    (hsk : σ (DA I u k) ≠ 0 ∨ colN I u k ≠ c0) : KI I bk t v c0 u hu (k + 1) σ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hcur, h10, h11, h12⟩ := hI
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10, h11, h12⟩
  rw [hcur]
  rw [Finset.range_add_one, Finset.image_insert]
  by_cases hc : colN I u k = c0
  · have hd : σ (DA I u k) ≠ 0 := by tauto
    have hnot := colN_not_mem_curSet I σ u k hk hd
    rw [hcur, hc] at hnot
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_image, Finset.mem_range] at hnot ⊢
    constructor
    · rintro ⟨hx, hx2⟩; exact ⟨hx, fun ⟨e, _⟩ => by subst e; exact hnot ⟨hx, fun ⟨_, h⟩ => hx2 ⟨rfl, h⟩⟩⟩
    · rintro ⟨hx, hx2⟩; exact ⟨hx, fun ⟨e, h⟩ => hx2 ⟨e, Or.inr h⟩⟩
  · ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton, Finset.mem_insert,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx, hx2⟩; exact ⟨hx, fun ⟨e, h⟩ => hx2 ⟨e, h.resolve_left (fun h' => hc (h' ▸ e.symm ▸ rfl))⟩⟩
    · rintro ⟨hx, hx2⟩; exact ⟨hx, fun ⟨e, h⟩ => hx2 ⟨e, Or.inr h⟩⟩


theorem Frame_upd (σ : ℕ → ℤ) (a : ℕ) (z : ℤ) (h : Frame I bk σ) (h1 : a ≠ 16) (h2 : a ≠ 17)
    (h3 : a ≠ 18) (h4 : a ≠ 20) (h5 : a ≠ 30) (h6 : a ≠ 31) (h7 : a ≠ 32)
    (h8 : a < iB I ∨ EE I + I.n ≤ a) (h9 : a < BB I ∨ ∀ i, bk i = none) :
    Frame I bk (Function.update σ a z) := by
  refine ⟨F0_upd I σ a z h.1 h1 h2 h3 h4 h5 h6 h7 (by omega), fun v hv => ?_, fun i y hy => ?_⟩
  · rw [Function.update_of_ne (by unfold EE at h8 ⊢; omega)]; exact h.2.1 v hv
  · rcases h9 with h9 | h9
    · rw [Function.update_of_ne (by omega)]; exact h.2.2 i y hy
    · rw [h9 i] at hy; exact absurd hy (by simp)

theorem iB_ge (σ : ℕ → ℤ) : 64 ≤ iB I := by unfold iB inBase; omega

/-- Evaluation of the entry expressions. -/
theorem eval_kIdx (σ : ℕ → ℤ) (o k : ℕ) (h33 : σ 33 = o) (h23 : σ 23 = k) :
    kIdx.eval σ = ((o + 1 + k : ℕ) : ℤ) := by
  simp [kIdx, Ex.eval, h33, h23]

theorem eval_eDEL (σ : ℕ → ℤ) (u k : ℕ) (hF : Frame I bk σ) (h33 : σ 33 = offN I u) (h23 : σ 23 = k) :
    (eDEL kIdx).eval σ = σ (DA I u k) := by
  simp only [eDEL, Ex.eval, kIdx, h33, h23, hF.1.2.2.2.2.2.2.1]
  all_goals (congr 1; try (unfold DA; omega))

theorem eval_eIN_kIdx (σ : ℕ → ℤ) (u k : ℕ) (hu : u < I.n) (hk : k < szN I u) (hF : Frame I bk σ)
    (h33 : σ 33 = offN I u) (h23 : σ 23 = k) : (eIN kIdx).eval σ = colN I u k := by
  simp only [eIN, Ex.eval, kIdx, h33, h23, hF.1.2.1]
  have := entry_lt I u k hu hk
  rw [show ((iB I : ℤ) + ((offN I u : ℤ) + 1 + (k : ℤ))).toNat = iB I + (offN I u + 1 + k) by omega,
    hF.1.2.2.2.2.2.2.2 _ this, encList_col I u k hu hk]

theorem ok_kIdx (W : ℕ) (hW : Bg I < 2 ^ W) (σ : ℕ → ℤ) (u k : ℕ) (hu : u < I.n) (hk : k < szN I u)
    (hF : Frame I bk σ) (h33 : σ 33 = offN I u) (h23 : σ 23 = k) :
    (eDEL kIdx).ok W σ ∧ (eIN kIdx).ok W σ ∧ (kIdx).ok W σ := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have he := entry_lt I u k hu hk
  have hEE : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hv : ∀ z : ℕ, z ≤ EE I + 4 * LL I + 2 → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz; rw [Int.natAbs_natCast]
    generalize Bg I = B at hW hBg; omega
  obtain ⟨⟨f16, f17, f18, f20, f30, f31, f32, fin⟩, _⟩ := hF
  have hiB := iB_ge I σ
  have hk1 : kIdx.ok W σ := by
    simp only [kIdx, Ex.ok, Ex.eval, h33, h23]
    refine ⟨⟨by norm_num, hv 1 (by omega), ?_⟩, by norm_num, ?_⟩
    · have := hv (offN I u + 1) (by omega); push_cast at this; exact this
    · have := hv (offN I u + 1 + k) (by omega); push_cast at this; exact this
  have hkv : kIdx.eval σ = ((offN I u + 1 + k : ℕ) : ℤ) := eval_kIdx σ _ _ h33 h23
  have e1 : Ex.eval σ ((Ex.v 32).add kIdx) = ((EE I + I.n + I.n + I.n + (offN I u + 1 + k) : ℕ) : ℤ) := by
    simp only [Ex.eval, kIdx, h33, h23, f32]; push_cast; ring
  have e2 : Ex.eval σ ((Ex.v 17).add kIdx) = ((iB I + (offN I u + 1 + k) : ℕ) : ℤ) := by
    simp only [Ex.eval, kIdx, h33, h23, f17]; push_cast; ring
  refine ⟨⟨⟨by simp [Ex.ok], hk1, ?_⟩, ?_⟩, ⟨⟨by simp [Ex.ok], hk1, ?_⟩, ?_⟩, hk1⟩
  · have := hv _ (show EE I + I.n + I.n + I.n + (offN I u + 1 + k) ≤ EE I + 4 * LL I + 2 by omega)
    rw [← e1] at this; exact this
  · rw [e1]; push_cast; omega
  · have := hv _ (show iB I + (offN I u + 1 + k) ≤ EE I + 4 * LL I + 2 by unfold EE; omega)
    rw [← e2] at this; exact this
  · rw [e2]; push_cast; omega

theorem KI_after_del (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ) (hu : u < I.n) (k : ℕ)
    (hk : k < szN I u) (σ : ℕ → ℤ) (hI : KI I bk t v c0 u hu k σ) (h0 : σ (DA I u k) = 0)
    (hc : colN I u k = c0) (f : ℤ)
    (hf : f = if (tU I t v c0 u).HasEmpty ∨ (curSet I σ u).card - 1 = 0 then 1 else 0) :
    KI I bk t v c0 u hu (k + 1) (Function.update (Function.update (Function.update σ (DA I u k) 1)
      (EE I + I.n + I.n + u) (σ (EE I + I.n + I.n + u) - 1)) 25 f) := by
  obtain ⟨hF, h21, h26, h22, h33, h34, hdead, hoth, hcur, hcnt, h25, hbits⟩ := hI
  have hiB := iB_ge I σ
  have hEE : EE I = iB I + LL I := rfl
  have hDA := DA_lt I u k hu hk
  have hmem := colN_mem_curSet I σ u k hk h0
  have hpos : 0 < (curSet I σ u).card := Finset.card_pos.mpr ⟨_, hmem⟩
  -- curSet after the update
  have hcs : curSet I (Function.update (Function.update (Function.update σ (DA I u k) 1)
      (EE I + I.n + I.n + u) (σ (EE I + I.n + I.n + u) - 1)) 25 f) u = (curSet I σ u).erase c0 := by
    rw [curSet_upd I _ u 25 f (fun k' hk' => by have := DA_lt I u k' hu hk'; omega),
      curSet_upd I _ u _ _ (fun k' hk' => by have := DA_lt I u k' hu hk'; omega),
      curSet_del I σ u k hk h0 1 (by norm_num), hc]
  have hBB : BB I = EE I + I.n + I.n + I.n + LL I + 16 := rfl
  have hDA := DA_lt I u k hu hk
  have hB64 := BB_ge64 I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Frame_upd I _ 25 f ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (Or.inl (by omega)) (Or.inl (by omega))
    refine Frame_upd I _ _ _ ?_ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega)) (Or.inl (by omega))
    exact Frame_upd I _ _ _ hF (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (Or.inr (by omega)) (Or.inl (by omega))
  · simp (disch := omega) only [upd_ne]; exact h21
  · simp (disch := omega) only [upd_ne]; exact h26
  · simp (disch := omega) only [upd_ne]; exact h22
  · simp (disch := omega) only [upd_ne]; exact h33
  · simp (disch := omega) only [upd_ne]; exact h34
  · intro w hw; simp (disch := omega) only [upd_ne]; exact hdead w hw
  · intro w hw hwS hwu
    rw [curSet_upd I _ w 25 f (fun k' hk' => by have := DA_lt I w k' hw hk'; omega),
      curSet_upd I _ w _ _ (fun k' hk' => by have := DA_lt I w k' hw hk'; omega),
      curSet_upd I _ w _ _ (fun k' hk' h => hwu (DA_inj I u w k k' hu hw hk hk' h).1.symm)]
    refine ⟨(hoth w hw hwS hwu).1, ?_⟩
    simp (disch := omega) only [upd_ne]; exact (hoth w hw hwS hwu).2
  · rw [hcs, hcur]
    ext x
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hx, hx2, hx3⟩; exact ⟨hx2, fun ⟨e, _⟩ => hx e⟩
    · rintro ⟨hx2, hx3⟩
      have hxc : x ≠ c0 := fun e => hx3 ⟨e, k, by omega, by rw [hc, e]⟩
      exact ⟨hxc, hx2, fun ⟨e, _⟩ => hxc e⟩
  · rw [hcs, Finset.card_erase_of_mem (hc ▸ hmem)]
    simp (disch := omega) only [upd_ne, upd_eq]
    rw [hcnt]; push_cast [Nat.cast_sub (show 1 ≤ (curSet I σ u).card by omega)]; ring
  · simp (disch := omega) only [upd_eq]
    rw [hcs, hf]
    have e : (curSet I σ u).erase c0 = ∅ ↔ (curSet I σ u).card - 1 = 0 := by
      rw [← Finset.card_eq_zero, Finset.card_erase_of_mem (hc ▸ hmem)]
    simp only [e]
  · intro w hw k' hk'
    by_cases hwk : w = u ∧ k' = k
    · obtain ⟨rfl, rfl⟩ := hwk; right
      simp (disch := omega) only [upd_ne, upd_eq]
    · have hne : DA I w k' ≠ DA I u k := fun h => hwk (by
        have := DA_inj I w u k' k hw hu hk' hk h; exact ⟨this.1, this.2⟩)
      have := DA_lt I w k' hw hk'
      simp (disch := omega) only [upd_ne]
      exact hbits w hw k' hk'

theorem DELK_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ)
    (hu : u < I.n) (k : ℕ) (hk : k < szN I u) :
    SHT W DELK (fun σ => KI I bk t v c0 u hu k σ ∧ σ 23 = k ∧ σ (DA I u k) = 0 ∧ colN I u k = c0)
      (fun σ => KI I bk t v c0 u hu (k + 1) σ ∧ σ 23 = k) DELK.cost := by
  have hiB := iB_ge I (fun _ => 0)
  have hEE : EE I = iB I + LL I := rfl
  have hDA := DA_lt I u k hu hk
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have hnL := n_le_LL I
  have hEE' : EE I = 17 * LL I + 64 := by unfold EE iB inBase; ring
  have hv : ∀ z : ℕ, z ≤ EE I + 4 * LL I + 2 → ((z : ℤ)).natAbs < 2 ^ W := by
    intro z hz; rw [Int.natAbs_natCast]
    generalize Bg I = B at hW hBg; omega
  have hv' : ∀ z : ℤ, -1 ≤ z → z ≤ ((EE I + 4 * LL I + 2 : ℕ) : ℤ) → z.natAbs < 2 ^ W := by
    intro z h1 h2
    have := hv (EE I + 4 * LL I + 2) le_rfl
    rw [Int.natAbs_natCast] at this
    have : z.natAbs ≤ EE I + 4 * LL I + 2 := by omega
    omega
  let Pre : (ℕ → ℤ) → Prop :=
    fun σ => KI I bk t v c0 u hu k σ ∧ σ 23 = k ∧ σ (DA I u k) = 0 ∧ colN I u k = c0
  have h1 : SHT W (.wr (.add (.v 32) kIdx) (.c 1)) Pre
      (fun σ => ∃ σ0, Pre σ0 ∧ σ = Function.update σ0 (DA I u k) 1)
      (((Ex.v 32).add kIdx).size + (Ex.c 1).size + 1) := by
    apply SHT.wr (by decide) (by decide)
    intro σ hσ
    have hσ' := hσ
    obtain ⟨hKI, h23, _, _⟩ := hσ'
    obtain ⟨okD, _, _⟩ := ok_kIdx I W hW σ u k hu hk hKI.1 hKI.2.2.2.2.1 h23
    have hA1 : Ex.eval σ ((Ex.v 32).add kIdx) = ((DA I u k : ℕ) : ℤ) := by
      simp only [Ex.eval, kIdx, hKI.2.2.2.2.1, h23, hKI.1.1.2.2.2.2.2.2.1, DA]; push_cast; ring
    refine ⟨okD.1, hv 1 (by omega), by rw [hA1]; push_cast; omega, σ, hσ, ?_⟩
    rw [hA1, Int.toNat_natCast]; rfl
  have h2 : SHT W (.wr (.add (.v 31) (.v 22)) (.sub (eCNT (.v 22)) (.c 1)))
      (fun σ => ∃ σ0, Pre σ0 ∧ σ = Function.update σ0 (DA I u k) 1)
      (fun σ => ∃ σ0, Pre σ0 ∧ σ = Function.update (Function.update σ0 (DA I u k) 1)
        (EE I + I.n + I.n + u) (σ0 (EE I + I.n + I.n + u) - 1))
      (((Ex.v 31).add (Ex.v 22)).size + ((eCNT (Ex.v 22)).sub (Ex.c 1)).size + 1) := by
    apply SHT.wr (by decide) (by decide)
    rintro σ ⟨σ0, hσ0, rfl⟩
    obtain ⟨hKI, h23, h0, hc⟩ := hσ0
    obtain ⟨hF, h21, h26, h22, h33, h34, hdead, hoth, hcur, hcnt, h25, hbits⟩ := hKI
    have f31 := hF.1.2.2.2.2.2.1
    have hmem := colN_mem_curSet I σ0 u k hk h0
    have hcard : (curSet I σ0 u).card ≤ LL I := by
      have := Finset.card_le_card (curSet_sub I σ0 u)
      have h2 : (LN I u).card = szN I u := rfl
      have := entry_lt I u (szN I u - 1) hu (by omega); omega
    have hpos : 0 < (curSet I σ0 u).card := Finset.card_pos.mpr ⟨_, hmem⟩
    have eA : Ex.eval (Function.update σ0 (DA I u k) 1) ((Ex.v 31).add (Ex.v 22)) =
        ((EE I + I.n + I.n + u : ℕ) : ℤ) := by
      simp only [Ex.eval]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), f31, h22]; push_cast; ring
    have eC : Ex.eval (Function.update σ0 (DA I u k) 1) (eCNT (Ex.v 22)) =
        σ0 (EE I + I.n + I.n + u) := by
      simp only [eCNT, Ex.eval]
      rw [show Function.update σ0 (DA I u k) 1 31 = σ0 31 from Function.update_of_ne (by omega) _ _,
        show Function.update σ0 (DA I u k) 1 22 = σ0 22 from Function.update_of_ne (by omega) _ _, f31, h22,
        show ((EE I : ℤ) + I.n + I.n + u).toNat = EE I + I.n + I.n + u by omega,
        Function.update_of_ne (by omega)]
    have okA : ((EE I + I.n + I.n + u : ℕ) : ℤ).natAbs < 2 ^ W := hv _ (by omega)
    rw [← eA] at okA
    refine ⟨⟨by simp [Ex.ok], by simp [Ex.ok], okA⟩,
      ⟨⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩, hv 1 (by omega), ?_⟩,
      by rw [eA]; push_cast; omega, σ0, ⟨⟨hF, h21, h26, h22, h33, h34, hdead, hoth, hcur, hcnt, h25, hbits⟩, h23, h0, hc⟩, ?_⟩
    · exact okA
    · rw [eA]; push_cast; omega
    · show (Ex.eval _ (eCNT (Ex.v 22)) - Ex.eval _ (Ex.c 1)).natAbs < 2 ^ W
      rw [eC, hcnt]; simp only [Ex.eval]; exact hv' _ (by omega) (by push_cast; omega)
    · rw [eA, Int.toNat_natCast]
      congr 1
      rw [Ex.eval, eC]; rfl
  -- the flag update
  have h3 : SHT W (.ite (eCNT (.v 22)) (.c 0) (.asg 25 (.c 1)) .skip)
      (fun σ => ∃ σ0, Pre σ0 ∧ σ = Function.update (Function.update σ0 (DA I u k) 1)
        (EE I + I.n + I.n + u) (σ0 (EE I + I.n + I.n + u) - 1))
      (fun σ => KI I bk t v c0 u hu (k + 1) σ ∧ σ 23 = k)
      ((eCNT (.v 22)).size + (Ex.c 0).size + (((Ex.c 1).size + 1) + 0 + 2)) := by
    have key : ∀ σ0, Pre σ0 →
        Ex.eval (Function.update (Function.update σ0 (DA I u k) 1) (EE I + I.n + I.n + u)
          (σ0 (EE I + I.n + I.n + u) - 1)) (eCNT (.v 22)) = σ0 (EE I + I.n + I.n + u) - 1 ∧
        Ex.ok W (Function.update (Function.update σ0 (DA I u k) 1) (EE I + I.n + I.n + u)
          (σ0 (EE I + I.n + I.n + u) - 1)) (eCNT (.v 22)) := by
      intro σ0 hσ0
      obtain ⟨hKI, h23, h0, hc⟩ := hσ0
      have f31 := hKI.1.1.2.2.2.2.2.1
      have h22 := hKI.2.2.2.1
      have e1 : Function.update (Function.update σ0 (DA I u k) 1) (EE I + I.n + I.n + u)
          (σ0 (EE I + I.n + I.n + u) - 1) 31 = σ0 31 := by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have e2 : Function.update (Function.update σ0 (DA I u k) 1) (EE I + I.n + I.n + u)
          (σ0 (EE I + I.n + I.n + u) - 1) 22 = σ0 22 := by
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have ea : ((σ0 31 + σ0 22 : ℤ)).toNat = EE I + I.n + I.n + u := by rw [f31, h22]; omega
      refine ⟨?_, ⟨⟨by simp [Ex.ok], by simp [Ex.ok], ?_⟩, ?_⟩⟩
      · simp only [eCNT, Ex.eval, e1, e2, ea, Function.update_self]
      · simp only [Ex.eval, e1, e2, f31, h22]
        have := hv (EE I + I.n + I.n + u) (by omega); push_cast at this; exact this
      · simp only [Ex.eval, e1, e2, f31, h22]; push_cast; omega
    apply SHT.ite (T1 := (Ex.c 1).size + 1) (T2 := 0) (by decide) (by decide) (fun σ ⟨σ0, hσ0, e⟩ => ⟨e ▸ (key σ0 hσ0).2, hv 0 (by omega)⟩)
    · apply SHT.asg (by decide)
      rintro σ ⟨⟨σ0, hσ0, rfl⟩, hle⟩
      rw [(key σ0 hσ0).1] at hle
      obtain ⟨hKI, h23, h0, hc⟩ := hσ0
      refine ⟨by norm_num, hv 1 (by omega), ?_, ?_⟩
      · refine KI_after_del I t v c0 u hu k hk σ0 hKI h0 hc _ ?_
        have hmem := colN_mem_curSet I σ0 u k hk h0
        simp only [Ex.eval] at hle
        rw [hKI.2.2.2.2.2.2.2.2.2.1] at hle
        simp only [Ex.eval]; rw [if_pos (Or.inr (by omega))]
      · simp only [Ex.eval] at *
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]; exact h23
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ ⟨⟨σ0, hσ0, rfl⟩, hle⟩
      rw [(key σ0 hσ0).1] at hle
      obtain ⟨hKI, h23, h0, hc⟩ := hσ0
      have hmem := colN_mem_curSet I σ0 u k hk h0
      have hne : curSet I σ0 u ≠ ∅ := Finset.ne_empty_of_mem hmem
      have hcnt := hKI.2.2.2.2.2.2.2.2.2.1
      have h25 := hKI.2.2.2.2.2.2.2.2.2.2.1
      refine ⟨?_, ?_⟩
      · have h := KI_after_del I t v c0 u hu k hk σ0 hKI h0 hc (σ0 25) ?_
        · convert h using 1
          symm; apply Function.update_eq_self_iff.mpr
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        · rw [h25]
          simp only [hne, or_false]
          simp only [Ex.eval] at hle
          rw [hcnt] at hle
          have : (curSet I σ0 u).card - 1 ≠ 0 := by omega
          simp only [this, or_false]
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact h23
  exact (SHT.seq h1 (SHT.seq h2 h3)).mono (fun σ h => h) (fun _ h => h) (by simp [DELK, St.seqs, St.cost])


theorem KBODY_ht (W : ℕ) (hW : Bg I < 2 ^ W) (t : PropState I.n) (v : Fin I.n) (c0 u : ℕ)
    (hu : u < I.n) (k : ℕ) (hk : k < szN I u) :
    SHT W KBODY (fun σ => KI I bk t v c0 u hu k σ ∧ σ 23 = k)
      (fun σ => KI I bk t v c0 u hu (k + 1) σ ∧ σ 23 = k) 100 := by
  have hBg := lin_le_Bg I 100 (by norm_num)
  have hLσ := LL_le_σ I
  have h0W : (0 : ℤ).natAbs < 2 ^ W := by simp
  have hcW : ∀ c : ℕ, c ≤ LL I → ((c : ℤ)).natAbs < 2 ^ W := by
    intro c hc; rw [Int.natAbs_natCast]; generalize Bg I = B at hW hBg; omega
  refine SHT.cost_le (SHT.ite (T1 := (St.ifEq (eIN kIdx) (.v 26) DELK .skip).cost) (T2 := 0)
    (by decide) (by decide) ?_ ?_ ?_) (by decide)
  · rintro σ ⟨hKI, h23⟩
    exact ⟨(ok_kIdx I W hW σ u k hu hk hKI.1 hKI.2.2.2.2.1 h23).1, h0W⟩
  · apply SHT.ifEq (by decide) (by decide)
    · rintro σ ⟨⟨hKI, h23⟩, _⟩
      exact ⟨(ok_kIdx I W hW σ u k hu hk hKI.1 hKI.2.2.2.2.1 h23).2.1, by simp [Ex.ok]⟩
    · refine (DELK_ht I W hW t v c0 u hu k hk).mono ?_ (fun _ h => h) le_rfl
      rintro σ ⟨⟨⟨hKI, h23⟩, hle⟩, heq⟩
      rw [eval_eDEL I σ u k hKI.1 hKI.2.2.2.2.1 h23] at hle
      rw [eval_eIN_kIdx I σ u k hu hk hKI.1 hKI.2.2.2.2.1 h23] at heq
      simp only [Ex.eval] at hle heq
      have hb := hKI.2.2.2.2.2.2.2.2.2.2.2 u hu k hk
      refine ⟨hKI, h23, by omega, ?_⟩
      rw [hKI.2.2.1] at heq; exact_mod_cast heq
    · refine (SHT.skip _).mono ?_ (fun _ h => h) (by decide)
      rintro σ ⟨⟨⟨hKI, h23⟩, hle⟩, hne⟩
      rw [eval_eIN_kIdx I σ u k hu hk hKI.1 hKI.2.2.2.2.1 h23] at hne
      simp only [Ex.eval] at hne
      rw [hKI.2.2.1] at hne
      exact ⟨KI_skip I t v c0 u hu k hk σ hKI (Or.inr (fun e => hne (by rw [e]))), h23⟩
  · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
    rintro σ ⟨⟨hKI, h23⟩, hle⟩
    rw [eval_eDEL I σ u k hKI.1 hKI.2.2.2.2.1 h23] at hle
    simp only [Ex.eval] at hle
    exact ⟨KI_skip I t v c0 u hu k hk σ hKI (Or.inl (by omega)), h23⟩
end KColoringFaster.ListBootstrap.Norm


