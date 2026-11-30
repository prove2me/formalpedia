-- Prove2me | Definitions.hex_e4.hex_f6.Def_KCF_L31_H
-- name    : KCF_L31_H
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:12:22.341714+00:00
-- url     : https://prove2.me/theorems/e4f6de33-ffac-5033-a3bf-44ed45928007
-- title:
--   Fixing all vertices
-- statement:
--   The loop over all vertices $v=0,\dots,n-1$ of the self-reduction of Lemma 3.1, with the invariant that the current instance is $\mathrm{fix}(I,v,f)$ and the potential $\mathbf 1[\text{colorable}]+\delta\cdot(\text{tests done})-\delta L$.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_32.hex_22.Def_KCF_L31_G

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem colorable_rInst (J : ListInstance) (v : ℕ) (hv : v < J.n) (h : ListColorable J) :
    ∃ c ∈ LN J v, ListColorable (rInst J v c) := by
  obtain ⟨col, h1, h2⟩ := h
  refine ⟨col ⟨v, hv⟩, ?_, col, fun u => ?_, h2⟩
  · unfold LN; rw [dif_pos hv]; exact h1 _
  · show col u ∈ (if (u : ℕ) = v then {col ⟨v, hv⟩} else J.L u)
    split_ifs with hu
    · rw [show u = ⟨v, hv⟩ from Fin.ext hu]; simp; rfl
    · exact h1 u

structure VI (cx : Ctx) (w : ℕ) (σ : ℕ → ℤ) : Prop where
  sb : SB cx σ
  hw : w ≤ cx.I.n
  h47 : σ 47 = cx.inB + offN cx.I w
  hfail : σ 78 = 0 ∨ σ 78 = 1
  hTD : ∃ TD m : ℕ, σ 77 = TD ∧ TD ≤ sumS cx.I w ∧ σ 43 = cx.NB0 + m * cx.ST ∧ m ≤ TD * (cx.R + 1)
  hJ : σ 78 = 0 → (∀ u < w, 0 ≤ σ (cx.OB + 1 + u) ∧ fOf cx σ u ∈ LN cx.I u) ∧
    ∃ CUR : ℕ, σ 44 = CUR ∧ 100 ≤ CUR ∧ JReg cx w (fOf cx σ) CUR σ

def GoodV (cx : Ctx) (w : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ 78 = 0 ∧ (∀ u < w, fOf cx σ u ∈ LN cx.I u) ∧ ListColorable (fixI cx.I w (fOf cx σ))

noncomputable def hV (cx : Ctx) (δ : ℝ) (w : ℕ) (σ : ℕ → ℤ) : ℝ :=
  (if GoodV cx w σ then 1 else 0) + δ * (σ 77).toNat - δ * cx.L

theorem hV_inv16 (cx : Ctx) (δ : ℝ) (w : ℕ) : Inv16 (hV cx δ w) := by
  intro r r' h
  have hOB := (OB_ge cx).1
  have hf : fOf cx r = fOf cx r' := funext fun u => fOf_congr cx r r' u (h _ (by omega))
  unfold hV GoodV
  rw [hf, h 78 (by norm_num), h 77 (by norm_num)]

theorem hV_upd (cx : Ctx) (δ : ℝ) (w : ℕ) (σ : ℕ → ℤ) (x : ℕ) (z : ℤ) (hx : 16 ≤ x) (hx' : x < 77) :
    hV cx δ w (Function.update σ x z) = hV cx δ w σ := by
  obtain ⟨hOB80, -⟩ := OB_ge cx
  have e : ∀ a, a ≠ x → Function.update σ x z a = σ a := fun a ha => Function.update_of_ne ha _ _
  have ef : fOf cx (Function.update σ x z) = fOf cx σ :=
    funext fun u => fOf_congr _ _ _ u (e _ (by omega))
  unfold hV GoodV
  rw [ef, e 78 (by omega), e 77 (by omega)]

theorem VI.upd {cx : Ctx} {w : ℕ} {σ : ℕ → ℤ} (h : VI cx w σ) (x : ℕ) (z : ℤ) (hx : x = 45) :
    VI cx w (Function.update σ x z) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have e : ∀ a, a ≠ x → Function.update σ x z a = σ a := fun a ha => Function.update_of_ne ha _ _
  have ef : fOf cx (Function.update σ x z) = fOf cx σ :=
    funext fun u => fOf_congr _ _ _ u (e _ (by omega))
  obtain ⟨NB, hNB, hNB1, hz⟩ := h.sb.hNB
  refine ⟨SB.transfer h.sb (fun a ha => e a (by omega)) ⟨NB, by rw [e 43 (by omega)]; exact hNB, hNB1,
    fun a ha => by rw [e a (by omega)]; exact hz a ha⟩, h.hw, ?_, ?_, ?_, ?_⟩
  · rw [e 47 (by omega)]; exact h.h47
  · rw [e 78 (by omega)]; exact h.hfail
  · obtain ⟨TD, m, h1, h2, h3, h4⟩ := h.hTD
    exact ⟨TD, m, by rw [e 77 (by omega)]; exact h1, h2, by rw [e 43 (by omega)]; exact h3, h4⟩
  · rw [e 78 (by omega), ef]
    intro h78
    obtain ⟨h1, CUR, h44, hcur, hJ, ⟨NB', h43, hc⟩, hsep⟩ := h.hJ h78
    refine ⟨fun u hu => by rw [e _ (by omega)]; exact h1 u hu, CUR, by rw [e 44 (by omega)]; exact h44, hcur,
      fun j hj => by rw [e _ (by omega)]; exact hJ j hj, ⟨NB', by rw [e 43 (by omega)]; exact h43, hc⟩, hsep⟩

def VPRE : St := .seq (.asg 48 (.rd (.v 47))) (.asg 49 (.v 78))

def VPOST : St := .seq (.ite (.v 49) (.c 0) (.asg 78 (.c 1)) .skip)
  (.asg 47 (.add (.add (.v 47) (.c 1)) (.v 48)))

def VBODY (P : Program) : PS := .seq (.st VPRE) (.seq (CLOOP P) (.st VPOST))

def VLOOP (P : Program) : PS := PS.forL 45 (.v 40) (VBODY P)

theorem room_basic (cx : Ctx) (hRoom : Room cx) : cx.NB0 + 4 * cx.L + 200 < 2 ^ cx.W := by
  unfold Room at hRoom; have := Nat.one_le_two_pow (n := cx.E); omega

theorem vpre_st (cx : Ctx) (δ : ℝ) (w : ℕ) (hw : w < cx.I.n) (hRoom : Room cx) (σ0 : ℕ → ℤ)
    (hP : VI cx w σ0 ∧ σ0 45 = w) :
    SHT cx.W VPRE (· = σ0) (fun σ => CI cx w 0 σ ∧ hV cx δ w σ0 ≤ hC cx δ w 0 σ) VPRE.cost := by
  obtain ⟨hvi, h45⟩ := hP
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have hW := room_basic cx hRoom
  have hL : cx.L = (encList cx.I).length := rfl
  have ho := offN_succ_le_len cx.I w hw
  have hval : σ0 (σ0 47).toNat = szN cx.I w := by
    have : (σ0 47).toNat = cx.inB + offN cx.I w := by rw [hvi.h47]; omega
    rw [this, hvi.sb.hin _ (by omega)]
    exact encList_size cx.I w hw
  apply SHT.of_wp (by simp [VPRE, St.dok, Ex.depth]) _ le_rfl
  intro σ hσ; subst σ
  simp only [VPRE, wp, Ex.ok, Ex.eval, hval]
  refine ⟨by norm_num, ⟨by norm_num, by rw [hvi.h47]; omega⟩, by norm_num, by norm_num, ?_⟩
  set σ' := Function.update (Function.update σ0 48 (szN cx.I w : ℤ)) 49
    (Function.update σ0 48 (szN cx.I w : ℤ) 78) with hσ'
  have e : ∀ a, a ≠ 48 → a ≠ 49 → σ' a = σ0 a := fun a h1 h2 => by
    rw [hσ', Function.update_of_ne h2, Function.update_of_ne h1]
  have h49 : σ' 49 = σ0 78 := by
    rw [hσ', Function.update_self, Function.update_of_ne (by norm_num)]
  have ef : fOf cx σ' = fOf cx σ0 := funext fun u => fOf_congr _ _ _ u (e _ (by omega) (by omega))
  obtain ⟨NB, hNB, hNB1, hz⟩ := hvi.sb.hNB
  obtain ⟨TD, m, h77, hTD, h43, hm⟩ := hvi.hTD
  have hci : CI cx w 0 σ' := by
    refine ⟨SB.transfer hvi.sb (fun a ha => e a (by omega) (by omega)) ⟨NB, by rw [e 43 (by omega) (by omega)]; exact hNB, hNB1, fun a ha => by rw [e a (by omega) (by omega)]; exact hz a ha⟩,
      hw, Nat.zero_le _, by rw [e 45 (by omega) (by omega)]; exact h45,
      by rw [e 47 (by omega) (by omega)]; exact hvi.h47, ?_, by rw [e 78 (by omega) (by omega)]; exact hvi.hfail,
      by rw [h49]; exact hvi.hfail, fun h => by rw [h49]; rw [e 78 (by omega) (by omega)] at h; exact h,
      ⟨TD, m, by rw [e 77 (by omega) (by omega)]; exact h77, by omega, by rw [e 43 (by omega) (by omega)]; exact h43,
        hm⟩, ?_⟩
    · rw [hσ', Function.update_of_ne (by norm_num), Function.update_self]
    · intro h78
      rw [e 78 (by omega) (by omega)] at h78
      obtain ⟨h1, CUR, h44, hcur, hJ, ⟨NB', h43', hc⟩, hsep⟩ := hvi.hJ h78
      refine ⟨fun u hu => by rw [e _ (by omega) (by omega), ef]; exact h1 u hu,
        fun h => absurd (h49 ▸ h) (by rw [h78]; norm_num), CUR, by rw [e 44 (by omega) (by omega)]; exact h44,
        hcur, ?_⟩
      rw [if_pos (by rw [h49, h78]), ef]
      exact ⟨fun j hj => by rw [e _ (by omega) (by omega)]; exact hJ j hj,
        ⟨NB', by rw [e 43 (by omega) (by omega)]; exact h43', hc⟩, hsep⟩
  refine ⟨hci, ?_⟩
  unfold hV hC
  rw [e 77 (by omega) (by omega)]
  gcongr
  split_ifs with hg hc <;> try norm_num
  exfalso; apply hc
  obtain ⟨h78, hLN, hcol⟩ := hg
  refine ⟨by rw [e 78 (by omega) (by omega)]; exact h78, fun u hu => by rw [ef]; exact hLN u hu, ?_⟩
  rw [if_pos (by rw [h49, h78]), ef]
  refine ⟨hcol, ?_⟩
  obtain ⟨c, hc1, hc2⟩ := colorable_rInst (fixI cx.I w (fOf cx σ0)) w (by rw [fixI_n]; exact hw) hcol
  rw [LN_fixI, if_neg (by omega)] at hc1
  obtain ⟨j, hj, hjc⟩ := colN_surj cx.I w c hc1
  refine ⟨j, Nat.zero_le _, hj, ?_⟩
  rw [hjc, ← rInst_fixI]; exact hc2

theorem vpost_st (cx : Ctx) (δ : ℝ) (w : ℕ) (hw : w < cx.I.n) (hRoom : Room cx) (σ1 : ℕ → ℤ)
    (hP : CI cx w (szN cx.I w) σ1 ∧ σ1 46 = szN cx.I w) :
    SHT cx.W VPOST (· = σ1)
      (fun σ => (VI cx (w + 1) σ ∧ σ 45 = w) ∧ hC cx δ w (szN cx.I w) σ1 ≤ hV cx δ (w + 1) σ)
      VPOST.cost := by
  obtain ⟨hci, -⟩ := hP
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have hW := room_basic cx hRoom
  have hL : cx.L = (encList cx.I).length := rfl
  have ho := offN_succ_le_len cx.I w hw
  have hW0 : cx.W ≠ 0 := by rintro h; rw [h] at hW; simp at hW
  have hadr : σ1 47 + 1 + σ1 48 = ((cx.inB + offN cx.I (w + 1) : ℕ) : ℤ) := by
    rw [hci.h47, hci.h48, offN_succ]; push_cast; ring
  have hadr1 : (σ1 47 + 1).natAbs < 2 ^ cx.W := by
    rw [hci.h47, show (cx.inB : ℤ) + (offN cx.I w : ℤ) + 1 = ((cx.inB + offN cx.I w + 1 : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_natCast]; omega
  have hadr2 : (σ1 47 + 1 + σ1 48).natAbs < 2 ^ cx.W := by
    rw [hadr, Int.natAbs_natCast, offN_succ]; omega
  obtain ⟨NB, hNB, hNB1, hz⟩ := hci.sb.hNB
  obtain ⟨TD, m, h77, hTD, h43, hm⟩ := hci.hTD
  have hTD' : TD ≤ sumS cx.I (w + 1) := by rw [sumS_succ]; omega
  apply SHT.of_wp (by simp [VPOST, St.dok, Ex.depth]) _ le_rfl
  intro σ hσ; subst σ
  simp only [VPOST, wp, Ex.ok, Ex.eval]
  refine ⟨by norm_num, by simp [hW0], fun hle => ?_, fun hle => ?_⟩
  ·
    have h49 : σ1 49 = 0 := by rcases hci.hacc with h | h <;> omega
    rw [Function.update_of_ne (show (47 : ℕ) ≠ 78 by norm_num),
      Function.update_of_ne (show (48 : ℕ) ≠ 78 by norm_num)]
    refine ⟨by norm_num, by simp [hW0], by norm_num, ⟨⟨by norm_num, by simp [hW0], hadr1⟩, by norm_num,
      hadr2⟩, ?_⟩
    rw [hadr]
    set σ' := Function.update (Function.update σ1 78 1) 47 ((cx.inB + offN cx.I (w + 1) : ℕ) : ℤ) with hσ'
    have e : ∀ a, a ≠ 47 → a ≠ 78 → σ' a = σ1 a := fun a h1 h2 => by
      rw [hσ', Function.update_of_ne h1, Function.update_of_ne h2]
    have h78 : σ' 78 = 1 := by rw [hσ', Function.update_of_ne (by norm_num), Function.update_self]
    refine ⟨⟨⟨SB.transfer hci.sb (fun a ha => e a (by omega) (by omega)) ⟨NB, by rw [e 43 (by omega) (by omega)]; exact hNB, hNB1, fun a ha => by rw [e a (by omega) (by omega)]; exact hz a ha⟩,
      by omega, by rw [hσ', Function.update_self]; push_cast; ring, Or.inr h78,
      ⟨TD, m, by rw [e 77 (by omega) (by omega)]; exact h77, hTD', by rw [e 43 (by omega) (by omega)]; exact h43,
        hm⟩, fun h => absurd (h78 ▸ h) (by norm_num)⟩, by rw [e 45 (by omega) (by omega)]; exact hci.h45⟩, ?_⟩
    unfold hC hV
    rw [e 77 (by omega) (by omega)]
    gcongr
    split_ifs with hg <;> try norm_num
    obtain ⟨-, -, hg3⟩ := hg
    rw [if_pos h49] at hg3
    obtain ⟨-, j, hj1, hj2, -⟩ := hg3
    omega
  ·
    have h49 : σ1 49 = 1 := by rcases hci.hacc with h | h <;> omega
    refine ⟨by norm_num, ⟨⟨by norm_num, by simp [hW0], hadr1⟩, by norm_num, hadr2⟩, ?_⟩
    rw [hadr]
    set σ' := Function.update σ1 47 ((cx.inB + offN cx.I (w + 1) : ℕ) : ℤ) with hσ'
    have e : ∀ a, a ≠ 47 → σ' a = σ1 a := fun a h1 => by rw [hσ', Function.update_of_ne h1]
    have ef : fOf cx σ' = fOf cx σ1 := funext fun u => fOf_congr _ _ _ u (e _ (by omega))
    refine ⟨⟨⟨SB.transfer hci.sb (fun a ha => e a (by omega)) ⟨NB, by rw [e 43 (by omega)]; exact hNB, hNB1,
      fun a ha => by rw [e a (by omega)]; exact hz a ha⟩,
      by omega, by rw [hσ', Function.update_self]; push_cast; ring, by rw [e 78 (by omega)]; exact hci.hfail,
      ⟨TD, m, by rw [e 77 (by omega)]; exact h77, hTD', by rw [e 43 (by omega)]; exact h43, hm⟩, ?_⟩,
      by rw [e 45 (by omega)]; exact hci.h45⟩, ?_⟩
    · intro h78
      rw [e 78 (by omega)] at h78
      obtain ⟨h1, h2, CUR, h44, hcur, hJ⟩ := hci.hJ h78
      obtain ⟨h2a, h2b⟩ := h2 h49
      rw [if_neg (by rw [h49]; norm_num)] at hJ
      obtain ⟨hJ1, ⟨NB', h43', hc⟩, hsep⟩ := hJ
      refine ⟨fun u hu => ?_, CUR, by rw [e 44 (by omega)]; exact h44, hcur, ?_⟩
      · rw [e _ (by omega), ef]
        rcases Nat.lt_or_ge u w with h | h
        · exact h1 u h
        · rw [show u = w by omega]; exact ⟨h2a, h2b⟩
      · rw [ef]
        exact ⟨fun j hj => by rw [e _ (by omega)]; exact hJ1 j hj, ⟨NB', by rw [e 43 (by omega)]; exact h43', hc⟩,
          hsep⟩
    · unfold hC hV
      rw [e 77 (by omega)]
      gcongr
      split_ifs with hg hc <;> try norm_num
      exfalso; apply hc
      obtain ⟨h78, hLN, hg3⟩ := hg
      rw [if_neg (by rw [h49]; norm_num)] at hg3
      obtain ⟨hv1, hv2⟩ := hg3
      refine ⟨by rw [e 78 (by omega)]; exact h78, fun u hu => ?_, by rw [ef]; exact hv2⟩
      rw [ef]
      rcases Nat.lt_or_ge u w with h | h
      · exact hLN u h
      · rw [show u = w by omega]; exact hv1

noncomputable def VBc (cx : Ctx) (Bi : ℕ) : ℕ :=
  VPRE.cost + (forCost cx.L (Ex.size (.v 48)) (1 + 1 + (CTEST cx Bi + 0 + 2)) + VPOST.cost)

theorem vbody_ht (cx : Ctx) (w : ℕ) (hw : w < cx.I.n) (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e)
    (hδ : (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R ≤ δ) (hO : OracleOK cx Bi e) (hRoom : Room cx) :
    PSHT cx.W (VBODY cx.P) (fun σ => VI cx w σ ∧ σ 45 = w) (fun σ => VI cx (w + 1) σ ∧ σ 45 = w)
      (hV cx δ (w + 1)) (hV cx δ w) (cx.L * (cx.R * Bi)) (VBc cx Bi) := by
  have hsz : szN cx.I w ≤ cx.L := by
    have := offN_succ_le_len cx.I w hw; show _ ≤ (encList cx.I).length; omega
  have h := PSHT.seq (PSHT.st (vpre_st cx δ w hw hRoom) (hC_inv16 _ _ _ _) (hV_inv16 _ _ _))
    (PSHT.seq (cloop_ht cx w hw Bi e δ he hδ hO hRoom)
      (PSHT.st (vpost_st cx δ w hw hRoom) (hV_inv16 _ _ _) (hC_inv16 _ _ _ _)))
  refine h.mono (fun _ h => h) (fun _ h => h) (hV_inv16 _ _ _) (hV_inv16 _ _ _) (hV_inv16 _ _ _)
    (hV_inv16 _ _ _) (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_ ?_
  · have := Nat.mul_le_mul_right (cx.R * Bi) hsz; simpa using this
  · have := forCost_mono (S := Ex.size (.v 48)) hsz (le_refl (1 + 1 + (CTEST cx Bi + 0 + 2)))
    unfold VBc; omega

theorem vloop_ht (cx : Ctx) (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e)
    (hδ : (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R ≤ δ) (hO : OracleOK cx Bi e) (hRoom : Room cx) :
    PSHT cx.W (VLOOP cx.P) (VI cx 0) (fun σ => VI cx cx.I.n σ ∧ σ 45 = cx.I.n)
      (hV cx δ cx.I.n) (hV cx δ 0) (cx.I.n * (cx.L * (cx.R * Bi)))
      (forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi)) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have hW := room_basic cx hRoom
  exact PSHT.forL (Inv := fun j => VI cx j) (g := fun j => hV cx δ j) cx.I.n
    (by norm_num) (by simp [Ex.depth]) (by omega) (fun σ h => h.upd 45 0 rfl)
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact h.sb.h40⟩)
    (fun j σ z h => h.upd 45 z rfl) (fun j => hV_inv16 _ _ _)
    (fun j σ z => hV_upd _ _ _ _ _ _ (by norm_num) (by norm_num))
    (fun j hj => vbody_ht cx j hj Bi e δ he hδ hO hRoom)

end KColoringFaster.ListBootstrap.L31


