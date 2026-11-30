-- Prove2me | Definitions.hex_32.hex_22.Def_KCF_L31_G
-- name    : KCF_L31_G
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:04:42.08493+00:00
-- url     : https://prove2.me/theorems/322299b1-1eb3-5e89-8c17-1b937e1be04b
-- title:
--   Trying the colors of one vertex
-- statement:
--   The loop over the colors $c\in L(v)$ of one vertex, running the majority test for each color until one is accepted.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_d9.hex_f6.Def_KCF_L31_F

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

theorem CI.upd {cx : Ctx} {v k : ℕ} {σ : ℕ → ℤ} (h : CI cx v k σ) (x : ℕ) (z : ℤ)
    (hx : x = 46 ∨ x = 51) : CI cx v k (Function.update σ x z) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have e : ∀ a, a ≠ x → Function.update σ x z a = σ a := fun a ha => Function.update_of_ne ha _ _
  have ef : fOf cx (Function.update σ x z) = fOf cx σ :=
    funext fun u => fOf_congr _ _ _ u (e _ (by omega))
  obtain ⟨NB, hNB, hNB1, hz⟩ := h.sb.hNB
  refine ⟨SB.transfer h.sb (fun a ha => e a (by omega)) ⟨NB, by rw [e 43 (by omega)]; exact hNB, hNB1,
    fun a ha => by rw [e a (by omega)]; exact hz a ha⟩, h.hv, h.hk, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e 45 (by omega)]; exact h.h45
  · rw [e 47 (by omega)]; exact h.h47
  · rw [e 48 (by omega)]; exact h.h48
  · rw [e 78 (by omega)]; exact h.hfail
  · rw [e 49 (by omega)]; exact h.hacc
  · rw [e 78 (by omega), e 49 (by omega)]; exact h.hfa
  · obtain ⟨TD, m, h1, h2, h3, h4⟩ := h.hTD
    exact ⟨TD, m, by rw [e 77 (by omega)]; exact h1, h2, by rw [e 43 (by omega)]; exact h3, h4⟩
  · rw [e 78 (by omega), e 49 (by omega), ef]
    intro h78
    obtain ⟨h1, h2, CUR, h44, hcur, hJ, ⟨NB', h43, hc⟩, hsep⟩ := h.hJ h78
    refine ⟨fun u hu => by rw [e _ (by omega)]; exact h1 u hu,
      fun h49 => by rw [e _ (by omega)]; exact h2 h49, CUR, by rw [e 44 (by omega)]; exact h44, hcur,
      fun j hj => by rw [e _ (by omega)]; exact hJ j hj, ⟨NB', by rw [e 43 (by omega)]; exact h43, hc⟩, hsep⟩

theorem hC_upd (cx : Ctx) (δ : ℝ) (v k : ℕ) (σ : ℕ → ℤ) (x : ℕ) (z : ℤ) (hx : 16 ≤ x) (hx' : x < 77)
    (hx2 : x ≠ 49) : hC cx δ v k (Function.update σ x z) = hC cx δ v k σ := by
  obtain ⟨hOB80, -⟩ := OB_ge cx
  have e : ∀ a, a ≠ x → Function.update σ x z a = σ a := fun a ha => Function.update_of_ne ha _ _
  have ef : fOf cx (Function.update σ x z) = fOf cx σ :=
    funext fun u => fOf_congr _ _ _ u (e _ (by omega))
  unfold hC GoodC
  rw [ef, e 78 (by omega), e 49 hx2.symm, e 77 (by omega)]

theorem CI.skip {cx : Ctx} {v k : ℕ} {σ : ℕ → ℤ} (h : CI cx v k σ) (hk : k + 1 ≤ szN cx.I v)
    (h49 : σ 49 = 1) : CI cx v (k + 1) σ := by
  obtain ⟨TD, m, h1, h2, h3, h4⟩ := h.hTD
  exact { h with hk := hk, hTD := ⟨TD, m, h1, by omega, h3, h4⟩ }

theorem GoodC.skip {cx : Ctx} {v k : ℕ} {σ : ℕ → ℤ} (h : GoodC cx v k σ) (h49 : σ 49 = 1) :
    GoodC cx v (k + 1) σ := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [if_neg (by rw [h49]; norm_num)] at h3
  exact ⟨h1, h2, by rw [if_neg (by rw [h49]; norm_num)]; exact h3⟩

def CBODY (P : Program) : PS := PS.ite (.v 49) (.c 0) (TEST P) (.st .skip)

def CLOOP (P : Program) : PS := PS.forL 46 (.v 48) (CBODY P)

theorem cbody_ht (cx : Ctx) (v k : ℕ) (hk : k < szN cx.I v) (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e)
    (hδ : (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R ≤ δ) (hO : OracleOK cx Bi e) (hRoom : Room cx) :
    PSHT cx.W (CBODY cx.P) (fun σ => CI cx v k σ ∧ σ 46 = k)
      (fun σ => CI cx v (k + 1) σ ∧ σ 46 = k) (hC cx δ v (k + 1)) (hC cx δ v k)
      (0 + (cx.R * Bi + 0)) (1 + 1 + (CTEST cx Bi + 0 + 2)) := by
  have hW0 : cx.W ≠ 0 := by
    rintro h; unfold Room at hRoom; rw [h] at hRoom; simp at hRoom
  apply PSHT.ite (T1 := CTEST cx Bi) (T2 := 0) (hC_inv16 _ _ _ _) (by simp [Ex.depth]) (by simp [Ex.depth])
    (fun σ _ => ⟨by simp [Ex.ok], by simp [Ex.ok]⟩)
  · refine (test_ht cx v k hk Bi e δ he hδ hO hRoom).mono ?_ (fun _ h => h) (hC_inv16 _ _ _ _)
      (hC_inv16 _ _ _ _) (hC_inv16 _ _ _ _) (hC_inv16 _ _ _ _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      le_rfl le_rfl
    rintro σ ⟨⟨hci, h46⟩, hle⟩
    simp only [Ex.eval] at hle
    have h49 : σ 49 = 0 := by rcases hci.hacc with h | h <;> omega
    have h78 : σ 78 = 0 := by
      rcases hci.hfail with h | h
      · exact h
      · have := hci.hfa h; omega
    exact ⟨⟨hci, h46⟩, h49, h78⟩
  · refine (PSHT.st (Q := fun σ => CI cx v (k + 1) σ ∧ σ 46 = k) (T := 0) ?_ (hC_inv16 _ _ _ _)
      (hC_inv16 _ _ _ _)).mono (fun _ h => h) (fun _ h => h) (hC_inv16 _ _ _ _)
      (hC_inv16 _ _ _ _) (hC_inv16 _ _ _ _) (hC_inv16 _ _ _ _) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
      (by omega) le_rfl
    rintro σ0 ⟨⟨hci, h46⟩, hle⟩
    simp only [Ex.eval] at hle
    have h49 : σ0 49 = 1 := by rcases hci.hacc with h | h <;> omega
    refine (SHT.skip _).mono (fun σ h => h) ?_ le_rfl
    rintro σ rfl
    refine ⟨⟨hci.skip (by omega) h49, h46⟩, ?_⟩
    unfold hC
    by_cases hg : GoodC cx v k σ
    · rw [if_pos hg, if_pos (hg.skip h49)]
    · rw [if_neg hg]; split_ifs <;> linarith

theorem cloop_ht (cx : Ctx) (v : ℕ) (hv : v < cx.I.n) (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e)
    (hδ : (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R ≤ δ) (hO : OracleOK cx Bi e) (hRoom : Room cx) :
    PSHT cx.W (CLOOP cx.P) (CI cx v 0)
      (fun σ => CI cx v (szN cx.I v) σ ∧ σ 46 = szN cx.I v)
      (hC cx δ v (szN cx.I v)) (hC cx δ v 0) (szN cx.I v * (0 + (cx.R * Bi + 0)))
      (forCost (szN cx.I v) (Ex.size (.v 48)) (1 + 1 + (CTEST cx Bi + 0 + 2))) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hnL, hSTL⟩ := OB_ge cx
  have hsz : szN cx.I v + 2 < 2 ^ cx.W := by
    have := offN_succ_le_len cx.I v hv
    unfold Room at hRoom; have := Nat.one_le_two_pow (n := cx.E)
    show _ < 2 ^ cx.W; have hL : cx.L = (encList cx.I).length := rfl; omega
  exact PSHT.forL (Inv := fun j => CI cx v j) (g := fun j => hC cx δ v j) (szN cx.I v)
    (by norm_num) (by simp [Ex.depth]) hsz (fun σ h => h.upd 46 0 (Or.inl rfl))
    (fun j σ _ h => ⟨by simp [Ex.ok], by simp only [Ex.eval]; exact h.h48⟩)
    (fun j σ z h => h.upd 46 z (Or.inl rfl)) (fun j => hC_inv16 _ _ _ _)
    (fun j σ z => hC_upd _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (fun j hj => cbody_ht cx v j hj Bi e δ he hδ hO hRoom)

end KColoringFaster.ListBootstrap.L31


