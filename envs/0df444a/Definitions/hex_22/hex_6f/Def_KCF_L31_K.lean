-- Prove2me | Definitions.hex_22.hex_6f.Def_KCF_L31_K
-- name    : KCF_L31_K
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:49:48.708194+00:00
-- url     : https://prove2.me/theorems/226f1ee7-d90d-5427-96e6-203ec03f1197
-- title:
--   The search program of Lemma 3.1
-- statement:
--   The complete search program of Lemma 3.1: setup, initialisation, then the self-reduction with majority tests if $n\ge n_0$ and brute force otherwise, then output. Its specification: the probability of outputting a proper list coloring is at least $\mathbf 1[I\text{ colorable}]-\delta L$.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_7e.hex_6b.Def_KCF_L31_J

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def SRCH (d C CP n0 : ℕ) (P : Program) : PS :=
  .seq (.st (.seq (SETUP d C CP) INIT)) (.seq (.ite (.c n0) (.v 40) (VLOOP P) (.st BF)) (.st FIN))

theorem setup_init_ht (cx : Ctx) (d C : ℕ) (hC : 1 ≤ C) (hE : cx.E = C * (bitSize cx.x + 1) ^ d)
    (hWs : C * (bitSize cx.x + 1) ^ d + bitSize cx.x + CPof cx.P + 10 ≤ cx.W)
    (hRoom : Room cx) (hR4 : cx.R = 4 * cx.L) (σ0 : ℕ → ℤ) (hP : PreS cx.x σ0) :
    SHT cx.W (.seq (SETUP d C (CPof cx.P)) INIT) (· = σ0) (IP cx)
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hs := setup_ht (x := cx.x) (σ0 := σ0) (W := cx.W) d C (CPof cx.P) hP hL1 hC hWs
  refine SHT.seq (R := fun σ => PreS cx.x σ ∧ σ 42 = cx.ST) (hs.mono (fun _ h => h) ?_ le_rfl)
    (SHT.of_forall' fun σ h => init_ht cx σ hRoom hR4 h)
  rintro σ ⟨hfr, h42⟩
  have hLx : cx.x.length = cx.L := rfl
  have hiB : inBase cx.L = cx.inB := rfl
  unfold PreS at hP ⊢
  simp only [hLx, hiB] at hP ⊢
  obtain ⟨p16, p17, p18, pin, pz⟩ := hP
  refine ⟨⟨by rw [hfr 16 (by norm_num) (by norm_num)]; exact p16,
    by rw [hfr 17 (by norm_num) (by norm_num)]; exact p17,
    by rw [hfr 18 (by norm_num) (by norm_num)]; exact p18,
    fun j hj => by rw [hfr _ (by omega) (Or.inr (by omega))]; exact pin j hj,
    fun a ha => by rw [hfr _ (by omega) (Or.inr (by omega))]; exact pz a ha⟩, ?_⟩
  rw [h42]
  simp only [Ctx.ST, hE, hLx]

theorem search_ht (cx : Ctx) (d C n0 : ℕ) (hC : 1 ≤ C) (hn0 : 1 ≤ n0)
    (hE : cx.E = C * (bitSize cx.x + 1) ^ d)
    (hWs : C * (bitSize cx.x + 1) ^ d + bitSize cx.x + CPof cx.P + 10 ≤ cx.W)
    (hRoom : Room cx) (hR4 : cx.R = 4 * cx.L) (hn0W : n0 < 2 ^ cx.W)
    (Bi : ℕ) (e δ : ℝ) (he : 0 ≤ e) (hδ0 : 0 ≤ δ)
    (hδ : n0 ≤ cx.I.n → (1 / 2 : ℝ) ^ cx.R * (1 + 3 * e) ^ cx.R ≤ δ)
    (hO : n0 ≤ cx.I.n → OracleOK cx Bi e) (hB : cx.I.n < n0 → BRoom cx) :
    PSHT cx.W (SRCH d C (CPof cx.P) n0 cx.P) (PreS cx.x)
      (fun σ => ∃ out : List ℤ, out.length ≤ cx.L ∧ PostS cx.W out σ)
      (goodPot cx.W (IsColoringOutput cx.I))
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L)
      (0 + ((if n0 ≤ cx.I.n then cx.I.n * (cx.L * (cx.R * Bi)) else 0) + 0))
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost +
        ((Ex.size (.c n0) + Ex.size (.v 40) +
          ((if n0 ≤ cx.I.n then forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) else 0) +
            (if n0 ≤ cx.I.n then 0 else BFc cx) + 2)) + FIN.cost)) := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hLn : cx.I.n ≤ cx.L := by have := Nat.le_mul_self cx.I.n; omega
  have hs1 : PSHT cx.W (.st (.seq (SETUP d C (CPof cx.P)) INIT)) (PreS cx.x) (IP cx)
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L)
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L) 0
      (CSETUP cx.L (bitSize cx.x) d (C * (bitSize cx.x + 1) ^ d) + INIT.cost) :=
    PSHT.st (fun σ0 hP => (setup_init_ht cx d C hC hE hWs hRoom hR4 σ0 hP).mono (fun _ h => h)
      (fun σ h => ⟨h, le_rfl⟩) le_rfl) (Inv16.const _) (Inv16.const _)
  have hite : PSHT cx.W (.ite (.c n0) (.v 40) (VLOOP cx.P) (.st BF)) (IP cx)
      (fun σ => σ 18 = cx.OB ∧ σ 40 = cx.I.n) (gF cx)
      (fun _ => (if ListColorable cx.I then 1 else 0) - δ * cx.L)
      (if n0 ≤ cx.I.n then cx.I.n * (cx.L * (cx.R * Bi)) else 0)
      (Ex.size (.c n0) + Ex.size (.v 40) +
          ((if n0 ≤ cx.I.n then forCost cx.I.n (Ex.size (.v 40)) (VBc cx Bi) else 0) +
            (if n0 ≤ cx.I.n then 0 else BFc cx) + 2)) := by
    apply PSHT.ite (Inv16.const _) (by simp [Ex.depth]) (by simp [Ex.depth])
    · intro σ _
      simp only [Ex.ok]
      exact ⟨by simpa using hn0W, by norm_num⟩
    · by_cases hn : n0 ≤ cx.I.n
      · simp only [if_pos hn]
        refine (vloop_ht cx Bi e δ he (hδ hn) (hO hn) hRoom).mono (fun σ h => h.1.vi (by omega))
          (fun σ h => ⟨h.1.sb.h18, h.1.sb.h40⟩) (hV_inv16 _ _ _) (gF_inv16 cx) (hV_inv16 _ _ _)
          (Inv16.const _) (fun σ h => hV_le_gF cx δ hδ0 σ h.1) ?_ le_rfl le_rfl
        rintro σ ⟨hI, -⟩
        unfold hV GoodV
        rw [hI.h77, hI.h78, fixI_zero]
        simp
      · apply PSHT.of_forall
        rintro σ0 ⟨hI, hle⟩
        exfalso
        simp only [Ex.eval, hI.h40] at hle
        exact hn (by exact_mod_cast hle)
    · by_cases hn : n0 ≤ cx.I.n
      · apply PSHT.of_forall
        rintro σ0 ⟨hI, hle⟩
        exfalso
        simp only [Ex.eval, hI.h40] at hle
        exact hle (by exact_mod_cast hn)
      · simp only [if_neg hn]
        apply PSHT.st _ (gF_inv16 cx) (Inv16.const _)
        rintro σ0 ⟨hI, -⟩
        refine (bf_ht cx σ0 hI.bs (hB (by omega))).mono (fun _ h => h) ?_ le_rfl
        rintro σ ⟨hbs, -, h69, hcol⟩
        refine ⟨⟨hbs.h18, hbs.h40⟩, ?_⟩
        have hδL : 0 ≤ δ * cx.L := by positivity
        unfold gF
        by_cases hc : ListColorable cx.I
        · rw [if_pos hc, if_pos (h69 (hcol hc))]; linarith
        · rw [if_neg hc]; split_ifs <;> linarith
  exact PSHT.seq hs1 (PSHT.seq hite (fin_psht cx hRoom))

end KColoringFaster.ListBootstrap.L31


