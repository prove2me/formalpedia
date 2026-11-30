-- Prove2me | Definitions.hex_28.hex_4c.Def_KCF_L31_M
-- name    : KCF_L31_M
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:58:50.842699+00:00
-- url     : https://prove2.me/theorems/284c63ab-bb4a-5789-a56f-61defd5664d6
-- title:
--   Word size and oracle guarantees for Lemma 3.1
-- statement:
--   The word size of the search program and the memory bounds it implies; the bound $\delta L\le e^{-n}$ for $\delta=(1/2)^{4L}(1+3e)^{4L}$ with $e\le 1/16$; and the guarantees of the decision algorithm on every instance $\mathrm{fix}(I,w,f)$, which belongs to the domain because the domain is closed under restriction to a singleton list.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM model of Section 3.2; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, Section 3.2 (Lemma 3.1, decision-to-search for List Coloring), p. 8

import Mathlib
import Definitions.hex_28.hex_b1.Def_KCF_L31_L

open Classical

namespace KColoringFaster.ListBootstrap.L31
open CongruencyTU KColoringFaster.RAM KColoringFaster.ListBootstrap.Enc

def WOf (E b CP n0 : ℕ) : ℕ := E + 3 * (b + CP + 1) + 30 + (b + 8) * 2 ^ 55 + n0 * (b + 1)

theorem room_of_W (cx : Ctx) (n0 : ℕ) (hR4 : cx.R = 4 * cx.L)
    (hW : cx.W = WOf cx.E (bitSize cx.x) (CPof cx.P) n0) :
    Room cx ∧ (cx.I.n < n0 → BRoom cx) ∧ n0 < 2 ^ cx.W ∧
      growL proPre (2 ^ (bitSize cx.x + 8)) < 2 ^ cx.W ∧ bitSize cx.x ≤ cx.W := by
  obtain ⟨hOB80, hinB, hOB, hNB0, hL1, hL, hnn, hx⟩ := ctx_basic cx
  have hLb : cx.L ≤ bitSize cx.x := length_le_bitSize cx.x
  obtain ⟨b, hb⟩ : ∃ b, b = bitSize cx.x := ⟨_, rfl⟩
  rw [← hb] at hLb hW ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = b + CPof cx.P + 1 := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ cx.E := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = 2 ^ U := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 2 ^ (n0 * (b + 1)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = 2 ^ ((b + 8) * 2 ^ 55) := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hV1 : 1 ≤ V := hV ▸ Nat.one_le_two_pow
  have hZ1 : 1 ≤ Z := hZ ▸ Nat.one_le_two_pow
  have hG1 : 1 ≤ G := hG ▸ Nat.one_le_two_pow
  have hUV : U < V := hV ▸ Nat.lt_two_pow_self
  have h2W : 2 ^ cx.W = A * V * V * V * (2 ^ 30 * G * Z) := by
    rw [hW, hA, hV, hG, hZ, WOf, ← hU]
    rw [show cx.E + 3 * U + 30 + (b + 8) * 2 ^ 55 + n0 * (b + 1) =
      cx.E + U + U + U + (30 + (b + 8) * 2 ^ 55 + n0 * (b + 1)) by ring]
    simp only [pow_add]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = A * V * V * V := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = G * Z := ⟨_, rfl⟩
  have hH1 : 1 ≤ H := hH ▸ Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hAV : A ≤ A * V := Nat.le_mul_of_pos_right _ hV1
  have hVA : V ≤ A * V := Nat.le_mul_of_pos_left _ hA1
  have hQ1 : A * V ≤ Q := by
    rw [hQ]; calc A * V ≤ A * V * V := Nat.le_mul_of_pos_right _ hV1
      _ ≤ A * V * V * V := Nat.le_mul_of_pos_right _ hV1
  have hQH : Q ≤ Q * H := Nat.le_mul_of_pos_right _ hH1
  have h2W' : 2 ^ cx.W = 2 ^ 30 * (Q * H) := by rw [h2W, hQ, hH]; ring
  have hST : cx.ST = A + cx.L + CPof cx.P + 1 := by rw [hA]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Room
    rw [← hA]
    have h1 : (cx.L + 1) * (cx.R + 1) * cx.ST ≤ V * (4 * V) * (2 * (A * V)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    have e : V * (4 * V) * (2 * (A * V)) = 8 * Q := by rw [hQ]; ring
    omega
  · intro hlt
    unfold BRoom
    have hLn : cx.L ^ cx.I.n ≤ Z := by
      rw [hZ]
      calc cx.L ^ cx.I.n ≤ (2 ^ b) ^ cx.I.n :=
            Nat.pow_le_pow_left ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) hLb)) _
        _ = 2 ^ (b * cx.I.n) := by rw [← pow_mul]
        _ ≤ 2 ^ (n0 * (b + 1)) := Nat.pow_le_pow_right (by norm_num) (by
            calc b * cx.I.n ≤ b * n0 := Nat.mul_le_mul_left _ hlt.le
              _ ≤ n0 * (b + 1) := by rw [mul_add, mul_one, mul_comm]; omega)
    have hZH : Z ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_left _ hG1
    have hVQ : V ≤ Q := hVA.trans hQ1
    have : Z ≤ Q * H := hZH.trans (Nat.le_mul_of_pos_left _ (by omega))
    omega
  · have : n0 < 2 ^ (n0 * (b + 1)) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_right _ (by omega)))
    have hZH : Z ≤ H := by rw [hH]; exact Nat.le_mul_of_pos_left _ hG1
    have : H ≤ Q * H := Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have h := growL_le_pow proPre (2 ^ (b + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at h
    refine lt_of_le_of_lt h (Nat.pow_lt_pow_right (by norm_num) ?_)
    rw [hW, WOf]; omega
  · rw [hW, WOf]; omega

theorem delta_bound (L n : ℕ) (hn : n ≤ L) (e : ℝ) (he0 : 0 ≤ e) (he : e ≤ 1 / 16) :
    (1 / 2 : ℝ) ^ (4 * L) * (1 + 3 * e) ^ (4 * L) * L ≤ Real.exp (-(1 * (n : ℝ))) := by
  have h1 : (1 / 2 : ℝ) ^ (4 * L) * (1 + 3 * e) ^ (4 * L) ≤ (1 / 8 : ℝ) ^ L := by
    rw [← mul_pow]
    calc (1 / 2 * (1 + 3 * e)) ^ (4 * L) ≤ (19 / 32 : ℝ) ^ (4 * L) :=
          pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = ((19 / 32 : ℝ) ^ 4) ^ L := by rw [pow_mul]
      _ ≤ (1 / 8 : ℝ) ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h2 : (1 / 8 : ℝ) ^ L * L ≤ (1 / 4 : ℝ) ^ L := by
    have hL : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast Nat.lt_two_pow_self.le
    calc (1 / 8 : ℝ) ^ L * L ≤ (1 / 8 : ℝ) ^ L * 2 ^ L :=
          mul_le_mul_of_nonneg_left hL (by positivity)
      _ = (1 / 4 : ℝ) ^ L := by rw [← mul_pow]; norm_num
  have h3 : (1 / 4 : ℝ) ^ L ≤ Real.exp (-(L : ℝ)) := by
    have e1 : Real.exp (-(L : ℝ)) = Real.exp (-1) ^ L := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [e1]
    apply pow_le_pow_left₀ (by norm_num)
    rw [Real.exp_neg, one_div]
    apply inv_anti₀ (Real.exp_pos 1)
    have := Real.exp_one_lt_d9
    linarith
  have h4 : Real.exp (-(L : ℝ)) ≤ Real.exp (-(1 * (n : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) ≤ L := by exact_mod_cast hn
    linarith
  calc (1 / 2 : ℝ) ^ (4 * L) * (1 + 3 * e) ^ (4 * L) * L ≤ (1 / 8 : ℝ) ^ L * L :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ _ := h2.trans (h3.trans h4)

theorem dom_fixI (Dom : ListInstance → Prop)
    (hDom : ∀ I, Dom I → ∀ v, ∀ c ∈ I.L v, Dom (restrictAt I v c)) (I : ListInstance) (hI : Dom I)
    (f : ℕ → ℕ) : ∀ w, w ≤ I.n → (∀ u < w, f u ∈ LN I u) → Dom (fixI I w f)
  | 0, _, _ => by rw [fixI_zero]; exact hI
  | w + 1, hw, hf => by
    have ih := dom_fixI Dom hDom I hI f w (by omega) (fun u hu => hf u (by omega))
    rw [fixI_succ]
    have hwn : w < (fixI I w f).n := by rw [fixI_n]; omega
    have e := rInst_eq_restrictAt (fixI I w f) ⟨w, hwn⟩ (f w)
    simp only at e
    rw [e]
    apply hDom _ ih
    have h := hf w (by omega)
    unfold LN at h
    rw [dif_pos (by omega)] at h
    simpa [fixI] using h

theorem budget_mono (p : Polynomial ℕ) (x y : List ℤ) (T : ℝ) (hT : 0 ≤ T)
    (h : bitSize y ≤ bitSize x) : budget p y T ≤ budget p x T := by
  unfold budget
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_right _ hT
  exact_mod_cast peval_mono p h

theorem oracle_ok (Dom : ListInstance → Prop)
    (hDom : ∀ I, Dom I → ∀ v, ∀ c ∈ I.L v, Dom (restrictAt I v c)) (T : ℕ → ℝ) (hT : ∀ n, 1 ≤ T n)
    (c : ℝ) (P : Program) (p q : Polynomial ℕ)
    (hP : RandDecidesBy P p q encList ListInstance.n Dom ListColorable (fun I => T I.n)
      (expErr c) (expErr c))
    (cx : Ctx) (hI : Dom cx.I) (hcP : cx.P = P) (hcq : cx.q = q)
    (hqE : q.eval 1 * (bitSize cx.x + 1) ^ q.natDegree ≤ cx.E) :
    OracleOK cx (budget p (encList cx.I) (T cx.I.n)) (expErr c cx.I.n) := by
  intro w f hw hf
  have hD := dom_fixI Dom hDom cx.I hI f w hw hf
  obtain ⟨hR, hY, hN⟩ := hP _ hD
  have hle := fixI_le cx.I f w (fun u hu _ => hf u hu)
  refine ⟨budget p (encList (fixI cx.I w f)) (T cx.I.n), ?_, ?_, ?_, ?_, ?_⟩
  · exact budget_mono p _ _ _ (by linarith [hT cx.I.n]) hle.2
  · rw [hcP, hcq]; exact hR
  · intro h; rw [hcP]; exact hY h
  · intro h; rw [hcP]; exact hN h
  · rw [hcq]
    calc q.eval (bitSize (encList (fixI cx.I w f))) ≤ q.eval (bitSize cx.x) := peval_mono q hle.2
      _ ≤ q.eval 1 * (bitSize cx.x + 1) ^ q.natDegree := eval_le_one_mul q _
      _ ≤ cx.E := hqE

end KColoringFaster.ListBootstrap.L31


