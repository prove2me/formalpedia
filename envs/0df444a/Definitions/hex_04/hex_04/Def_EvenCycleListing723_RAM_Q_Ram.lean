-- Prove2me | Definitions.hex_04.hex_04.Def_EvenCycleListing723_RAM_Q_Ram
-- name    : EvenCycleListing723_RAM_Q_Ram
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T09:09:06.898395+00:00
-- url     : https://prove2.me/theorems/0404fb25-4b06-4ba2-8312-f4f2c81a0def
-- title:
--   The counted word-RAM listing theorem
-- statement:
--   Word widths $w\ge b\,\ell(n)$ fit the limits; combining the compiler correctness theorem, the accept patch and the copy loop gives an actual halting execution listing all $2k$-cycle copies within $C(1+n^2+t+W_k)\ell(n)^q$ steps.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_4b.hex_7d.Def_EvenCycleListing723_RAM_Q_Final
import Definitions.hex_fd.hex_92.Def_EvenCycleListing723_RAM_Q_Cost

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace ECL
open Light Light.Compiler EvenCycleListing723.Main M
open Classical

theorem ell_pos (n : ℕ) : 1 ≤ logarithmicSize n := by unfold logarithmicSize; omega

theorem ell_big (n : ℕ) : n + 2 ≤ 2 ^ (2 * logarithmicSize n) := by
  have h := Nat.lt_log2_self (n := max 2 n)
  have he : 2 ^ (2 * logarithmicSize n) = 2 ^ logarithmicSize n * 2 ^ logarithmicSize n := by
    rw [two_mul, pow_add]
  have hl : 2 ^ logarithmicSize n = 2 ^ ((max 2 n).log2 + 1) := by unfold logarithmicSize; ring_nf
  rw [he, hl]
  have h3 : 3 ≤ 2 ^ ((max 2 n).log2 + 1) := by omega
  nlinarith [le_max_right 2 n]

/-- Words of width `W ≥ b ℓ(n)` fit the limits. -/
theorem fits (kk : ℕ) (hk : 2 ≤ kk) : ∃ b, 0 < b ∧ ∀ n W, b * logarithmicSize n ≤ W →
    Fits W (limF kk n) (dispPos (prog kk) false) (stackCells (prog kk) (limF kk n)) := by
  set e := 2 * kk + 2
  set S0 := mainFrame + (frameSize (prog kk) + 1) * (sC kk + nDig kk + 12 + 1)
  set D := dispPos (prog kk) false
  set Ck := 2 ^ 14 * KB kk ^ 4 + 4 * S0 + 2 * D + 10
  refine ⟨Ck + 8 * e, by omega, fun n W hW => ?_⟩
  have hS : stackCells (prog kk) (limF kk n) = S0 := rfl
  set ℓ := logarithmicSize n
  have hℓ := ell_pos n
  have hP : (n + 2) ^ e ≤ 2 ^ (2 * ℓ * e) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left (ell_big n) e
  have hB : Bn kk n ≤ KB kk * 2 ^ (2 * ℓ * e) := Nat.mul_le_mul_left _ hP
  -- the key: anything ≤ Ck * 2^(8 e ℓ) is < 2^W
  have key : ∀ X : ℕ, X ≤ Ck * 2 ^ (8 * e * ℓ) → X < 2 ^ W := by
    intro X hX
    calc X ≤ Ck * 2 ^ (8 * e * ℓ) := hX
      _ < 2 ^ Ck * 2 ^ (8 * e * ℓ) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)
      _ = 2 ^ (Ck + 8 * e * ℓ) := (pow_add 2 Ck (8 * e * ℓ)).symm
      _ ≤ 2 ^ ((Ck + 8 * e) * ℓ) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
  have hpow1 : 1 ≤ 2 ^ (8 * e * ℓ) := Nat.one_le_two_pow
  have hB4 : Bn kk n ^ 4 ≤ KB kk ^ 4 * 2 ^ (8 * e * ℓ) := by
    calc Bn kk n ^ 4 ≤ (KB kk * 2 ^ (2 * ℓ * e)) ^ 4 := Nat.pow_le_pow_left hB 4
      _ = KB kk ^ 4 * 2 ^ (8 * e * ℓ) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hB3 : Bn kk n ^ 3 ≤ Bn kk n ^ 4 := by
    rcases Nat.eq_zero_or_pos (Bn kk n) with h | h
    · rw [h]; simp
    · exact Nat.pow_le_pow_right h (by norm_num)
  generalize 2 ^ (8 * e * ℓ) = p at hpow1 hB4 key
  have hCk : Ck = 2 ^ 14 * KB kk ^ 4 + 4 * S0 + 2 * D + 10 := rfl
  have hCp : 2 ^ 14 * KB kk ^ 4 * p + 4 * S0 * p + 2 * D * p + 10 * p = Ck * p := by rw [hCk]; ring
  have hS0p : S0 ≤ S0 * p := Nat.le_mul_of_pos_right _ hpow1
  have hDp : D ≤ D * p := Nat.le_mul_of_pos_right _ hpow1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key (2 * (2 * (4096 * Bn kk n ^ 4) + 2)) (by
      have : 2 * (2 * (4096 * Bn kk n ^ 4) + 2) ≤ 2 ^ 14 * (KB kk ^ 4 * p) + 4 * p := by omega
      rw [← hCp]; nlinarith)
    simp only [limF]; push_cast at this ⊢; exact_mod_cast this
  · have := key (2 * (4096 * Bn kk n ^ 3 + 1)) (by
      have : 2 * (4096 * Bn kk n ^ 3 + 1) ≤ 2 ^ 14 * (KB kk ^ 4 * p) + 4 * p := by omega
      rw [← hCp]; nlinarith)
    simp only [limF]; push_cast at this ⊢; exact_mod_cast this
  · have := key (2 * (2 * S0)) (by
      rw [← hCp]; have : 4 * S0 * p = 4 * (S0 * p) := by ring
      omega)
    rw [hS]; exact_mod_cast this
  · have := key (2 * D) (by
      rw [← hCp]; have : 2 * D * p = 2 * (D * p) := by ring
      omega)
    exact_mod_cast this

theorem listing_len {n kk : ℕ} {G : SimpleGraph (Fin n)} {L : List (List (Fin n))}
    (h : correctListing G kk L) : L.length = cycleCount G kk ∧ L.flatten.length = 2 * kk * L.length := by
  refine ⟨?_, ?_⟩
  · have := List.toFinset_card_of_nodup h.2.1
    rw [h.2.2, List.length_map] at this
    unfold cycleCount; omega
  · rw [List.length_flatten, List.map_congr_left (fun l hl => (h.1 l hl).1.1), List.map_const',
      List.sum_replicate, smul_eq_mul, mul_comm]

theorem ram_listing_main (kk : ℕ) (hk : 2 ≤ kk) :
    ∃ (P : EvenCycleListing723.Main.Program) (C b q : ℕ), 0 < C ∧ 0 < b ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (W : ℕ), requiredWidth b n ≤ W →
        ∃ t : ℕ, haltsListing P kk G W t ∧
          t ≤ softBudget C q n (n ^ 2 + cycleCount G kk + exploration G kk) := by
  obtain ⟨b, hb, hfit⟩ := fits kk hk
  obtain ⟨CC, qq, hcost⟩ := mainCost_le kk hk
  set D := dispPos (prog kk) false
  set Fz := frameSize (prog kk)
  refine ⟨finalProg (prog kk) 0, D + Fz + 31 + 2 * D * CC + 16 * kk, b, qq, by omega, hb, ?_⟩
  intro n G W hW
  set c := ctxOf kk hk n
  obtain ⟨σ', c', hex, hc', hpost⟩ := main_full kk hk n G
  obtain ⟨hret, L, hcorr, h0, h1, h2, hcnt, hflat, hNB⟩ := hpost
  have hB := (ctx_conds kk n hk)
  have hBge : (100 : ℤ) ≤ Bn kk n := by have := hB.2.2.1; nlinarith
  have hnB : (n : ℤ) ≤ Bn kk n := by have := hB.2.2.1; nlinarith
  have hword : (Bn kk n : ℤ) ≤ (limF kk n).word := c.small_word le_rfl |>.trans' le_rfl
  have hcellB : ((cell n 14 0 : ℕ) : ℤ) ≤ Bn kk n := by
    have := hB.2.2.1; simp only [cell]; push_cast; omega
  obtain ⟨t, ht, hrun⟩ := plumb_main (k := kk) (W := W) G (prog kk) 0 (limF kk n) σ' c' hex
    (hfit n W hW) (fun a => by
      have := graphInput_bound G a
      rw [abs_le]; simp only [memOf]; constructor <;> linarith)
    (by linarith) hret (cell n 14 0) (1 + L.flatten.length) 20 L (by unfold cell; omega)
    h0 h1 h2 rfl hcnt hflat hcorr (by
      have hs : (4096 * Bn kk n ^ 3 + 1 : ℕ) = (limF kk n).space := rfl
      rw [← hs]
      have hNB' : ((1 + L.flatten.length : ℕ) : ℤ) ≤ (Bn kk n : ℤ) := by push_cast; exact hNB
      have hN : 1 + L.flatten.length ≤ Bn kk n := by exact_mod_cast hNB'
      have hc : cell n 14 0 ≤ Bn kk n := by exact_mod_cast hcellB
      have hB100 : 100 ≤ Bn kk n := by exact_mod_cast hBge
      have : Bn kk n ≤ Bn kk n ^ 3 := by
        calc Bn kk n = Bn kk n ^ 1 := by ring
          _ ≤ Bn kk n ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
      nlinarith)
  refine ⟨t, hrun, ?_⟩
  -- the cost
  have hmc := hcost c G rfl
  obtain ⟨hLlen, hflen⟩ := listing_len hcorr
  have hck : (ctxOf kk hk n).kk = kk := rfl
  rw [hck] at hLlen hflen
  set M := 1 + n ^ 2 + cycleCount G kk + exploration G kk with hM
  set ℓ := logarithmicSize n
  have hℓ : 1 ≤ ℓ ^ qq := Nat.one_le_pow _ _ (ell_pos n)
  have hrs : ramSteps (prog kk) false c' = (D + Fz + 13) + 2 * D * c' := rfl
  have hc'' : c' ≤ CC * M * ℓ ^ qq := le_trans hc' hmc
  have hNM : 1 + L.flatten.length ≤ (2 * kk + 1) * M := by
    rw [hflen, hLlen]
    have h1 : cycleCount G kk ≤ M := by rw [hM]; omega
    have h2 : 2 * kk * cycleCount G kk ≤ 2 * kk * M := Nat.mul_le_mul_left _ h1
    have h3 : 1 ≤ M := by rw [hM]; omega
    exact (Nat.add_le_add h3 h2).trans (le_of_eq (by ring))
  have hMl : M ≤ M * ℓ ^ qq := Nat.le_mul_of_pos_right _ hℓ
  unfold softBudget
  rw [show 1 + (n ^ 2 + cycleCount G kk + exploration G kk) = M by rw [hM]; ring]
  have hM1 : 1 ≤ M := by rw [hM]; omega
  calc t ≤ ramSteps (prog kk) false c' + 8 * (1 + L.flatten.length) + 10 := ht
    _ ≤ (D + Fz + 13) + 2 * D * (CC * M * ℓ ^ qq) + 8 * ((2 * kk + 1) * M) + 10 := by
        rw [hrs]; gcongr
    _ ≤ (D + Fz + 31 + 2 * D * CC + 16 * kk) * M * ℓ ^ qq := by
        have e1 : (D + Fz + 23) ≤ (D + Fz + 23) * (M * ℓ ^ qq) :=
          Nat.le_mul_of_pos_right _ (by positivity)
        have e2 : 8 * ((2 * kk + 1) * M) ≤ (16 * kk + 8) * (M * ℓ ^ qq) := by
          rw [show 8 * ((2 * kk + 1) * M) = (16 * kk + 8) * M by ring]
          exact Nat.mul_le_mul_left _ hMl
        have eq : (D + Fz + 31 + 2 * D * CC + 16 * kk) * M * ℓ ^ qq =
            (D + Fz + 23) * (M * ℓ ^ qq) + 2 * D * (CC * M * ℓ ^ qq) + (16 * kk + 8) * (M * ℓ ^ qq) := by ring
        rw [eq]; omega

end ECL


