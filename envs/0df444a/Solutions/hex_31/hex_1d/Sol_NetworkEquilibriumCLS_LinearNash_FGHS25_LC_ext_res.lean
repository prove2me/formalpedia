-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.LC.ext_res
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:20.185656+00:00
-- url     : https://prove2.me/submissions/e565803a-04f6-4082-a35c-f2e7363cb333

import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
set_option autoImplicit false

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem tlStep_length (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) :
    (tlStep π vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [tlStep]
  | cons g gs ih => simp [tlStep, ih]; omega

theorem tlStep_prefix (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) (i : ℕ) (hi : i < vals.length) :
    (tlStep π vals gs).getD i 0 = vals.getD i 0 := by
  induction gs generalizing vals with
  | nil => simp [tlStep]
  | cons g gs ih =>
    simp only [tlStep]
    rw [ih _ (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem tlStep_gate (π : ℕ → ℝ) (vals : List ℝ) (gs : List TLGate) (k : ℕ) (hk : k < gs.length)
    (hl : gs[k].l < vals.length + k) (hr : gs[k].r < vals.length + k) :
    (tlStep π vals gs).getD (vals.length + k) 0 =
      clip (gs[k].a * (tlStep π vals gs).getD gs[k].l 0 + gs[k].b * (tlStep π vals gs).getD gs[k].r 0 +
        gs[k].c + π (vals.length + k - 2)) := by
  induction gs generalizing vals k with
  | nil => simp at hk
  | cons g gs ih =>
    cases k with
    | zero =>
      simp only [tlStep]
      simp only [List.getElem_cons_zero, Nat.add_zero] at hl hr ⊢
      rw [tlStep_prefix _ _ _ _ (by simp), tlStep_prefix _ _ _ _ (by simp; omega),
        tlStep_prefix _ _ _ _ (by simp; omega)]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hl, List.getElem?_append_left hr]
    | succ k =>
      simp only [tlStep]
      simp only [List.getElem_cons_succ, List.length_cons] at hl hr hk ⊢
      have := ih (vals ++ [clip (g.a * vals.getD g.l 0 + g.b * vals.getD g.r 0 + g.c + π (vals.length - 2))])
        k (by omega) (by simp; omega) (by simp; omega)
      simp only [List.length_append, List.length_singleton] at this
      rw [show vals.length + (k + 1) = vals.length + 1 + k by omega]
      rw [this]

theorem tv_gate (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) (k : ℕ) (hk : k < gates.length)
    (hl : gates[k].l < k + 2) (hr : gates[k].r < k + 2) :
    tv gates π y (k + 2) = clip (gates[k].a * tv gates π y gates[k].l + gates[k].b * tv gates π y gates[k].r +
      gates[k].c + π k) := by
  have := tlStep_gate π [y 0, y 1] gates k hk (by simpa [Nat.add_comm] using hl) (by simpa [Nat.add_comm] using hr)
  simp only [List.length_cons, List.length_nil] at this
  unfold tv
  rw [show k + 2 = 0 + 1 + 1 + k by omega, this]
  simp only [show 0 + 1 + 1 + k - 2 = k by omega]

theorem tv_zero (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) : tv gates π y 0 = y 0 := by
  unfold tv; rw [tlStep_prefix _ _ _ _ (by simp)]; simp

theorem tv_one (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) : tv gates π y 1 = y 1 := by
  unfold tv; rw [tlStep_prefix _ _ _ _ (by simp)]; simp

theorem tlOutput_eq (gates : List TLGate) (π : ℕ → ℝ) (y : Fin 2 → ℝ) :
    tlOutput gates π y = tv gates π y (gates.length + 1) := rfl

theorem clip_of (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) : clip r = r := by
  unfold clip; rw [min_eq_right h1, max_eq_right h0]

theorem clip_lo (r : ℝ) (h : r ≤ 0) : clip r = 0 := by
  unfold clip; apply max_eq_left; exact le_trans (min_le_right _ _) h

theorem clip_hi (r : ℝ) (h : 1 ≤ r) : clip r = 1 := by
  unfold clip; rw [min_eq_left h]; norm_num

theorem clip_nonneg (r : ℝ) : 0 ≤ clip r := le_max_left _ _
theorem clip_le_one (r : ℝ) : clip r ≤ 1 := max_le (by norm_num) (min_le_left _ _)
theorem clip_le_max (r : ℝ) : clip r ≤ max 0 r := max_le_max le_rfl (min_le_right _ _)
theorem clip_mono {r s : ℝ} (h : r ≤ s) : clip r ≤ clip s :=
  max_le_max le_rfl (min_le_min le_rfl h)
theorem le_clip (r : ℝ) (h : r ≤ 1) : r ≤ clip r := by
  unfold clip; rw [min_eq_right h]; exact le_max_right _ _

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC
theorem clip_eq' {r s : ℝ} (h : r = s) (h0 : 0 ≤ s) (h1 : s ≤ 1) : clip r = s := by
  rw [h]; exact clip_of s h0 h1
end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

open NetworkEquilibriumCLS.LinearNash

theorem XL_ge (n : ℕ) (hn : 1 ≤ n) : 2 ≤ XL n := by unfold XL; omega

theorem extGate_valid (n i si cb o : ℕ) (hi : i < 2) (hcb : 2 ≤ cb) :
    (extGate n i si cb o).l < cb + o ∧ (extGate n i si cb o).r < cb + o := by
  unfold extGate
  by_cases h0 : o = 0
  · subst h0; simp [mkG]; omega
  by_cases h1 : o = 1
  · subst h1; simp [mkG]; omega
  simp only [h0, h1, if_false]
  have hd := Nat.div_add_mod (o - 2) 6
  rcases (by omega : (o - 2) % 6 = 0 ∨ (o - 2) % 6 = 1 ∨ (o - 2) % 6 = 2 ∨ (o - 2) % 6 = 3 ∨
      (o - 2) % 6 = 4 ∨ (o - 2) % 6 = 5) with h | h | h | h | h | h <;>
    simp [h, mkG] <;> omega

theorem wireGate_valid (n s0 s1 base w : ℕ) (hb : 2 ≤ base) :
    (wireGate n s0 s1 base w).l < base + 2 * XL n + 1 + w ∧
    (wireGate n s0 s1 base w).r < base + 2 * XL n + 1 + w := by
  unfold wireGate XL
  split_ifs <;> simp [mkG] <;> omega

theorem boolGate_valid (wb k : ℕ) (g : ConstrSOSP.Gate) (hg : match g with
    | .andG i j => i < k ∧ j < k
    | .orG i j => i < k ∧ j < k
    | .notG i => i < k) :
    (boolGate wb g).l < wb + k ∧ (boolGate wb g).r < wb + k := by
  cases g <;> simp_all [boolGate, mkG]

theorem dataGate_valid (n m i wb rv db : ℕ) (B : ConstrSOSP.Circuit) (o : ℕ) (hrv : rv < db)
    (hwb : ∀ k, wb + B.outs.getD k 0 < db) (hdb : 2 ≤ db) :
    (dataGate n m i wb rv db B o).l < db + o ∧ (dataGate n m i wb rv db B o).r < db + o := by
  unfold dataGate
  by_cases h0 : o = 0
  · subst h0; simp [mkG]; omega
  by_cases h1 : o = 1
  · subst h1; simp [mkG]
  simp only [h0, h1, if_false]
  have hd := Nat.div_add_mod (o - 2) 3
  rcases (by omega : (o - 2) % 3 = 0 ∨ (o - 2) % 3 = 1 ∨ (o - 2) % 3 = 2) with h | h | h <;>
    simp [h, mkG]
  · have := hwb (((1 + 2 * i + (o - 2) / 3 % 2) * m + (o - 2) / 3 / 2))
    rw [List.getD_eq_getElem?_getD] at this; omega
  · have := hwb (((1 + 2 * i + (o - 2) / 3 % 2) * m + (o - 2) / 3 / 2))
    rw [List.getD_eq_getElem?_getD] at this; omega
  · omega

theorem outs_lt (B : ConstrSOSP.Circuit) (hB : B.WF) (k : ℕ) : B.outs.getD k 0 < B.n + B.gates.length ∨
    B.outs.getD k 0 = 0 := by
  rcases lt_or_ge k B.outs.length with h | h
  · left; rw [List.getD_eq_getElem _ _ h]; exact hB.2.2 _ (List.getElem_mem h)
  · right; rw [List.getD_eq_default _ _ h]

theorem pieceGate_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (base p : ℕ) (hp : p < m + 20)
    (hwb : ∀ k, base + W0 n + B.outs.getD k 0 < base + P0 n m B) (hX : 2 ≤ XL n) :
    (pieceGate n m Γ B base p).l < base + P0 n m B + p ∧
    (pieceGate n m Γ B base p).r < base + P0 n m B + p := by
  have hP0 : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hD0 : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hW0 : W0 n = 2 * XL n + 1 := rfl
  have hw := hwb (p - 1)
  rcases (by omega : p = 0 ∨ (1 ≤ p ∧ p ≤ m) ∨ p = m + 1 ∨ p = m + 2 ∨ p = m + 3 ∨ p = m + 4 ∨
    p = m + 5 ∨ p = m + 6 ∨ (m + 7 ≤ p ∧ p ≤ m + 10) ∨ p = m + 11 ∨ p = m + 12 ∨ p = m + 13 ∨
    p = m + 14 ∨ p = m + 15 ∨ p = m + 16 ∨ p = m + 17 ∨ p = m + 18 ∨ p = m + 19) with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [pieceGate, if_pos, if_neg, mkG] <;> omega

theorem slotGate_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (σ o : ℕ) (ho : o < SL n m B) :
    (slotGate n m Γ B σ o).l < 2 + σ * SL n m B + o ∧ (slotGate n m Γ B σ o).r < 2 + σ * SL n m B + o := by
  have hX := XL_ge n hn
  unfold slotGate
  simp only
  generalize hb : 2 + σ * SL n m B = b
  have hb2 : 2 ≤ b := by omega
  have hSL : SL n m B = P0 n m B + m + 20 := rfl
  have hP0 : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hD0 : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hW0 : W0 n = 2 * XL n + 1 := rfl
  have hwb : ∀ k, b + W0 n + B.outs.getD k 0 < b + D0 n B := by
    intro k; rcases outs_lt B hB k with h | h <;> omega
  by_cases hE : o < 2 * XL n
  · simp only [hE, if_true]
    have hdm : o / XL n * XL n + o % XL n = o := Nat.div_add_mod' o (XL n)
    have hlt : o / XL n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have := extGate_valid n (o / XL n) (if o / XL n = 0 then σ % 2 else σ / 2) (b + o / XL n * XL n)
      (o % XL n) hlt (by omega)
    omega
  simp only [hE, if_false]
  by_cases hB0 : o = 2 * XL n
  · simp only [hB0, if_true, mkG]; omega
  simp only [hB0, if_false]
  by_cases hw : o < W0 n + B.n
  · simp only [hw, if_true]
    have := wireGate_valid n (σ % 2) (σ / 2) b (o - W0 n) hb2
    omega
  simp only [hw, if_false]
  by_cases hg : o < D0 n B
  · simp only [hg, if_true]
    have hk : o - W0 n - B.n < B.gates.length := by omega
    rw [List.getD_eq_getElem _ _ hk]
    have hv := hB.1 _ hk
    have := boolGate_valid (b + W0 n) (B.n + (o - W0 n - B.n)) _ hv
    omega
  simp only [hg, if_false]
  by_cases hd : o < P0 n m B
  · simp only [hd, if_true]
    have hdm : (o - D0 n B) / (6 * m + 2) * (6 * m + 2) + (o - D0 n B) % (6 * m + 2) = o - D0 n B :=
      Nat.div_add_mod' _ _
    have hlt : (o - D0 n B) / (6 * m + 2) < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hi : (o - D0 n B) / (6 * m + 2) = 0 ∨ (o - D0 n B) / (6 * m + 2) = 1 :=
      Nat.le_one_iff_eq_zero_or_eq_one.mp (Nat.lt_succ_iff.mp hlt)
    have := dataGate_valid n m ((o - D0 n B) / (6 * m + 2)) (b + W0 n)
      (b + (o - D0 n B) / (6 * m + 2) * XL n + XL n - 1)
      (b + D0 n B + (o - D0 n B) / (6 * m + 2) * (6 * m + 2)) B ((o - D0 n B) % (6 * m + 2))
      (by rcases hi with h | h <;> simp only [h, zero_mul, one_mul, add_zero] <;> omega)
      (fun k => by have := hwb k; omega) (by omega)
    omega
  simp only [hd, if_false]
  have hp : o - P0 n m B < m + 20 := by omega
  have hwb' := hwb (o - P0 n m B - 1)
  have := pieceGate_valid n m Γ B b (o - P0 n m B) hp (fun k => by have := hwb k; omega) (by omega)
  omega

theorem finalGate_valid (L f : ℕ) (hL : 1 ≤ L) (hf : f < 6) :
    (finalGate L f).l < 2 + 4 * L + f ∧ (finalGate L f).r < 2 + 4 * L + f := by
  unfold finalGate
  have h1 : 1 * L ≤ 4 * L := by omega
  have h2 : 2 * L ≤ 4 * L := by omega
  have h3 : 3 * L ≤ 4 * L := by omega
  split_ifs <;> simp [mkG] <;> omega

theorem SL_pos (n m : ℕ) (B : ConstrSOSP.Circuit) : 1 ≤ SL n m B := by unfold SL; omega

theorem gateAt_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n) (k : ℕ)
    (hk : k < 4 * SL n m B + 6) :
    (gateAt n m Γ B k).l < k + 2 ∧ (gateAt n m Γ B k).r < k + 2 := by
  unfold gateAt
  have hL := SL_pos n m B
  split_ifs with h
  · have hdm : k / SL n m B * SL n m B + k % SL n m B = k := Nat.div_add_mod' _ _
    have := slotGate_valid n m Γ B hB hn hBn (k / SL n m B) (k % SL n m B) (Nat.mod_lt _ (by omega))
    have e : k / SL n m B * SL n m B = (k / SL n m B) * SL n m B := rfl
    constructor <;> nlinarith [this.1, this.2]
  · have := finalGate_valid (SL n m B) (k - 4 * SL n m B) hL (by omega)
    omega

theorem tlBuild_length (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) :
    (tlBuild n m Γ B).length = 4 * SL n m B + 6 := by simp [tlBuild]

theorem tlBuild_get (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (k : ℕ) (hk : k < (tlBuild n m Γ B).length) :
    (tlBuild n m Γ B)[k] = gateAt n m Γ B k := by simp [tlBuild]

theorem tlBuild_valid (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n) :
    TLValid (tlBuild n m Γ B) := by
  refine ⟨?_, fun k hk => ?_⟩
  · intro h; have := congrArg List.length h; rw [tlBuild_length] at this; simp at this
  · rw [tlBuild_get]; rw [tlBuild_length] at hk; exact gateAt_valid n m Γ B hB hn hBn k hk

end NetworkEquilibriumCLS.LinearNash.FGHS25.TLB

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem tv_slot (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (σ : ℕ) (hσ : σ < 4) (o : ℕ) (ho : o < SL n m B) :
    tv (tlBuild n m Γ B) π y (2 + σ * SL n m B + o) =
      clip ((slotGate n m Γ B σ o).a * tv (tlBuild n m Γ B) π y (slotGate n m Γ B σ o).l +
        (slotGate n m Γ B σ o).b * tv (tlBuild n m Γ B) π y (slotGate n m Γ B σ o).r +
        (slotGate n m Γ B σ o).c + π (σ * SL n m B + o)) := by
  have hL := SL_pos n m B
  have hk : σ * SL n m B + o < (tlBuild n m Γ B).length := by
    rw [tlBuild_length]; nlinarith
  have hv := (tlBuild_valid n m Γ B hB hn hBn).2 _ hk
  have := tv_gate (tlBuild n m Γ B) π y _ hk hv.1 hv.2
  rw [tlBuild_get] at this
  have hg : gateAt n m Γ B (σ * SL n m B + o) = slotGate n m Γ B σ o := by
    unfold gateAt
    rw [if_pos (by nlinarith)]
    congr 1
    · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt ho, zero_add]
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ho]
  rw [hg] at this
  rw [show 2 + σ * SL n m B + o = σ * SL n m B + o + 2 by ring, this]

theorem tv_final (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (f : ℕ) (hf : f < 6) :
    tv (tlBuild n m Γ B) π y (2 + 4 * SL n m B + f) =
      clip ((finalGate (SL n m B) f).a * tv (tlBuild n m Γ B) π y (finalGate (SL n m B) f).l +
        (finalGate (SL n m B) f).b * tv (tlBuild n m Γ B) π y (finalGate (SL n m B) f).r +
        (finalGate (SL n m B) f).c + π (4 * SL n m B + f)) := by
  have hk : 4 * SL n m B + f < (tlBuild n m Γ B).length := by rw [tlBuild_length]; omega
  have hv := (tlBuild_valid n m Γ B hB hn hBn).2 _ hk
  have := tv_gate (tlBuild n m Γ B) π y _ hk hv.1 hv.2
  rw [tlBuild_get] at this
  have hg : gateAt n m Γ B (4 * SL n m B + f) = finalGate (SL n m B) f := by
    unfold gateAt; rw [if_neg (by omega)]; congr 1; omega
  rw [hg] at this
  rw [show 2 + 4 * SL n m B + f = 4 * SL n m B + f + 2 by ring, this]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem gM_inv (n : ℕ) (Z : ℝ) (h0 : 0 ≤ Z) (h1 : Z ≤ 2 ^ (n - 1)) (j : ℕ) (hj : j ≤ n - 1) :
    0 ≤ Z - gM n Z j ∧ Z - gM n Z j ≤ 2 ^ (n - 1 - j) := by
  induction j with
  | zero => simp [gM]; exact ⟨h0, h1⟩
  | succ j ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    have hw : (2 : ℝ) ^ (n - 1 - j) = 2 * 2 ^ (n - 1 - (j + 1)) := by
      rw [← pow_succ']; congr 1; omega
    simp only [gM]
    split_ifs with h
    · push_cast; constructor <;> linarith
    · push_neg at h; constructor <;> linarith

theorem gM_succ (n : ℕ) (Z : ℝ) (j : ℕ) :
    gM n Z (j + 1) = gM n Z j + (if ((gM n Z j : ℕ) : ℝ) + 2 ^ (n - 1 - (j + 1)) ≤ Z then 1 else 0) *
      2 ^ (n - 1 - (j + 1)) := by
  simp only [gM]; split_ifs <;> simp

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem clip_ge_min (r : ℝ) (h : 0 ≤ r) : min 1 r ≤ clip r := by
  unfold clip; rw [max_eq_right (le_min (by norm_num) h)]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

section shapes
open FGHS25.TLB

theorem extGate_0 (n i si cb : ℕ) : extGate n i si cb 0 = mkG 0 0 0 0 (-1) := by simp [extGate]
theorem extGate_1 (n i si cb : ℕ) :
    extGate n i si cb 1 = mkG i i (NQ n / 2 ^ (n + 2)) 0 (1 / 4 + (1 - (si : ℚ)) / 2 ^ (n + 2)) := by
  simp [extGate]

theorem extGate_t (n i si cb j t : ℕ) (ht : t < 6) :
    extGate n i si cb (6 * j + 2 + t) =
      if t = 0 then mkG (cb + 6 * j + 1) (cb + 6 * j + 1) (KQ n) 0
        (-(KQ n * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1))))
      else if t = 1 then mkG (cb + 6 * j + 1) (cb + 6 * j + 1) (-KQ n) 0
        (KQ n * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1)) - 1)
      else if t = 2 then mkG (cb + 6 * j + 1) (cb + 6 * j + 1) (KQ n) 0
        (-(KQ n * (1 / 4 + 2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1))) - 2)
      else if t = 3 then mkG (cb + 6 * j + 3) (cb + 6 * j + 4) 1 1 0
      else if t = 4 then mkG (cb + 6 * j) (cb + 6 * j + 5) 2 (-1) (3 / 4)
      else mkG (cb + 6 * j + 1) (cb + 6 * j + 2) 1 (-(2 ^ (n - 1 - (j + 1)) / 2 ^ (n + 1))) 0 := by
  unfold extGate
  rw [if_neg (by omega), if_neg (by omega)]
  simp only [show (6 * j + 2 + t - 2) / 6 + 1 = j + 1 by omega, show (6 * j + 2 + t - 2) % 6 = t by omega,
    show cb + 6 * (j + 1) - 5 = cb + 6 * j + 1 by omega, show cb + 6 * (j + 1) - 3 = cb + 6 * j + 3 by omega,
    show cb + 6 * (j + 1) - 2 = cb + 6 * j + 4 by omega, show cb + 6 * (j + 1 - 1) = cb + 6 * j by omega,
    show cb + 6 * (j + 1) - 1 = cb + 6 * j + 5 by omega, show cb + 6 * (j + 1) - 4 = cb + 6 * j + 2 by omega]

end shapes

theorem tv_ext (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (y : Fin 2 → ℝ) (σ : ℕ) (hσ : σ < 4) (i : ℕ) (hi : i < 2) (cb : ℕ)
    (hcb : cb = 2 + σ * SL n m B + i * XL n) (r : ℕ) (hr : r < XL n) :
    tv (tlBuild n m Γ B) π y (cb + r) =
      clip ((extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).a *
          tv (tlBuild n m Γ B) π y (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).l +
        (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).b *
          tv (tlBuild n m Γ B) π y (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).r +
        (extGate n i (if i = 0 then σ % 2 else σ / 2) cb r).c + π (cb + r - 2)) := by
  have hX := XL_ge n hn
  have hSL : 2 * XL n < SL n m B := by unfold SL P0 D0 W0; omega
  have ho : i * XL n + r < SL n m B := by interval_cases i <;> omega
  have := tv_slot n m Γ B hB hn hBn π y σ hσ (i * XL n + r) ho
  have hs : slotGate n m Γ B σ (i * XL n + r) = extGate n i (if i = 0 then σ % 2 else σ / 2) cb r := by
    unfold slotGate
    have hd : (i * XL n + r) / XL n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]
    have hm : (i * XL n + r) % XL n = r := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
    rw [if_pos (by interval_cases i <;> omega)]
    simp only [hd, hm, hcb]
  rw [hs] at this
  rw [show cb + r - 2 = σ * SL n m B + (i * XL n + r) by omega,
    show cb + r = 2 + σ * SL n m B + (i * XL n + r) by omega, this]

theorem ext_hyp (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (σ : ℕ) (hσ : σ < 4) (i : Fin 2) :
    ExtHyp n i (((if (i : ℕ) = 0 then σ % 2 else σ / 2 : ℕ)) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v)
      (2 + σ * SL n m B + i * XL n) π := by
  have hX := XL_ge n hn
  have hXe : XL n = 6 * n - 4 := rfl
  set cb := 2 + σ * SL n m B + i * XL n with hcb
  have T := fun y r hr => tv_ext n m Γ B hB hn hBn π y σ hσ i i.2 cb hcb r hr
  have hc2 : 2 ≤ cb := by omega
  have hiv : ∀ y : Fin 2 → ℝ, tv (tlBuild n m Γ B) π y (i : ℕ) = y i := by
    intro y; fin_cases i
    · exact tv_zero _ _ _
    · exact tv_one _ _ _
  constructor
  · intro y; have := T y 0 (by omega); rw [Nat.add_zero] at this; rw [this, extGate_0]; simp [mkG]
  · intro y; have := T y 1 (by omega); rw [this, extGate_1]; simp only [mkG]
    rw [hiv]; congr 1; simp [NQ]; push_cast; ring_nf
    split_ifs <;> simp
  · intro y j hj
    have := T y (6 * j + 2 + 0) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, mkG] at this
    rw [show cb + 6 * j + 2 = cb + (6 * j + 2 + 0) by ring, this]; congr 1; simp [KQ]; push_cast
    rw [show cb + (6 * j + 2 + 0) - 2 = cb + 6 * j by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 1) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 3 = cb + (6 * j + 2 + 1) by ring, this]; congr 1; simp [KQ]; push_cast
    rw [show cb + (6 * j + 2 + 1) - 2 = cb + 6 * j + 1 by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 2) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 4 = cb + (6 * j + 2 + 2) by ring, this]; congr 1; simp [KQ]; push_cast
    rw [show cb + (6 * j + 2 + 2) - 2 = cb + 6 * j + 2 by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 3) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 5 = cb + (6 * j + 2 + 3) by ring, this]; congr 1; simp
    rw [show cb + (6 * j + 2 + 3) - 2 = cb + 6 * j + 3 by omega]
  · intro y j hj
    have := T y (6 * j + 2 + 4) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 6 = cb + (6 * j + 2 + 4) by ring, this]; congr 1; push_cast
    rw [show cb + (6 * j + 2 + 4) - 2 = cb + 6 * j + 4 by omega]; try ring
  · intro y j hj
    have := T y (6 * j + 2 + 5) (by omega)
    rw [extGate_t _ _ _ _ _ _ (by norm_num)] at this; simp only [if_pos, if_neg, mkG, OfNat.ofNat_ne_zero, one_ne_zero] at this
    rw [show cb + 6 * j + 7 = cb + (6 * j + 2 + 5) by ring, this]; congr 1; push_cast
    rw [show cb + (6 * j + 2 + 5) - 2 = cb + 6 * j + 5 by omega]; try ring

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

set_option maxHeartbeats 1000000 in
theorem ext_main (n : ℕ) (hn : 1 ≤ n) (i : Fin 2) (si : ℝ) (V : (Fin 2 → ℝ) → ℕ → ℝ) (cb : ℕ)
    (π : ℕ → ℝ) (H : ExtHyp n i si V cb π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hKδ : 2 ^ (n + 7) * (n * δ) ≤ 1 / 1000) :
    ∀ j, j ≤ n - 1 → ∃ E : ℝ, |E| ≤ (j + 1) * δ ∧ ∀ x, 0 ≤ Zc n i si x → Zc n i si x ≤ 2 ^ (n - 1) →
      (OkE n (Zc n i si x) j →
        V x (cb + 6 * j + 1) = 1 / 4 + (Zc n i si x - gM n (Zc n i si x) j) / 2 ^ (n + 1) + E ∧
        (∀ t, t < j → V x (cb + 6 * t + 2) = gbit n (Zc n i si x) (t + 1)) ∧
        0 ≤ V x (cb + 6 * j) ∧ V x (cb + 6 * j) ≤ 1 ∧
        (CleanE n (Zc n i si x) j → V x (cb + 6 * j) = 0)) ∧
      (¬ OkE n (Zc n i si x) j → 3 / 4 - 2 * δ ≤ V x (cb + 6 * j)) := by
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hπ 0)
  have hpb : ∀ k, -δ ≤ π k ∧ π k ≤ δ := fun k => abs_le.mp (hπ k)
  have h2n : (0 : ℝ) < 2 ^ (n + 1) := by positivity
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨π (cb - 1), by simpa using hπ _, fun x hZ0 hZ1 => ⟨fun _ => ⟨?_, by simp, ?_, ?_, ?_⟩, fun h => ?_⟩⟩
    · rw [H.r0]
      have hZ : (2 ^ n - 1) / 2 ^ (n + 2) * x i + (1 / 4 + (1 - si) / 2 ^ (n + 2)) =
          1 / 4 + Zc n i si x / 2 ^ (n + 1) := by
        unfold Zc; rw [pow_succ 2 (n + 1)]; field_simp; ring
      rw [hZ]
      have : Zc n i si x / 2 ^ (n + 1) ≤ 1 / 4 := by
        rw [div_le_iff₀ h2n]
        have : (2 : ℝ) ^ (n + 1) = 4 * 2 ^ (n - 1) := by
          rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
        linarith
      have : 0 ≤ Zc n i si x / 2 ^ (n + 1) := div_nonneg hZ0 h2n.le
      rw [clip_of _ (by linarith [hpb (cb - 1)]) (by linarith [hpb (cb - 1)])]
      simp [gM]
    · simp only [Nat.mul_zero, Nat.add_zero]; rw [H.acc0]; exact clip_nonneg _
    · simp only [Nat.mul_zero, Nat.add_zero]; rw [H.acc0]; exact clip_le_one _
    · intro _; simp only [Nat.mul_zero, Nat.add_zero]; rw [H.acc0]
      exact clip_lo _ (by linarith [hpb (cb - 2)])
    · exact absurd (fun t h1 h2 => by omega) h
  | succ j ih =>
    intro hj
    obtain ⟨E, hE, hEx⟩ := ih (by omega)
    have hj2 : j + 2 ≤ n := by omega
    refine ⟨E + π (cb + 6 * j + 5), ?_, fun x hZ0 hZ1 => ?_⟩
    · calc |E + π (cb + 6 * j + 5)| ≤ |E| + |π (cb + 6 * j + 5)| := abs_add_le _ _
        _ ≤ (j + 1) * δ + δ := add_le_add hE (hπ _)
        _ = ((j + 1 : ℕ) + 1) * δ := by push_cast; ring
    obtain ⟨hOk, hBad⟩ := hEx x hZ0 hZ1
    set Z := Zc n i si x with hZdef
    have hEn : |E| ≤ n * δ := le_trans hE (by
      apply mul_le_mul_of_nonneg_right _ hδ0; exact_mod_cast (by omega : j + 1 ≤ n))
    have hKE : |2 ^ (n + 7) * E| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left hEn (by positivity)) hKδ
    have hKE' := abs_le.mp hKE
    have i1 : cb + 6 * (j + 1) + 1 = cb + 6 * j + 7 := by ring
    have i2 : cb + 6 * (j + 1) = cb + 6 * j + 6 := by ring
    rw [i1, i2]
    set w : ℝ := 2 ^ (n - 1 - (j + 1)) with hw
    have hw2 : (2 : ℝ) ^ (n + 7) * (w / 2 ^ (n + 1)) = 64 * w := by
      rw [hw, show n + 7 = (n + 1) + 6 by ring, pow_add]; field_simp; norm_num
    have hxi : xi n Z (j + 1) = Z - gM n Z j - w := by simp [xi, hw]
    have key : OkE n Z j → ∀ (ρ : ℝ), ρ = 1 / 4 + (Z - gM n Z j) / 2 ^ (n + 1) + E →
        2 ^ (n + 7) * ρ - 2 ^ (n + 7) * (1 / 4 + w / 2 ^ (n + 1)) =
          64 * xi n Z (j + 1) + 2 ^ (n + 7) * E := by
      intro _ ρ hρ; rw [hρ, hxi]
      have : (2 : ℝ) ^ (n + 7) = 64 * 2 ^ (n + 1) := by
        rw [show n + 7 = (n + 1) + 6 by ring, pow_add]; ring
      rw [this]; field_simp; ring
    have accnn : 0 ≤ V x (cb + 6 * j + 6) := by rw [H.acc x j hj2]; exact clip_nonneg _
    have acc_le : V x (cb + 6 * j + 6) ≤ 1 := by rw [H.acc x j hj2]; exact clip_le_one _
    have clnn : 0 ≤ V x (cb + 6 * j + 5) := by rw [H.cl x j hj2]; exact clip_nonneg _
    have clle : V x (cb + 6 * j + 5) ≤ 1 := by rw [H.cl x j hj2]; exact clip_le_one _
    have accprev : 0 ≤ V x (cb + 6 * j) := by
      rcases j with _ | j
      · simp only [Nat.mul_zero, Nat.add_zero]; rw [H.acc0]; exact clip_nonneg _
      · rw [show cb + 6 * (j + 1) = cb + 6 * j + 6 by ring, H.acc x j (by omega)]; exact clip_nonneg _
    have sat : 3 / 4 - 2 * δ ≤ V x (cb + 6 * j) → 3 / 4 - 2 * δ ≤ V x (cb + 6 * j + 6) := by
      intro h; rw [H.acc x j hj2, clip_hi _ (by linarith [hpb (cb + 6 * j + 4)])]; linarith
    by_cases hOkj : OkE n Z j
    · obtain ⟨hρ, hbits, ha0, ha1, hcl⟩ := hOk hOkj
      have hs := key hOkj _ hρ
      have hlo_eq := H.lo x j hj2
      have hhi_eq := H.hi x j hj2
      have hb_eq := H.b x j hj2
      rw [← hw] at hlo_eq hhi_eq hb_eq
      have hinv := gM_inv n Z hZ0 hZ1 j (by omega)
      have hinv' := gM_inv n Z hZ0 hZ1 (j + 1) (by omega)
      by_cases hd : xi n Z (j + 1) < -1 / 100 ∨ 1 / 40 < xi n Z (j + 1)
      ·
        have hOk1 : OkE n Z (j + 1) := by
          intro t h1 h2
          rcases (by omega : t ≤ j ∨ t = j + 1) with h | h
          · exact hOkj t h1 h
          · subst h; exact hd
        have hbit : V x (cb + 6 * j + 2) = gbit n Z (j + 1) := by
          rw [hb_eq]
          unfold gbit
          simp only [Nat.add_sub_cancel]
          rcases hd with hd | hd
          · have : ¬ ((gM n Z j : ℝ) + w ≤ Z) := by intro hc; rw [hxi] at hd; linarith
            rw [if_neg (by rw [← hw]; exact this)]
            apply clip_lo; linarith [hpb (cb + 6 * j)]
          · have : (gM n Z j : ℝ) + w ≤ Z := by rw [hxi] at hd; linarith
            rw [if_pos (by rw [← hw]; exact this)]
            apply clip_hi; linarith [hpb (cb + 6 * j)]
        have hres : V x (cb + 6 * j + 7) = 1 / 4 + (Z - gM n Z (j + 1)) / 2 ^ (n + 1) +
            (E + π (cb + 6 * j + 5)) := by
          have hg := gM_succ n Z j
          have hgb : ((gM n Z (j + 1) : ℕ) : ℝ) = gM n Z j + gbit n Z (j + 1) * w := by
            rw [hg]; unfold gbit; simp only [Nat.add_sub_cancel, ← hw]; split_ifs <;> push_cast <;> ring
          have hT1 : (Z - gM n Z (j + 1)) / 2 ^ (n + 1) ≤ 1 / 4 := by
            rw [div_le_iff₀ h2n]
            have : (2 : ℝ) ^ (n - 1 - (j + 1)) ≤ 2 ^ (n - 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            have h4 : (2 : ℝ) ^ (n + 1) = 4 * 2 ^ (n - 1) := by
              rw [show n + 1 = (n - 1) + 2 by omega, pow_add]; ring
            linarith [hinv'.2]
          have hT0 : 0 ≤ (Z - gM n Z (j + 1)) / 2 ^ (n + 1) := div_nonneg hinv'.1 h2n.le
          have halg : V x (cb + 6 * j + 1) - w / 2 ^ (n + 1) * gbit n Z (j + 1) + π (cb + 6 * j + 5) =
              1 / 4 + (Z - gM n Z (j + 1)) / 2 ^ (n + 1) + (E + π (cb + 6 * j + 5)) := by
            rw [hρ, hgb]; field_simp; ring
          have hnδ : (n : ℝ) * δ ≤ 1 / 1000 := by
            have : (1 : ℝ) ≤ 2 ^ (n + 7) := one_le_pow₀ (by norm_num)
            nlinarith [mul_nonneg (Nat.cast_nonneg n) hδ0]
          have hEb := abs_le.mp hEn
          rw [H.r x j hj2, ← hw, hbit, halg]
          apply clip_of <;> linarith [hpb (cb + 6 * j + 5)]
        refine ⟨fun _ => ⟨hres, fun t ht => ?_, accnn, acc_le, fun hC => ?_⟩, fun h => absurd hOk1 h⟩
        · rcases (by omega : t < j ∨ t = j) with h | h
          · exact hbits t h
          · subst h; exact hbit
        · have hCj : CleanE n Z j := fun t h1 h2 => hC t h1 (by omega)
          have hc := hC (j + 1) (by omega) le_rfl
          have a0 := hcl hCj
          have hcl1 : 1 - δ ≤ V x (cb + 6 * j + 5) := by
            rw [H.cl x j hj2, hlo_eq, hhi_eq]
            rcases hc with hc | hc
            · rw [clip_hi (-(2 ^ (n + 7)) * V x (cb + 6 * j + 1) + _ + _) (by linarith [hpb (cb + 6 * j + 1)]),
                clip_lo (2 ^ (n + 7) * V x (cb + 6 * j + 1) + _ + _) (by linarith [hpb (cb + 6 * j + 2)])]
              apply le_trans _ (clip_ge_min _ (by linarith [hpb (cb + 6 * j + 3)]))
              apply le_min <;> linarith [hpb (cb + 6 * j + 3)]
            · rw [clip_lo (-(2 ^ (n + 7)) * V x (cb + 6 * j + 1) + _ + _) (by linarith [hpb (cb + 6 * j + 1)]),
                clip_hi (2 ^ (n + 7) * V x (cb + 6 * j + 1) + _ + _) (by linarith [hpb (cb + 6 * j + 2)])]
              apply le_trans _ (clip_ge_min _ (by linarith [hpb (cb + 6 * j + 3)]))
              apply le_min <;> linarith [hpb (cb + 6 * j + 3)]
          rw [H.acc x j hj2, a0]
          apply clip_lo; linarith [hpb (cb + 6 * j + 4)]
      ·
        push_neg at hd
        have hnot : ¬ OkE n Z (j + 1) := fun h => by
          rcases h (j + 1) (by omega) le_rfl with h | h <;> linarith [hd.1, hd.2]
        refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
        have hcl0 : V x (cb + 6 * j + 5) ≤ δ := by
          rw [H.cl x j hj2, hlo_eq, hhi_eq,
            clip_lo (-(2 ^ (n + 7)) * V x (cb + 6 * j + 1) + _ + _) (by linarith [hpb (cb + 6 * j + 1)]),
            clip_lo (2 ^ (n + 7) * V x (cb + 6 * j + 1) + _ + _) (by linarith [hpb (cb + 6 * j + 2)])]
          apply le_trans (clip_le_max _)
          simp only [zero_add]; exact max_le hδ0 (hpb _).2
        rw [H.acc x j hj2]
        apply le_trans _ (clip_ge_min _ (by linarith [hpb (cb + 6 * j + 4)]))
        apply le_min <;> linarith [hpb (cb + 6 * j + 4)]
    · have hnot : ¬ OkE n Z (j + 1) := fun h => hOkj (fun t h1 h2 => h t h1 (by omega))
      exact ⟨fun h => absurd h hnot, fun _ => sat (hBad hOkj)⟩

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem ext_res (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hKδ : 2 ^ (n + 7) * (n * δ) ≤ 1 / 1000) (σ : ℕ) (hσ : σ < 4) :
    ∃ E0 E1 : ℝ, |E0| ≤ n * δ ∧ |E1| ≤ n * δ ∧
      ExtRes n 0 ((σ % 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B) δ E0 ∧
      ExtRes n 1 ((σ / 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B + XL n) δ E1 := by
  obtain ⟨E0, h0, H0⟩ := ext_main n hn 0 _ _ _ π (ext_hyp n m Γ B hB hn hBn π σ hσ 0) δ hπ hδ hKδ (n - 1) le_rfl
  obtain ⟨E1, h1, H1⟩ := ext_main n hn 1 _ _ _ π (ext_hyp n m Γ B hB hn hBn π σ hσ 1) δ hπ hδ hKδ (n - 1) le_rfl
  have e : ((n - 1 : ℕ) : ℝ) + 1 = n := by rw [Nat.cast_sub hn]; ring
  rw [e] at h0 h1
  refine ⟨E0, E1, h0, h1, ?_, ?_⟩
  · unfold ExtRes; simpa using H0
  · unfold ExtRes; simpa using H1

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25 NetworkEquilibriumCLS.LinearNash.FGHS25.TLB NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem solution (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (hBn : 1 ≤ B.n)
    (π : ℕ → ℝ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hδ : δ ≤ 1 / 1000)
    (hKδ : 2 ^ (n + 7) * (n * δ) ≤ 1 / 1000) (σ : ℕ) (hσ : σ < 4) :
    ∃ E0 E1 : ℝ, |E0| ≤ n * δ ∧ |E1| ≤ n * δ ∧
      ExtRes n 0 ((σ % 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B) δ E0 ∧
      ExtRes n 1 ((σ / 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B + XL n) δ E1 :=
  NetworkEquilibriumCLS.LinearNash.FGHS25.LC.ext_res n m Γ B hB hn hBn π δ hπ hδ hKδ σ hσ
