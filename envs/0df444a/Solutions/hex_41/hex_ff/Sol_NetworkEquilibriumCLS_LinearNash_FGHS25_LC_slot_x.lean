-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.LC.slot_x
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:30.995084+00:00
-- url     : https://prove2.me/submissions/5b6ade96-22fe-469b-af9f-abda26509f8b

import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Theorems.hex_51.hex_0a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_bd_hyp
import Theorems.hex_a9.hex_d8.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_wire_hyp
import Theorems.hex_46.hex_d2.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_bool_hyp
import Theorems.hex_de.hex_37.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_data_hyp
import Theorems.hex_74.hex_20.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_piece_hyp
import Theorems.hex_3d.hex_3c.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_pc_value
import Theorems.hex_ec.hex_4d.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_steep
import Theorems.hex_0d.hex_4c.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_LC_piece_min
import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
import Definitions.hex_4e.hex_d1.Def_ConstrSOSP_Circuit_WF
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
import Definitions.hex_37.hex_25.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Bool
import Definitions.hex_9f.hex_7e.Def_NetworkEquilibriumCLS_LinearNash_FGHS25Mesa
import Definitions.hex_7d.hex_c9.Def_NetworkEquilibriumCLS_LinearNash_Quadratics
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

theorem acc_dvd (n : ℕ) (f c : ℕ → ℕ) (h0 : f 0 = 0)
    (hs : ∀ j, f (j + 1) = f j + c (j + 1) * 2 ^ (n - 1 - (j + 1))) (j : ℕ) (hj : j ≤ n - 1) :
    2 ^ (n - 1 - j) ∣ f j := by
  induction j with
  | zero => simp [h0]
  | succ j ih =>
    rw [hs]
    have h1 := ih (by omega)
    have : 2 ^ (n - 1 - (j + 1)) ∣ 2 ^ (n - 1 - j) := pow_dvd_pow 2 (by omega)
    exact dvd_add (dvd_trans this h1) (dvd_mul_left _ _)

theorem acc_tail (n : ℕ) (f c : ℕ → ℕ) (hc : ∀ j, c j ≤ 1)
    (hs : ∀ j, f (j + 1) = f j + c (j + 1) * 2 ^ (n - 1 - (j + 1))) (j r : ℕ) (hjr : j + r ≤ n - 1) :
    f j ≤ f (j + r) ∧ f (j + r) + 2 ^ (n - 1 - (j + r)) ≤ f j + 2 ^ (n - 1 - j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨a, b⟩ := ih (by omega)
    rw [← add_assoc, hs]
    have e : 2 ^ (n - 1 - (j + r)) = 2 * 2 ^ (n - 1 - (j + r + 1)) := by
      rw [← pow_succ']; congr 1; omega
    have := hc (j + r + 1)
    constructor
    · omega
    · have : c (j + r + 1) * 2 ^ (n - 1 - (j + r + 1)) ≤ 2 ^ (n - 1 - (j + r + 1)) := by
        calc c (j + r + 1) * 2 ^ (n - 1 - (j + r + 1)) ≤ 1 * 2 ^ (n - 1 - (j + r + 1)) :=
              Nat.mul_le_mul_right _ this
          _ = _ := one_mul _
      omega

theorem acc_testBit (n : ℕ) (f c : ℕ → ℕ) (h0 : f 0 = 0) (hc : ∀ j, c j ≤ 1)
    (hs : ∀ j, f (j + 1) = f j + c (j + 1) * 2 ^ (n - 1 - (j + 1))) (t : ℕ) (ht1 : 1 ≤ t)
    (ht : t ≤ n - 1) : (f (n - 1)).testBit (n - 1 - t) = decide (c t = 1) := by
  obtain ⟨k, hk⟩ : ∃ k, k = n - 1 - t := ⟨_, rfl⟩
  rw [← hk]
  obtain ⟨a, ha⟩ := acc_dvd n f c h0 hs (t - 1) (by omega)
  have hpk : n - 1 - (t - 1) = k + 1 := by omega
  rw [hpk] at ha
  have htl := acc_tail n f c hc hs t (n - 1 - t) (by omega)
  rw [show t + (n - 1 - t) = n - 1 by omega, ← hk, show n - 1 - (n - 1) = 0 by omega, pow_zero] at htl
  have hst := hs (t - 1)
  rw [show t - 1 + 1 = t by omega, ← hk] at hst
  have hrest : f (n - 1) - f t < 2 ^ k := by omega
  have hdecomp : f (n - 1) = 2 ^ k * (2 * a + c t) + (f (n - 1) - f t) := by
    have e2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [e2] at ha
    have : f t ≤ f (n - 1) := htl.1
    have e3 : 2 ^ k * (2 * a + c t) = f t := by rw [hst, ha]; ring
    omega
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdecomp]
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrest, add_zero]
  have := hc t
  rcases (by omega : c t = 0 ∨ c t = 1) with h | h <;> simp [h, Nat.add_mod]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem bv_and (p q : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (2 * bv p + 2 * bv q + (-5 / 2) + π) = bv (p && q) := by
  have := abs_lt.mp hπ
  cases p <;> cases q <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_or (p q : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (2 * bv p + 2 * bv q + (-1 / 2) + π) = bv (p || q) := by
  have := abs_lt.mp hπ
  cases p <;> cases q <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_not (p : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (-2 * bv p + 0 * bv p + 3 / 2 + π) = bv (!p) := by
  have := abs_lt.mp hπ
  cases p <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_copy (p : Bool) (π : ℝ) (hπ : |π| < 1 / 2) :
    clip (2 * bv p + 0 * bv p + (-1 / 2) + π) = bv p := by
  have := abs_lt.mp hπ
  cases p <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

theorem bv_const (p : Bool) (y π : ℝ) (hπ : |π| < 1 / 2) :
    clip (0 * y + 0 * y + (if p then 2 else -1) + π) = bv p := by
  have := abs_lt.mp hπ
  cases p <;> simp [bv] <;>
    first | (apply clip_lo; linarith) | (apply clip_hi; linarith)

def gv (ws : List Bool) : ConstrSOSP.Gate → Bool
  | .andG i j => ws.getD i false && ws.getD j false
  | .orG i j => ws.getD i false || ws.getD j false
  | .notG i => !(ws.getD i false)

def wiresTo (B : ConstrSOSP.Circuit) (inp : List Bool) (k : ℕ) : List Bool :=
  (B.gates.take k).foldl (fun ws g => ws ++ [gv ws g]) inp

theorem wiresTo_length (B : ConstrSOSP.Circuit) (inp : List Bool) (k : ℕ) (hk : k ≤ B.gates.length) :
    (wiresTo B inp k).length = inp.length + k := by
  induction k with
  | zero => simp [wiresTo]
  | succ k ih =>
    unfold wiresTo
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
    unfold wiresTo at ih; rw [ih (by omega)]; ring

theorem wiresTo_succ (B : ConstrSOSP.Circuit) (inp : List Bool) (k : ℕ) (hk : k < B.gates.length) :
    wiresTo B inp (k + 1) = wiresTo B inp k ++ [gv (wiresTo B inp k) B.gates[k]] := by
  unfold wiresTo
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append]
  simp

theorem eval_eq_wires (B : ConstrSOSP.Circuit) (inp : List Bool) :
    B.eval inp = B.outs.map (fun o => (wiresTo B inp B.gates.length).getD o false) := by
  unfold ConstrSOSP.Circuit.eval wiresTo
  rw [List.take_length]
  rfl

theorem bool_sim (B : ConstrSOSP.Circuit) (hB : B.WF) (inp : List Bool) (hinp : inp.length = B.n)
    (V : ℕ → ℝ) (wb : ℕ) (π : ℕ → ℝ) (hπ : ∀ k, |π k| < 1 / 2)
    (hin : ∀ w, w < B.n → V (wb + w) = bv (inp.getD w false))
    (hg : ∀ k (hk : k < B.gates.length), V (wb + B.n + k) =
      clip (((boolGate wb B.gates[k]).a : ℝ) * V (boolGate wb B.gates[k]).l +
        ((boolGate wb B.gates[k]).b : ℝ) * V (boolGate wb B.gates[k]).r + ((boolGate wb B.gates[k]).c : ℝ) +
        π (wb + B.n + k - 2))) :
    ∀ k, k ≤ B.gates.length → ∀ w, w < B.n + k → V (wb + w) = bv ((wiresTo B inp k).getD w false) := by
  intro k
  induction k with
  | zero =>
    intro _ w hw
    simp only [wiresTo, List.take_zero, List.foldl_nil]
    exact hin w (by omega)
  | succ k ih =>
    intro hk w hw
    have hlen := wiresTo_length B inp k (by omega)
    rw [wiresTo_succ B inp k (by omega)]
    rcases (by omega : w < B.n + k ∨ w = B.n + k) with h | h
    · rw [ih (by omega) w h]
      congr 1
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : w < (wiresTo B inp k).length)]
    · subst h
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      simp only [hlen, hinp, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      have hgk := hg k (by omega)
      have hv := hB.1 k (by omega)
      have hk' : k < B.gates.length := by omega
      revert hgk hv
      generalize B.gates[k] = g
      intro hgk hv
      cases g with
      | andG i j =>
        simp only at hv
        rw [show wb + (B.n + k) = wb + B.n + k by ring, hgk]; simp only [boolGate, mkG]
        rw [ih (by omega) i hv.1, ih (by omega) j hv.2]
        push_cast
        exact bv_and _ _ _ (hπ _)
      | orG i j =>
        simp only at hv
        rw [show wb + (B.n + k) = wb + B.n + k by ring, hgk]; simp only [boolGate, mkG]
        rw [ih (by omega) i hv.1, ih (by omega) j hv.2]
        push_cast
        exact bv_or _ _ _ (hπ _)
      | notG i =>
        simp only at hv
        rw [show wb + (B.n + k) = wb + B.n + k by ring, hgk]; simp only [boolGate, mkG]
        rw [ih (by omega) i hv]
        push_cast
        exact bv_not _ _ (hπ _)

theorem bool_out (B : ConstrSOSP.Circuit) (hB : B.WF) (inp : List Bool) (hinp : inp.length = B.n)
    (V : ℕ → ℝ) (wb : ℕ) (π : ℕ → ℝ) (hπ : ∀ k, |π k| < 1 / 2)
    (hin : ∀ w, w < B.n → V (wb + w) = bv (inp.getD w false))
    (hg : ∀ k (hk : k < B.gates.length), V (wb + B.n + k) =
      clip (((boolGate wb B.gates[k]).a : ℝ) * V (boolGate wb B.gates[k]).l +
        ((boolGate wb B.gates[k]).b : ℝ) * V (boolGate wb B.gates[k]).r + ((boolGate wb B.gates[k]).c : ℝ) +
        π (wb + B.n + k - 2))) (k : ℕ) (hk : k < B.outs.length) :
    V (wb + B.outs.getD k 0) = bv ((B.eval inp).getD k false) := by
  have := bool_sim B hB inp hinp V wb π hπ hin hg B.gates.length le_rfl
  rw [eval_eq_wires]
  rw [List.getD_eq_getElem _ _ hk]
  rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]
  exact this _ (hB.2.2 _ (List.getElem_mem hk))

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem cfr_abs (e : ℕ) : |cfr e| = 1 / 2 ^ (e / 2 + 1) := by
  unfold cfr; split_ifs <;> simp [abs_div]

theorem Tsum_even (k : ℕ) : ∑ e' ∈ Finset.range (2 * k), (1 : ℝ) / 2 ^ (e' / 2 + 1) = 2 - 2 / 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    rw [show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega]
    field_simp; ring

theorem Tsum_le (e : ℕ) : ∑ e' ∈ Finset.range e, (1 : ℝ) / 2 ^ (e' / 2 + 1) ≤ 2 := by
  calc ∑ e' ∈ Finset.range e, (1 : ℝ) / 2 ^ (e' / 2 + 1)
      ≤ ∑ e' ∈ Finset.range (2 * e), (1 : ℝ) / 2 ^ (e' / 2 + 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => by positivity)
    _ = 2 - 2 / 2 ^ e := Tsum_even e
    _ ≤ 2 := by have : (0:ℝ) ≤ 2 / 2 ^ e := by positivity
                linarith

theorem bv_nn (b : Bool) : 0 ≤ bv b := by cases b <;> simp [bv]
theorem bv_le (b : Bool) : bv b ≤ 1 := by cases b <;> simp [bv]

theorem partial_bound (b : ℕ → Bool) (e : ℕ) :
    |∑ e' ∈ Finset.range e, cfr e' * bv (b e')| ≤ 2 := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum fun e' _ => ?_) (Tsum_le e))
  rw [abs_mul, cfr_abs, abs_of_nonneg (bv_nn _)]
  have := bv_le (b e')
  have : (0:ℝ) ≤ 1 / 2 ^ (e' / 2 + 1) := by positivity
  nlinarith

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem data_chain (n m : ℕ) (hn : 1 ≤ n) (V : ℕ → ℝ) (db rv : ℕ) (bitv : ℕ → ℕ) (π : ℕ → ℝ)
    (H : DataHyp n m V db rv bitv π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hδ : (m + 2) * δ ≤ 1 / 1000)
    (R E : ℝ) (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hE : |2 ^ (n - 1) * E| ≤ 1 / 1000)
    (hrv : V rv = 1 / 4 + R / 2 ^ (n + 1) + E) (b : ℕ → Bool) (hb : ∀ e, e < 2 * m → V (bitv e) = bv (b e)) :
    V db = 3 / 8 + R / 4 + (2 ^ (n - 1) * E + π (db - 2)) ∧
    ∀ e, e ≤ 2 * m → V (db + 1 + 3 * e) = 1 / 2 + (∑ e' ∈ Finset.range e, cfr e' * bv (b e')) *
      (V db - 1 / 2) + CS db b π e := by
  have hpb : ∀ k, -δ ≤ π k ∧ π k ≤ δ := fun k => abs_le.mp (hπ k)
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hπ 0)
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hδs : δ ≤ 1 / 1000 := by nlinarith
  have hE' := abs_le.mp hE
  have hU : V db = 3 / 8 + R / 4 + (2 ^ (n - 1) * E + π (db - 2)) := by
    rw [H.U, hrv]
    have e1 : (2:ℝ) ^ (n - 1) * (1 / 4 + R / 2 ^ (n + 1) + E) + 0 * (1 / 4 + R / 2 ^ (n + 1) + E) +
        (3 / 8 - 2 ^ n / 8) + π (db - 2) = 3 / 8 + R / 4 + (2 ^ (n - 1) * E + π (db - 2)) := by
      have h1 : (2:ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
      have h2 : (2:ℝ) ^ (n + 1) = 4 * 2 ^ (n - 1) := by rw [pow_succ, h1]; ring
      rw [h1, h2]; field_simp; ring
    rw [e1]; apply clip_of <;> linarith [hpb (db - 2)]
  refine ⟨hU, ?_⟩
  have hUb : |V db - 1 / 2| ≤ 1 / 8 + 1 / 500 := by
    rw [hU, abs_le]; constructor <;> linarith [hpb (db - 2)]
  have hCS : ∀ e, |CS db b π e| ≤ (3 * e + 1) * δ := by
    intro e
    unfold CS
    induction e with
    | zero => simpa using hπ _
    | succ e ih =>
      rw [Finset.sum_range_succ, ← add_assoc]
      have hc := cfr_abs e
      have hcl : |cfr e| ≤ 1 := by rw [hc]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
      have h1 : |cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1))| ≤ 2 * δ := by
        rw [abs_mul]
        have : |bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)| ≤ 2 * δ := by
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_of_nonneg (bv_nn _)]
          nlinarith [bv_le (b e), bv_nn (b e), hπ (db + 3 * e), hπ (db + 3 * e + 1), abs_nonneg (π (db + 3 * e))]
        nlinarith [abs_nonneg (cfr e)]
      calc _ ≤ |π (db - 1) + ∑ x ∈ Finset.range e, (cfr x * (bv (b x) * π (db + 3 * x) + π (db + 3 * x + 1)) +
            π (db + 3 * x + 2))| + (|cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1))| +
            |π (db + 3 * e + 2)|) := by
            refine le_trans (abs_add_le _ _) (add_le_add le_rfl (abs_add_le _ _))
        _ ≤ (3 * e + 1) * δ + (2 * δ + δ) := add_le_add ih (add_le_add h1 (hπ _))
        _ = (3 * ((e + 1 : ℕ) : ℝ) + 1) * δ := by push_cast; ring
  intro e
  induction e with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.sum_empty, zero_mul, add_zero, Nat.mul_zero, CS]
    rw [H.S0]; apply clip_eq' (by ring) <;> linarith [hpb (db - 1)]
  | succ e ih =>
    intro he
    have ih' := ih (by omega)
    have hb' := hb e (by omega)
    have hBM : V (db + 2 + 3 * e) = bv (b e) * (V db + π (db + 3 * e)) := by
      rw [H.BM e (by omega), hb']
      cases b e <;> simp [bv]
      · apply clip_lo; linarith [hpb (db + 3 * e), abs_le.mp hUb]
      · apply clip_eq' (by ring) <;> linarith [hpb (db + 3 * e), abs_le.mp hUb]
    have hBM2 : V (db + 3 + 3 * e) = 1 / 2 + bv (b e) * (V db - 1 / 2) +
        (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)) := by
      rw [H.BM2 e (by omega), hBM, hb']
      cases b e <;> simp [bv] <;> (apply clip_eq' (by ring) <;> linarith [hpb (db + 3 * e), hpb (db + 3 * e + 1), abs_le.mp hUb])
    rw [show db + 1 + 3 * (e + 1) = db + 4 + 3 * e by ring, H.S e (by omega), hBM2, ih']
    have hsum := Finset.sum_range_succ (fun e' => cfr e' * bv (b e')) e
    have hcs : CS db b π (e + 1) = CS db b π e +
        (cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)) + π (db + 3 * e + 2)) := by
      unfold CS; rw [Finset.sum_range_succ]; ring
    rw [hsum, hcs]
    have hP := partial_bound b (e + 1)
    rw [Finset.sum_range_succ] at hP
    have hC := hCS (e + 1)
    have hCe : (3 * ((e + 1 : ℕ) : ℝ) + 1) * δ ≤ 1 / 100 := by
      have : ((e + 1 : ℕ) : ℝ) ≤ 2 * m := by exact_mod_cast he
      nlinarith
    rw [hcs] at hC
    have key : (∑ x ∈ Finset.range e, cfr x * bv (b x) + cfr e * bv (b e)) * (V db - 1 / 2) ∈ Set.Icc (-(1/4 + 1/250)) (1/4 + 1/250) := by
      have := abs_mul (∑ x ∈ Finset.range e, cfr x * bv (b x) + cfr e * bv (b e)) (V db - 1 / 2)
      have h2 : |(∑ x ∈ Finset.range e, cfr x * bv (b x) + cfr e * bv (b e)) * (V db - 1 / 2)| ≤ 2 * (1/8 + 1/500) := by
        rw [this]; exact mul_le_mul hP hUb (abs_nonneg _) (by norm_num)
      constructor <;> linarith [abs_le.mp h2]
    rw [clip_of]
    · ring
    · linarith [key.1, key.2, abs_le.mp hC, hpb (db + 3 * e + 2)]
    · linarith [key.1, key.2, abs_le.mp hC, hpb (db + 3 * e + 2)]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem abs_le_of {x c : ℝ} (h1 : -c ≤ x) (h2 : x ≤ c) : |x| ≤ c := abs_le.mpr ⟨h1, h2⟩

theorem abs_mul_le' {G y c d : ℝ} (hG : |G| ≤ c) (hy : |y| ≤ d) (hc : 0 ≤ c) : |G * y| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul hG hy (abs_nonneg _) hc

theorem le_of_mul_le' {k m δ : ℝ} (hk : k ≤ m + 2) (hδ0 : 0 ≤ δ) (h : (m + 2) * δ ≤ 1 / 1000) :
    k * δ ≤ 1 / 1000 := le_trans (mul_le_mul_of_nonneg_right hk hδ0) h

theorem four_div_le {N : ℝ} (hN : 1 ≤ N) : 4 / N ≤ 4 := by
  rw [div_le_iff₀ (by linarith)]; linarith

theorem frac_small {G R N : ℝ} (hG : |G| ≤ 1 / 100) (hR : 0 ≤ R ∧ R ≤ 1) (hN : 1 ≤ N) :
    |G * (2 * R - 1) / N| ≤ 1 / 100 := by
  have hNp : 0 < N := by linarith
  rw [abs_div, abs_of_pos hNp, div_le_iff₀ hNp]
  have : |2 * R - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have := abs_mul_le' hG this (by norm_num)
  linarith

theorem muv_bound (π : ℕ → ℝ) (Q : ℕ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (i : Fin 5) : |muv π Q i| ≤ 12 * δ := by
  have hp := fun k => abs_le.mp (hπ k)
  fin_cases i <;> apply abs_le_of <;> simp [muv] <;>
    linarith [hp (Q + 4), hp (Q + 5), hp (Q + 6), hp (Q + 7), hp (Q + 8), hp (Q + 9), hp (Q + 10),
      hp (Q + 11), hp (Q + 12), hp (Q + 13), hp (Q + 14), hp (Q + 15), hp (Q + 16)]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem clip_add_le (y μ ν : ℝ) (h : |μ| ≤ ν) : clip y + μ ≤ max (y + μ) ν := by
  have := abs_le.mp h
  by_cases hy : 0 ≤ y
  · have : clip y ≤ y := by unfold clip; exact max_le hy (min_le_right _ _)
    exact le_trans (by linarith) (le_max_left _ _)
  · rw [clip_lo y (by linarith)]; exact le_trans (by linarith) (le_max_right _ _)

theorem min_max_le (a X ν : ℝ) : min a (max X ν) ≤ max (min a X) ν := by
  rcases le_total X ν with h | h
  · rw [max_eq_right h]; exact le_trans (min_le_right _ _) (le_max_right _ _)
  · rw [max_eq_left h]; exact le_max_left _ _

theorem mesa_alg (y μ : Fin 5 → ℝ) (ν : ℝ) (hμ : ∀ d, |μ d| ≤ ν) :
    min (y 0 + μ 0) (min (clip (y 1) + μ 1) (min (clip (y 2) + μ 2) (min (clip (y 3) + μ 3)
      (clip (y 4) + μ 4)))) ≤
    max (min (y 0 + μ 0) (min (y 1 + μ 1) (min (y 2 + μ 2) (min (y 3 + μ 3) (y 4 + μ 4))))) ν := by
  have h := fun d => clip_add_le (y d) (μ d) ν (hμ d)
  calc _ ≤ min (y 0 + μ 0) (min (max (y 1 + μ 1) ν) (min (max (y 2 + μ 2) ν) (min (max (y 3 + μ 3) ν)
        (max (y 4 + μ 4) ν)))) :=
        min_le_min le_rfl (min_le_min (h 1) (min_le_min (h 2) (min_le_min (h 3) (h 4))))
    _ = min (y 0 + μ 0) (max (min (y 1 + μ 1) (min (y 2 + μ 2) (min (y 3 + μ 3) (y 4 + μ 4)))) ν) := by
        simp only [max_min_distrib_right]
    _ ≤ _ := min_max_le _ _ _

theorem mesa_alg_eq (y μ : Fin 5 → ℝ) (ν : ℝ) (hμ : ∀ d, |μ d| ≤ ν)
    (h2 : 2 * ν ≤ min (y 0 + μ 0) (min (y 1 + μ 1) (min (y 2 + μ 2) (min (y 3 + μ 3) (y 4 + μ 4)))))
    (h1 : min (y 0 + μ 0) (min (y 1 + μ 1) (min (y 2 + μ 2) (min (y 3 + μ 3) (y 4 + μ 4)))) ≤ 1 - ν) :
    min (y 0 + μ 0) (min (clip (y 1) + μ 1) (min (clip (y 2) + μ 2) (min (clip (y 3) + μ 3)
      (clip (y 4) + μ 4)))) =
    min (y 0 + μ 0) (min (y 1 + μ 1) (min (y 2 + μ 2) (min (y 3 + μ 3) (y 4 + μ 4)))) := by
  set M := min (y 0 + μ 0) (min (y 1 + μ 1) (min (y 2 + μ 2) (min (y 3 + μ 3) (y 4 + μ 4)))) with hM
  have hν : 0 ≤ ν := le_trans (abs_nonneg _) (hμ 0)
  apply le_antisymm
  · have := mesa_alg y μ ν hμ
    rw [← hM, max_eq_left (by linarith)] at this; exact this
  · have hle : ∀ d, M ≤ y d + μ d := by
      intro d; rw [hM]
      fin_cases d <;> simp [min_le_iff]
    have key : ∀ d, M ≤ clip (y d) + μ d := by
      intro d
      have := hle d; have hm := abs_le.mp (hμ d)
      rcases le_total (y d) 1 with h | h
      · rw [clip_of _ (by linarith) h]; exact this
      · rw [clip_hi _ h]; linarith
    exact le_min (hle 0) (le_min (key 1) (le_min (key 2) (le_min (key 3) (key 4))))

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem mesa_alg5 (y0 y1 y2 y3 y4 μ0 μ1 μ2 μ3 μ4 ν : ℝ) (h0 : |μ0| ≤ ν) (h1 : |μ1| ≤ ν) (h2 : |μ2| ≤ ν)
    (h3 : |μ3| ≤ ν) (h4 : |μ4| ≤ ν) :
    min (y0 + μ0) (min (clip y1 + μ1) (min (clip y2 + μ2) (min (clip y3 + μ3) (clip y4 + μ4)))) ≤
    max (min (y0 + μ0) (min (y1 + μ1) (min (y2 + μ2) (min (y3 + μ3) (y4 + μ4))))) ν := by
  have := mesa_alg ![y0, y1, y2, y3, y4] ![μ0, μ1, μ2, μ3, μ4] ν (by intro d; fin_cases d <;> simpa)
  simpa using this

theorem mesa_alg5_eq (y0 y1 y2 y3 y4 μ0 μ1 μ2 μ3 μ4 ν : ℝ) (h0 : |μ0| ≤ ν) (h1 : |μ1| ≤ ν) (h2 : |μ2| ≤ ν)
    (h3 : |μ3| ≤ ν) (h4 : |μ4| ≤ ν)
    (hl : 2 * ν ≤ min (y0 + μ0) (min (y1 + μ1) (min (y2 + μ2) (min (y3 + μ3) (y4 + μ4)))))
    (hu : min (y0 + μ0) (min (y1 + μ1) (min (y2 + μ2) (min (y3 + μ3) (y4 + μ4)))) ≤ 1 - ν) :
    min (y0 + μ0) (min (clip y1 + μ1) (min (clip y2 + μ2) (min (clip y3 + μ3) (clip y4 + μ4)))) =
    min (y0 + μ0) (min (y1 + μ1) (min (y2 + μ2) (min (y3 + μ3) (y4 + μ4)))) := by
  have := mesa_alg_eq ![y0, y1, y2, y3, y4] ![μ0, μ1, μ2, μ3, μ4] ν (by intro d; fin_cases d <;> simpa)
    (by simpa using hl) (by simpa using hu)
  simpa using this

theorem min5_add (a0 a1 a2 a3 a4 t : ℝ) :
    min a0 (min a1 (min a2 (min a3 a4))) + t = min (a0 + t) (min (a1 + t) (min (a2 + t) (min (a3 + t) (a4 + t)))) := by
  simp only [min_add_add_right]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

noncomputable def cbit (n : ℕ) (Z : ℝ) (j : ℕ) : ℕ :=
  if ((gM n Z (j - 1) : ℕ) : ℝ) + 2 ^ (n - 1 - j) ≤ Z then 1 else 0

theorem cbit_le (n : ℕ) (Z : ℝ) (j : ℕ) : cbit n Z j ≤ 1 := by unfold cbit; split_ifs <;> omega

theorem gM_rec (n : ℕ) (Z : ℝ) (j : ℕ) :
    gM n Z (j + 1) = gM n Z j + cbit n Z (j + 1) * 2 ^ (n - 1 - (j + 1)) := by
  rw [gM_succ]; unfold cbit; simp only [Nat.add_sub_cancel]

theorem gM_lt (n : ℕ) (hn : 1 ≤ n) (Z : ℝ) : gM n Z (n - 1) + 1 ≤ 2 ^ (n - 1) := by
  have := (acc_tail n (gM n Z) (cbit n Z) (cbit_le n Z) (gM_rec n Z) 0 (n - 1) (by omega)).2
  simp only [Nat.zero_add, Nat.sub_self, pow_zero, Nat.sub_zero] at this
  simpa [gM] using this

theorem gbit_eq (n : ℕ) (Z : ℝ) (s : ℕ) (hs : s ≤ 1) (t : ℕ) (ht : t + 1 ≤ n - 1) :
    gbit n Z (t + 1) = bv ((2 * gM n Z (n - 1) + s).testBit (n - 1 - t)) := by
  have hk : n - 1 - t = (n - 1 - (t + 1)) + 1 := by omega
  rw [hk, Nat.testBit_succ, show (2 * gM n Z (n - 1) + s) / 2 = gM n Z (n - 1) by omega,
    acc_testBit n (gM n Z) (cbit n Z) (by simp [gM]) (cbit_le n Z) (gM_rec n Z) (t + 1) (by omega) ht]
  unfold gbit cbit bv
  simp only [Nat.add_sub_cancel]
  split_ifs <;> simp_all

theorem lsb_eq (M s : ℕ) (hs : s ≤ 1) : bv ((2 * M + s).testBit 0) = (s : ℝ) := by
  rw [Nat.testBit_zero]
  interval_cases s <;> simp [bv] <;> omega

theorem gridWord_getD (n w : ℕ) (q : ℕ × ℕ) (k : ℕ) :
    (gridWord n w q).getD k false =
      if k < n then q.1.testBit (n - 1 - k) else if k < 2 * n then q.2.testBit (n - 1 - (k - n)) else false := by
  unfold gridWord binDigits
  rw [List.getD_eq_getElem?_getD]
  split_ifs with h1 h2
  · rw [List.append_assoc, List.getElem?_append_left (by simpa using h1)]; simp [h1]
  · rw [List.append_assoc, List.getElem?_append_right (by simp; omega),
      List.getElem?_append_left (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_range (show k - n < n by omega),
      Option.map_some, Option.getD_some]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.getElem?_replicate]
    split_ifs <;> simp

theorem gridWord_length (n w : ℕ) (q : ℕ × ℕ) (h : 2 * n ≤ w) : (gridWord n w q).length = w := by
  simp [gridWord, binDigits]; omega

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem sum_pairs (g : ℕ → ℝ) (m : ℕ) :
    ∑ e ∈ Finset.range (2 * m), g e = ∑ k ∈ Finset.range m, (g (2 * k) + g (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem frac_bv (b : Bool) (k : ℕ) : (if b then (1 / 2 : ℝ) ^ (k + 1) else 0) = bv b / 2 ^ (k + 1) := by
  cases b <;> simp [bv]

theorem gsum_eq (out : List Bool) (m i : ℕ) :
    ∑ e ∈ Finset.range (2 * m), cfr e * bv (out.getD ((1 + 2 * i + e % 2) * m + e / 2) false) =
      fracVal out ((1 + 2 * i) * m) m - fracVal out ((2 + 2 * i) * m) m := by
  rw [sum_pairs]
  unfold fracVal
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [frac_bv, frac_bv]
  simp only [cfr, Nat.mul_mod_right, show (2 * k + 1) % 2 = 1 by omega, show 2 * k / 2 = k by omega,
    show (2 * k + 1) / 2 = k by omega, if_pos, show (1 : ℕ) ≠ 0 by omega, if_false, Nat.add_zero,
    show 1 + 2 * i + 1 = 2 + 2 * i by ring]
  ring

theorem asum_eq (out : List Bool) (m : ℕ) :
    ∑ k ∈ Finset.range m, bv (out.getD k false) / 2 ^ (k + 1) = fracVal out 0 m := by
  unfold fracVal; apply Finset.sum_congr rfl; intro k _; rw [frac_bv, Nat.zero_add]

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem far_clean (n : ℕ) (Z : ℝ) (k : ℕ) (h1 : (k : ℝ) + 1 / 8 < Z) (h2 : Z < k + 7 / 8) (j : ℕ) :
    CleanE n Z j := by
  intro t _ _
  unfold xi
  set K : ℕ := gM n Z (t - 1) + 2 ^ (n - 1 - t) with hK
  have hKr : ((gM n Z (t - 1) : ℕ) : ℝ) + 2 ^ (n - 1 - t) = (K : ℝ) := by rw [hK]; push_cast; ring
  rw [sub_sub, hKr]
  rcases le_or_gt K k with h | h
  · right; have : (K : ℝ) ≤ k := by exact_mod_cast h
    linarith
  · left; have : (k : ℝ) + 1 ≤ K := by exact_mod_cast h
    linarith

theorem far_gM (n : ℕ) (Z : ℝ) (k : ℕ) (h1 : (k : ℝ) + 1 / 8 < Z) (h2 : Z < k + 7 / 8) (h0 : 0 ≤ Z)
    (hZ : Z ≤ 2 ^ (n - 1)) : gM n Z (n - 1) = k := by
  have := gM_inv n Z h0 hZ (n - 1) le_rfl
  simp only [Nat.sub_self, pow_zero] at this
  have a : (gM n Z (n - 1) : ℝ) < k + 1 := by linarith
  have b : (k : ℝ) < gM n Z (n - 1) + 1 := by linarith
  have a' : gM n Z (n - 1) < k + 1 := by exact_mod_cast a
  have b' : k < gM n Z (n - 1) + 1 := by exact_mod_cast b
  omega

theorem clean_ok (n : ℕ) (Z : ℝ) (j : ℕ) (h : CleanE n Z j) : OkE n Z j := by
  intro t h1 h2
  rcases h t h1 h2 with h | h
  · left; linarith
  · right; linarith

theorem bv_dec (s : ℕ) (hs : s ≤ 1) : bv (decide (s = 1)) = (s : ℝ) := by
  interval_cases s <;> simp [bv]

theorem wires_ok (V : ℕ → ℝ) (n Bn base s0 s1 : ℕ) (hs0 : s0 ≤ 1) (hs1 : s1 ≤ 1) (h2n : 2 * n ≤ Bn)
    (Z0 Z1 : ℝ)
    (hw : ∀ w, w < Bn → ∃ e : ℝ, |e| < 1 / 2 ∧ V (base + W0 n + w) =
      clip ((wireGate n s0 s1 base w).a * V (wireGate n s0 s1 base w).l +
        (wireGate n s0 s1 base w).b * V (wireGate n s0 s1 base w).r + (wireGate n s0 s1 base w).c + e))
    (hb0 : ∀ t, t + 1 ≤ n - 1 → V (base + 6 * t + 2) = gbit n Z0 (t + 1))
    (hb1 : ∀ t, t + 1 ≤ n - 1 → V (base + XL n + 6 * t + 2) = gbit n Z1 (t + 1)) :
    ∀ w, w < Bn → V (base + W0 n + w) =
      bv ((gridWord n Bn (2 * gM n Z0 (n - 1) + s0, 2 * gM n Z1 (n - 1) + s1)).getD w false) := by
  intro w hwB
  obtain ⟨e, he, hV⟩ := hw w hwB
  rw [hV, gridWord_getD]
  unfold wireGate
  by_cases c1 : w + 1 < n
  · simp only [if_pos c1, mkG, if_pos (show w < n by omega)]
    rw [hb0 w (by omega), gbit_eq n Z0 s0 hs0 w (by omega)]
    push_cast; exact bv_copy _ _ he
  by_cases c2 : w + 1 = n
  · simp only [if_neg c1, if_pos c2, mkG, if_pos (show w < n by omega), show n - 1 - w = 0 by omega]
    rw [lsb_eq _ _ hs0, ← bv_dec s0 hs0, ← bv_const (decide (s0 = 1)) (V 0) e he]
    congr 1; split_ifs <;> simp_all
  by_cases c3 : w + 1 < 2 * n
  · simp only [if_neg c1, if_neg c2, if_pos c3, mkG, if_neg (show ¬ w < n by omega),
      if_pos (show w < 2 * n by omega)]
    rw [hb1 (w - n) (by omega), gbit_eq n Z1 s1 hs1 (w - n) (by omega)]
    push_cast; exact bv_copy _ _ he
  by_cases c4 : w + 1 = 2 * n
  · simp only [if_neg c1, if_neg c2, if_neg c3, if_pos c4, mkG, if_neg (show ¬ w < n by omega),
      if_pos (show w < 2 * n by omega), show n - 1 - (w - n) = 0 by omega]
    rw [lsb_eq _ _ hs1, ← bv_dec s1 hs1, ← bv_const (decide (s1 = 1)) (V 0) e he]
    congr 1; split_ifs <;> simp_all
  · simp only [if_neg c1, if_neg c2, if_neg c3, if_neg c4, mkG, if_neg (show ¬ w < n by omega),
      if_neg (show ¬ w < 2 * n by omega)]
    have := bv_const false (V 0) e he
    simp only [Bool.false_eq_true, if_false] at this
    push_cast; exact this

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem CS_bound (db : ℕ) (b : ℕ → Bool) (π : ℕ → ℝ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (e : ℕ) :
    |CS db b π e| ≤ (3 * e + 1) * δ := by
  have hp := fun k => abs_le.mp (hπ k)
  induction e with
  | zero => simp [CS]; exact hπ _
  | succ e ih =>
    have h : CS db b π (e + 1) = CS db b π e +
        (cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)) + π (db + 3 * e + 2)) := by
      simp only [CS, Finset.sum_range_succ]; ring
    rw [h]
    have hc := cfr_abs e
    have hc' : |cfr e| ≤ 1 := by
      rw [hc]; rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
    have h1 : |bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)| ≤ 2 * δ := by
      have := bv_nn (b e); have := bv_le (b e)
      apply abs_le.mpr; constructor <;> nlinarith [hp (db + 3 * e), hp (db + 3 * e + 1)]
    have h2 : |cfr e * (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1))| ≤ 2 * δ := by
      rw [abs_mul]; have := abs_nonneg (bv (b e) * π (db + 3 * e) + π (db + 3 * e + 1)); nlinarith
    have := abs_le.mp ih; have := abs_le.mp h2
    apply abs_le.mpr; push_cast; constructor <;> linarith [hp (db + 3 * e + 2)]

theorem sum_pi_bound (π : ℕ → ℝ) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (P m : ℕ) :
    |∑ k ∈ Finset.range m, π (P + k - 1)| ≤ m * δ := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum (fun k _ => hπ (P + k - 1))) ?_
  simp

theorem N_facts (n : ℕ) (hn : 1 ≤ n) : (1 : ℝ) ≤ 2 ^ n - 1 ∧ (2 : ℝ) ^ (n - 1) ≤ 2 ^ n - 1 ∧
    (2 : ℝ) ^ (n + 2) ≤ 8 * (2 ^ n - 1) := by
  have h1 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have h2 : (1 : ℝ) ≤ 2 ^ (n - 1) := one_le_pow₀ (by norm_num)
  refine ⟨by linarith, by linarith, ?_⟩
  rw [pow_add, h1]; nlinarith

theorem kap_bound (n m : ℕ) (hn : 1 ≤ n) (Γ : ℝ) (hΓ : 0 ≤ Γ) (B : ConstrSOSP.Circuit) (π : ℕ → ℝ)
    (base : ℕ) (E0 E1 c δ θ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hE0 : |E0| ≤ n * δ) (hE1 : |E1| ≤ n * δ)
    (hc : |c| ≤ 4 * δ) (hG : ∀ q i, |circG n m B q i| ≤ 1 / 100)
    (hδ2 : (8 * Γ * n + 200 * (n + m + 10)) * δ ≤ θ) (q : GQ n) (d : Fin 5) :
    |kap n m Γ B π base E0 E1 c q d| ≤ θ := by
  have hδ : 0 ≤ δ := le_trans (abs_nonneg _) (hπ 0)
  obtain ⟨N1, N2, N3⟩ := N_facts n hn
  have hp := fun k => abs_le.mp (hπ k)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hgc : ∀ (G E : ℝ) (k : ℕ), |G| ≤ 1 / 100 → |E| ≤ n * δ →
      |4 / (2 ^ n - 1) * (G * (2 ^ (n - 1) * E + π k))| ≤ 4 / 100 * (n * δ + δ) := by
    intro G E k hG' hE'
    have h4 : 4 / (2 ^ n - 1) * 2 ^ (n - 1) ≤ (4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    have h4' : 4 / (2 ^ n - 1) ≤ (4 : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hpos : (0 : ℝ) ≤ 4 / (2 ^ n - 1) := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hpos]
    have hx : |2 ^ (n - 1) * E + π k| ≤ 2 ^ (n - 1) * (n * δ) + δ := by
      refine le_trans (abs_add_le _ _) (add_le_add ?_ (hπ k))
      rw [abs_mul, abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left hE' (by positivity)
    calc 4 / (2 ^ n - 1) * (|G| * |2 ^ (n - 1) * E + π k|)
        ≤ 4 / (2 ^ n - 1) * (1 / 100 * (2 ^ (n - 1) * (n * δ) + δ)) := by
          apply mul_le_mul_of_nonneg_left _ hpos
          exact mul_le_mul hG' hx (abs_nonneg _) (by norm_num)
      _ = 1 / 100 * ((4 / (2 ^ n - 1) * 2 ^ (n - 1)) * (n * δ) + 4 / (2 ^ n - 1) * δ) := by ring
      _ ≤ 1 / 100 * (4 * (n * δ) + 4 * δ) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact add_le_add (mul_le_mul_of_nonneg_right h4 (by positivity))
            (mul_le_mul_of_nonneg_right h4' hδ)
      _ = 4 / 100 * (n * δ + δ) := by ring
  have hcs : ∀ (db : ℕ) (b : ℕ → Bool), |4 / (2 ^ n - 1) * CS db b π (2 * m)| ≤ 4 * ((6 * m + 1) * δ) := by
    intro db b
    have h4' : 4 / (2 ^ n - 1) ≤ (4 : ℝ) := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have hpos : (0 : ℝ) ≤ 4 / (2 ^ n - 1) := by positivity
    rw [abs_mul, abs_of_nonneg hpos]
    have := CS_bound db b π δ hπ (2 * m); push_cast at this
    exact mul_le_mul h4' (by linarith) (abs_nonneg _) (by norm_num)
  have hC : |kapC n m B π base E0 E1 q| ≤ (2 * n + 98 * m + 23) * δ := by
    unfold kapC
    have a1 := abs_le.mp (hgc _ E0 (base + D0 n B - 2) (hG q 0) hE0)
    have a2 := abs_le.mp (hgc _ E1 (base + D0 n B + (6 * m + 2) - 2) (hG q 1) hE1)
    have a3 := abs_le.mp (hcs (base + D0 n B) (dbit n m B q 0))
    have a4 := abs_le.mp (hcs (base + D0 n B + (6 * m + 2)) (dbit n m B q 1))
    have a5 := abs_le.mp (sum_pi_bound π δ hπ (base + P0 n m B) m)
    have e : 4 / (2 ^ n - 1) * (circG n m B q 0 * (2 ^ (n - 1) * E0 + π (base + D0 n B - 2)) +
        CS (base + D0 n B) (dbit n m B q 0) π (2 * m) +
        circG n m B q 1 * (2 ^ (n - 1) * E1 + π (base + D0 n B + (6 * m + 2) - 2)) +
        CS (base + D0 n B + (6 * m + 2)) (dbit n m B q 1) π (2 * m)) =
        4 / (2 ^ n - 1) * (circG n m B q 0 * (2 ^ (n - 1) * E0 + π (base + D0 n B - 2))) +
        4 / (2 ^ n - 1) * CS (base + D0 n B) (dbit n m B q 0) π (2 * m) +
        4 / (2 ^ n - 1) * (circG n m B q 1 * (2 ^ (n - 1) * E1 + π (base + D0 n B + (6 * m + 2) - 2))) +
        4 / (2 ^ n - 1) * CS (base + D0 n B + (6 * m + 2)) (dbit n m B q 1) π (2 * m) := by ring
    rw [e]
    apply abs_le.mpr; constructor <;>
      nlinarith [hp (base + P0 n m B - 2), hp (base + P0 n m B + m - 1)]
  have hS : |stOff n Γ π (base + P0 n m B + m) E0 E1 d| ≤ 8 * Γ * n * δ + δ := by
    have hg : 0 ≤ Γ * 2 ^ (n + 2) / (2 ^ n - 1) ∧ Γ * 2 ^ (n + 2) / (2 ^ n - 1) ≤ 8 * Γ := by
      constructor
      · positivity
      · rw [div_le_iff₀ (by linarith)]; nlinarith
    have hgE : ∀ E : ℝ, |E| ≤ n * δ → |Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E| ≤ 8 * Γ * n * δ := by
      intro E hE
      rw [abs_mul, abs_of_nonneg hg.1]
      calc _ ≤ 8 * Γ * (n * δ) := mul_le_mul hg.2 hE (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have b0 := abs_le.mp (hgE E0 hE0); have b1 := abs_le.mp (hgE E1 hE1)
    have hΓnδ : 0 ≤ 8 * Γ * n * δ := by positivity
    have q0 := hp (base + P0 n m B + m); have q1 := hp (base + P0 n m B + m + 1)
    have q2 := hp (base + P0 n m B + m + 2); have q3 := hp (base + P0 n m B + m + 3)
    fin_cases d <;> simp only [stOff, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceFinMk]
    · simp; positivity
    all_goals (apply abs_le.mpr; constructor <;> linarith)
  have hM := abs_le.mp (muv_bound π (base + P0 n m B + m) δ hπ d)
  have hC' := abs_le.mp hC; have hS' := abs_le.mp hS; have hc' := abs_le.mp hc
  unfold kap
  apply abs_le.mpr; constructor <;>
    nlinarith [hp (base + P0 n m B + m + 17)]

theorem gp0 (N : ℕ) (q : Fin (N + 1) × Fin (N + 1)) : gridPt N q 0 = ((q.1.val : ℕ) : ℝ) / (N : ℝ) := by
  simp [gridPt]
theorem gp1 (N : ℕ) (q : Fin (N + 1) × Fin (N + 1)) : gridPt N q 1 = ((q.2.val : ℕ) : ℝ) / (N : ℝ) := by
  simp [gridPt]

theorem Ncast (n : ℕ) : (((2 ^ n - 1 : ℕ)) : ℝ) = 2 ^ n - 1 := by
  rw [Nat.cast_sub Nat.one_le_two_pow]; simp

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem near_Z (n : ℕ) (hn : 1 ≤ n) (x : Fin 2 → ℝ) (i : Fin 2) (s k : ℕ)
    (hd : |x i - ((2 * k + s : ℕ) : ℝ) / ((2 ^ n - 1 : ℕ) : ℝ)| < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ))) :
    (k : ℝ) + 1 / 8 < Zc n i s x ∧ Zc n i s x < k + 7 / 8 := by
  rw [Ncast] at hd
  have hN := (N_facts n hn).1
  have hNp : (0 : ℝ) < 2 ^ n - 1 := by linarith
  have e : x i - ((2 * k + s : ℕ) : ℝ) / (2 ^ n - 1) = (x i * (2 ^ n - 1) - (2 * k + s)) / (2 ^ n - 1) := by
    field_simp; push_cast; ring
  rw [e, abs_div, abs_of_pos hNp, div_lt_div_iff₀ hNp (by positivity)] at hd
  have hd' : |x i * (2 ^ n - 1) - (2 * k + s)| < 3 / 4 := by
    by_contra hc; push Not at hc; nlinarith
  have := abs_lt.mp hd'
  unfold Zc
  constructor <;> linarith

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash FGHS25.TLB

theorem Z_range (n : ℕ) (hn : 1 ≤ n) (i : Fin 2) (s : ℕ) (hs : s ≤ 1) (x : Fin 2 → ℝ) (hx : InCube x) :
    0 ≤ Zc n i s x ∧ Zc n i s x ≤ 2 ^ (n - 1) := by
  have hN := (N_facts n hn).1
  have h1 : (2 : ℝ) ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  have hsr : (s : ℝ) ≤ 1 := by exact_mod_cast hs
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  obtain ⟨a, b⟩ := hx i
  unfold Zc
  constructor
  · have : 0 ≤ x i * (2 ^ n - 1) := by positivity
    linarith
  · have : x i * (2 ^ n - 1) ≤ 2 ^ n - 1 := by nlinarith
    linarith

theorem near_q (n : ℕ) (hn : 1 ≤ n) (x : Fin 2 → ℝ) (hx : InCube x) (σ : ℕ) (q : GQ n)
    (h1 : q.1.val % 2 = σ % 2) (h2 : q.2.val % 2 = σ / 2)
    (hd : dInf x (gridPt (2 ^ n - 1) q) < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ))) :
    CleanE n (Zc n 0 ((σ % 2 : ℕ) : ℝ) x) (n - 1) ∧ CleanE n (Zc n 1 ((σ / 2 : ℕ) : ℝ) x) (n - 1) ∧
    gM n (Zc n 0 ((σ % 2 : ℕ) : ℝ) x) (n - 1) = q.1.val / 2 ∧
    gM n (Zc n 1 ((σ / 2 : ℕ) : ℝ) x) (n - 1) = q.2.val / 2 := by
  have d0 : |x 0 - gridPt (2 ^ n - 1) q 0| < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ)) :=
    lt_of_le_of_lt (le_max_left _ _) hd
  have d1 : |x 1 - gridPt (2 ^ n - 1) q 1| < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ)) :=
    lt_of_le_of_lt (le_max_right _ _) hd
  rw [gp0, show q.1.val = 2 * (q.1.val / 2) + σ % 2 by omega] at d0
  rw [gp1, show q.2.val = 2 * (q.2.val / 2) + σ / 2 by omega] at d1
  obtain ⟨a0, b0⟩ := near_Z n hn x 0 (σ % 2) (q.1.val / 2) d0
  obtain ⟨a1, b1⟩ := near_Z n hn x 1 (σ / 2) (q.2.val / 2) d1
  obtain ⟨z0, z0'⟩ := Z_range n hn 0 (σ % 2) (by omega) x hx
  obtain ⟨z1, z1'⟩ := Z_range n hn 1 (σ / 2) (by omega) x hx
  exact ⟨far_clean n _ _ a0 b0 _, far_clean n _ _ a1 b1 _, far_gM n _ _ a0 b0 z0 z0', far_gM n _ _ a1 b1 z1 z1'⟩

set_option maxHeartbeats 4000000 in
theorem slot_x (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (h2n : 2 * n ≤ B.n)
    (h5m : 5 * m ≤ B.n) (hΓ : 0 ≤ (Γ : ℝ))
    (hA : ∀ q : GQ n, 0.45 ≤ circA n m B q ∧ circA n m B q ≤ 0.55)
    (hG : ∀ q i, |circG n m B q i| ≤ 1 / 100)
    (π : ℕ → ℝ) (δ θ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hθ : θ ≤ 1 / 1000)
    (hδ1 : 2 ^ (n + 7) * ((n + m + 10) * δ) ≤ 1 / 1000)
    (hδ2 : (8 * (Γ : ℝ) * n + 200 * (n + m + 10)) * δ ≤ θ)
    (σ : ℕ) (hσ : σ < 4) (c : ℝ) (hc : |c| ≤ 4 * δ) (E0 E1 : ℝ) (hE0b : |E0| ≤ n * δ) (hE1b : |E1| ≤ n * δ)
    (hE0 : ExtRes n 0 ((σ % 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B) δ E0)
    (hE1 : ExtRes n 1 ((σ / 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v)
      (2 + σ * SL n m B + XL n) δ E1)
    (x : Fin 2 → ℝ) (hx : InCube x) :
    0 ≤ tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) ∧
    (tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c ≤ θ ∨
      ∃ q : GQ n, q.1.val % 2 = σ % 2 ∧ q.2.val % 2 = σ / 2 ∧
        tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c ≤
          mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x) ∧
    (∀ q : GQ n, q.1.val % 2 = σ % 2 → q.2.val % 2 = σ / 2 →
      dInf x (gridPt (2 ^ n - 1) q) < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ)) →
      2 * θ ≤ mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x →
      mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x
        ≤ 1 - θ →
      tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c =
        mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x) := by
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hπ 0)
  have hp := fun k => abs_le.mp (hπ k)
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h27 : (1 : ℝ) ≤ 2 ^ (n + 7) := one_le_pow₀ (by norm_num)
  have hda : (n + m + 10) * δ ≤ 1 / 1000 := by nlinarith
  have hdb : (2 : ℝ) ^ (n - 1) * (n * δ) ≤ 1 / 1000 := by
    have : (2 : ℝ) ^ (n - 1) ≤ 2 ^ (n + 7) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (n : ℝ) * δ ≤ (n + m + 10) * δ := by nlinarith
    calc _ ≤ (2 : ℝ) ^ (n + 7) * ((n + m + 10) * δ) := by
          apply mul_le_mul (by assumption) (by assumption) (by positivity) (by positivity)
      _ ≤ _ := hδ1
  have hδs : δ ≤ 1 / 1000 := by nlinarith
  have hΓnδ : 0 ≤ 8 * (Γ : ℝ) * n * δ := by positivity
  have hθ17 : 17 * δ ≤ θ := by nlinarith
  have hcθ := abs_le.mp hc
  have hX := XL_ge n hn
  have hXe : XL n = 6 * n - 4 := rfl
  have hSL : SL n m B = P0 n m B + m + 20 := rfl
  have hP0 : P0 n m B = D0 n B + 2 * (6 * m + 2) := rfl
  have hD0 : D0 n B = W0 n + B.n + B.gates.length := rfl
  have hW0 : W0 n = 2 * XL n + 1 := rfl
  have hs0 : σ % 2 ≤ 1 := by omega
  have hs1 : σ / 2 ≤ 1 := by omega
  have hπh : ∀ k, |π k| < 1 / 2 := fun k => lt_of_le_of_lt (hπ k) (by linarith)
  obtain ⟨Z0a, Z0b⟩ := Z_range n hn 0 (σ % 2) hs0 x hx
  obtain ⟨Z1a, Z1b⟩ := Z_range n hn 1 (σ / 2) hs1 x hx
  have ER0 := hE0 x Z0a Z0b
  have ER1 := hE1 x Z1a Z1b
  have PH := piece_hyp n m Γ B hB hn (by omega) π σ hσ x
  have BD := bd_hyp n m Γ B hB hn (by omega) π σ hσ x
  have WH := wire_hyp n m Γ B hB hn (by omega) π σ hσ x
  have BH := bool_hyp n m Γ B hB hn (by omega) π σ hσ x
  have DH0 := data_hyp n m Γ B hB hn (by omega) π σ hσ x 0 (by norm_num)
  have DH1 := data_hyp n m Γ B hB hn (by omega) π σ hσ x 1 (by norm_num)
  simp only at ER0 ER1
  generalize hb : 2 + σ * SL n m B = base at *
  generalize hT : tv (tlBuild n m Γ B) π x = T at *
  have hOi : base + SL n m B - 1 = base + P0 n m B + m + 19 := by omega
  rw [hOi]
  have hO := PH.O
  have hm18 := PH.mo 3 (by norm_num)
  rw [show base + P0 n m B + m + 12 + 2 * 3 = base + P0 n m B + m + 18 by ring] at hm18
  have m18a := clip_nonneg (1 * T (base + P0 n m B + m + 9 - 3) + -1 * T (base + P0 n m B + m + 11 + 2 * 3) + 0 +
    π (base + P0 n m B + m + 10 + 2 * 3))
  have m18b := clip_le_one (1 * T (base + P0 n m B + m + 9 - 3) + -1 * T (base + P0 n m B + m + 11 + 2 * 3) + 0 +
    π (base + P0 n m B + m + 10 + 2 * 3))
  rw [← hm18] at m18a m18b
  rw [show base + P0 n m B + m + 19 = base + P0 n m B + m + 19 by rfl] at hO
  have hBd0 : T (base + 2 * XL n) = clip (1 * T (base + 6 * (n - 1)) + 1 * T (base + XL n + 6 * (n - 1)) +
      (-1 / 8) + π (σ * SL n m B + 2 * XL n)) := by
    rw [show base + 6 * (n - 1) = base + XL n - 2 by omega,
      show base + XL n + 6 * (n - 1) = base + 2 * XL n - 2 by omega]; exact BD
  have Bdn := clip_nonneg (1 * T (base + 6 * (n - 1)) + 1 * T (base + XL n + 6 * (n - 1)) +
      (-1 / 8) + π (σ * SL n m B + 2 * XL n))
  rw [← hBd0] at Bdn
  set Z0 := Zc n 0 ((σ % 2 : ℕ) : ℝ) x with hZ0
  set Z1 := Zc n 1 ((σ / 2 : ℕ) : ℝ) x with hZ1
  by_cases hok : OkE n Z0 (n - 1) ∧ OkE n Z1 (n - 1)
  · obtain ⟨hok0, hok1⟩ := hok
    obtain ⟨res0, bits0, acc0a, acc0b, cl0⟩ := ER0.1 hok0
    obtain ⟨res1, bits1, acc1a, acc1b, cl1⟩ := ER1.1 hok1
    set M0 := gM n Z0 (n - 1) with hM0
    set M1 := gM n Z1 (n - 1) with hM1
    have gi0 := gM_inv n Z0 Z0a Z0b (n - 1) le_rfl
    have gi1 := gM_inv n Z1 Z1a Z1b (n - 1) le_rfl
    simp only [Nat.sub_self, pow_zero] at gi0 gi1
    have hR0 : 0 ≤ Z0 - M0 ∧ Z0 - M0 ≤ 1 := gi0
    have hR1 : 0 ≤ Z1 - M1 ∧ Z1 - M1 ≤ 1 := gi1
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
    have hlt0 := gM_lt n hn Z0
    have hlt1 := gM_lt n hn Z1
    have hq0 : 2 * M0 + σ % 2 < 2 ^ n - 1 + 1 := by omega
    have hq1 : 2 * M1 + σ / 2 < 2 ^ n - 1 + 1 := by omega
    set qq : GQ n := (⟨2 * M0 + σ % 2, hq0⟩, ⟨2 * M1 + σ / 2, hq1⟩) with hqq
    set inp := gridWord n B.n (2 * M0 + σ % 2, 2 * M1 + σ / 2) with hinp
    have hinpl : inp.length = B.n := gridWord_length n B.n _ h2n
    have hwire := wires_ok T n B.n base (σ % 2) (σ / 2) hs0 hs1 h2n Z0 Z1
      (fun w hw => ⟨_, hπh _, WH w hw⟩) (fun t ht => bits0 t (by omega))
      (fun t ht => bits1 t (by omega))
    have hout : ∀ k, k < B.n → T (base + W0 n + B.outs.getD k 0) = bv ((B.eval inp).getD k false) := by
      intro k hk
      exact bool_out B hB inp hinpl T (base + W0 n) π hπh hwire BH k (by rw [hB.2.1]; exact hk)
    have hidx : ∀ i e, i < 2 → e < 2 * m → (1 + 2 * i + e % 2) * m + e / 2 < B.n := by
      intro i e hi he
      have h4 : 1 + 2 * i + e % 2 ≤ 4 := by omega
      have := Nat.mul_le_mul_right m h4
      omega
    rw [show base + D0 n B + 0 * (6 * m + 2) = base + D0 n B by ring,
      show base + 0 * XL n + XL n - 1 = base + 6 * (n - 1) + 1 by omega] at DH0
    rw [show base + D0 n B + 1 * (6 * m + 2) = base + D0 n B + (6 * m + 2) by ring,
      show base + 1 * XL n + XL n - 1 = base + XL n + 6 * (n - 1) + 1 by omega] at DH1
    have hE0' : |2 ^ (n - 1) * E0| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left hE0b (by positivity)) hdb
    have hE1' : |2 ^ (n - 1) * E1| ≤ 1 / 1000 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_left hE1b (by positivity)) hdb
    have hmd : ((m : ℝ) + 2) * δ ≤ 1 / 1000 := by nlinarith
    have dc0 := data_chain n m hn T _ _ _ π DH0 δ hπ hmd (Z0 - M0) E0 hR0.1 hR0.2 hE0' res0
      (dbit n m B qq 0) (fun e he => hout _ (hidx 0 e (by norm_num) he))
    have dc1 := data_chain n m hn T _ _ _ π DH1 δ hπ hmd (Z1 - M1) E1 hR1.1 hR1.2 hE1' res1
      (dbit n m B qq 1) (fun e he => hout _ (hidx 1 e (by norm_num) he))
    have g0 : ∑ e ∈ Finset.range (2 * m), cfr e * bv (dbit n m B qq 0 e) = circG n m B qq 0 := by
      unfold dbit circG; rw [gsum_eq]; simp
    have g1 : ∑ e ∈ Finset.range (2 * m), cfr e * bv (dbit n m B qq 1 e) = circG n m B qq 1 := by
      unfold dbit circG; rw [gsum_eq]; simp
    have hS0 := dc0.2 (2 * m) le_rfl
    have hS1 := dc1.2 (2 * m) le_rfl
    rw [g0, show base + D0 n B + 1 + 3 * (2 * m) = base + D0 n B + 6 * m + 1 by ring] at hS0
    rw [g1, show base + D0 n B + (6 * m + 2) + 1 + 3 * (2 * m) = base + D0 n B + (6 * m + 2) + 6 * m + 1 by ring]
      at hS1
    have hCS : ∀ db b, |CS db b π (2 * m)| ≤ 1 / 100 := by
      intro db b; have := CS_bound db b π δ hπ (2 * m); push_cast at this; nlinarith
    have hcc : ∀ (E : ℝ) k, |2 ^ (n - 1) * E| ≤ 1 / 1000 → |2 ^ (n - 1) * E + π k| ≤ 1 / 100 := by
      intro E k h; have := abs_le.mp h
      exact abs_le.mpr ⟨by linarith [hp k], by linarith [hp k]⟩
    have hab : ∀ k, k < m → T (base + W0 n + B.outs.getD k 0) = bv ((B.eval inp).getD k false) :=
      fun k hk => hout k (by omega)
    have hasum : ∑ k ∈ Finset.range m, bv ((B.eval inp).getD k false) / 2 ^ (k + 1) = circA n m B qq := by
      rw [asum_eq]; rfl
    have pc := pc_value n m hn (Γ : ℝ) T _ _ _ _ _ _ _ π PH δ hπ hmd (circG n m B qq 0) (circG n m B qq 1)
      _ _ _ _ (Z0 - M0) (Z1 - M1) _ _ (fun k => (B.eval inp).getD k false)
      (hG qq 0) (hG qq 1) (hCS _ _) (hCS _ _) (hcc E0 _ hE0') (hcc E1 _ hE1') hR0 hR1 dc0.1 dc1.1 hS0 hS1
      hab (by rw [hasum]; exact hA qq)
    rw [hasum] at pc
    set N : ℝ := 2 ^ n - 1 with hN
    set yc := circG n m B qq 0 * (2 * (Z0 - M0) - 1) / N + circG n m B qq 1 * (2 * (Z1 - M1) - 1) / N +
      circA n m B qq + kapC n m B π base E0 E1 qq with hycd
    have hyc : T (base + P0 n m B + m + 1) = yc := by rw [pc, hycd]; unfold kapC; ring
    have hN1 : (1 : ℝ) ≤ N := (N_facts n hn).1
    have hkC : |kapC n m B π base E0 E1 qq| ≤ 2 * θ := by
      have hk := abs_le.mp (kap_bound n m hn Γ hΓ B π base E0 E1 c δ θ hπ hE0b hE1b hc hG hδ2 qq 0)
      have hmu := abs_le.mp (muv_bound π (base + P0 n m B + m) δ hπ 0)
      unfold kap stOff at hk
      simp only [Matrix.cons_val_zero] at hk
      apply abs_le.mpr; constructor <;> linarith [hp (base + P0 n m B + m + 17)]
    have hycr : 0.3 ≤ yc ∧ yc ≤ 0.7 := by
      have f0 := abs_le.mp (frac_small (hG qq 0) hR0 hN1)
      have f1 := abs_le.mp (frac_small (hG qq 1) hR1 hN1)
      have := hA qq; have := abs_le.mp hkC
      rw [hycd]; norm_num at *; constructor <;> linarith
    have st := steep n m hn (Γ : ℝ) T _ _ _ _ _ _ _ π PH yc (Z0 - M0) (Z1 - M1) E0 E1 hyc
      (by rw [show base + XL n - 1 = base + 6 * (n - 1) + 1 by omega]; exact res0)
      (by rw [show base + 2 * XL n - 1 = base + XL n + 6 * (n - 1) + 1 by omega]; exact res1)
    have hPhi := piece_min n m (Γ : ℝ) T _ _ _ _ _ _ _ π PH δ hπ hδs yc _ _ _ _ hycr hyc st.1 st.2.1 st.2.2.1 st.2.2.2
    have hNp : (0 : ℝ) < N := by linarith
    have hx0 : x 0 - gridPt (2 ^ n - 1) qq 0 = (2 * (Z0 - M0) - 1) / N := by
      rw [gp0, Ncast, hZ0]; unfold Zc; simp only [hqq]; rw [← hN]; push_cast; field_simp; ring
    have hx1 : x 1 - gridPt (2 ^ n - 1) qq 1 = (2 * (Z1 - M1) - 1) / N := by
      rw [gp1, Ncast, hZ1]; unfold Zc; simp only [hqq]; rw [← hN]; push_cast; field_simp; ring
    set Q := base + P0 n m B + m with hQ
    set gq : ℝ := (Γ : ℝ) * 2 ^ (n + 2) / (2 ^ n - 1) with hgq
    have hmesa : mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) qq)
        (fun d => circA n m B qq + kap n m Γ B π base E0 E1 c qq d) (circG n m B qq) x =
        min (yc + (muv π Q 0 + π (Q + 17) + c))
          (min (yc - Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (-gq * E0 + π Q) + (muv π Q 1 + π (Q + 17) + c))
          (min (yc - Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (-gq * E1 + π (Q + 1)) +
              (muv π Q 2 + π (Q + 17) + c))
          (min (yc + Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (gq * E0 + π (Q + 2)) +
              (muv π Q 3 + π (Q + 17) + c))
          (yc + Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (gq * E1 + π (Q + 3)) +
              (muv π Q 4 + π (Q + 17) + c))))) := by
      unfold mesa mPc mPr mPt mPl mPb kap stOff
      rw [hx0, hx1, Ncast, ← hgq, ← hN]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
      rw [hycd]; simp only [← hQ]
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1 <;> ring
    rw [← hN] at hPhi
    have hμ : ∀ d, |muv π Q d + π (Q + 17) + c| ≤ θ := by
      intro d
      have := abs_le.mp (muv_bound π Q δ hπ d)
      apply abs_le.mpr; constructor <;> linarith [hp (Q + 17)]
    have hΦμ : 4 / 3 * T (Q + 18) - 1 / 6 + (π (Q + 17) + c) =
        min (yc + (muv π Q 0 + π (Q + 17) + c))
          (min (clip (yc - Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (-gq * E0 + π Q)) + (muv π Q 1 + π (Q + 17) + c))
          (min (clip (yc - Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (-gq * E1 + π (Q + 1))) +
              (muv π Q 2 + π (Q + 17) + c))
          (min (clip (yc + Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (gq * E0 + π (Q + 2))) +
              (muv π Q 3 + π (Q + 17) + c))
          (clip (yc + Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (gq * E1 + π (Q + 3))) +
              (muv π Q 4 + π (Q + 17) + c))))) := by
      rw [hPhi, min5_add]
      congr 1; · ring
      congr 1; · ring
      congr 1; · ring
      congr 1 <;> ring
    have MA := mesa_alg5 yc (yc - Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (-gq * E0 + π Q))
      (yc - Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (-gq * E1 + π (Q + 1)))
      (yc + Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (gq * E0 + π (Q + 2)))
      (yc + Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (gq * E1 + π (Q + 3)))
      _ _ _ _ _ θ (hμ 0) (hμ 1) (hμ 2) (hμ 3) (hμ 4)
    rw [← hΦμ, ← hmesa] at MA
    have hOle : T (Q + 19) ≤ max 0 (4 / 3 * T (Q + 18) - 1 / 6 + π (Q + 17)) := by
      rw [hO]
      refine le_trans (clip_le_max _) (max_le_max le_rfl ?_)
      linarith
    refine ⟨by rw [hO]; exact clip_nonneg _, ?_, ?_⟩
    · by_cases hcase : T (Q + 19) + c ≤ θ
      · exact Or.inl hcase
      · right
        refine ⟨qq, by simp [hqq], by simp [hqq]; omega, ?_⟩
        push Not at hcase
        rcases le_total 0 (4 / 3 * T (Q + 18) - 1 / 6 + π (Q + 17)) with h0 | h0
        · rw [max_eq_right h0] at hOle
          rcases le_total (mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) qq)
            (fun d => circA n m B qq + kap n m Γ B π base E0 E1 c qq d) (circG n m B qq) x) θ with h1 | h1
          · rw [max_eq_right h1] at MA; linarith
          · rw [max_eq_left h1] at MA; linarith
        · rw [max_eq_left h0] at hOle; linarith
    · intro q hq1 hq2 hd hl hu
      obtain ⟨c0', c1', e0, e1⟩ := near_q n hn x hx σ q hq1 hq2 hd
      simp only [← hZ0, ← hZ1] at c0' c1' e0 e1
      rw [← hM0] at e0
      rw [← hM1] at e1
      have hqe : q = qq := by
        rw [hqq]; ext
        · simp only; omega
        · simp only; omega
      subst hqe
      have a0 := cl0 c0'
      have a1 := cl1 c1'
      have hBdz : T (base + 2 * XL n) = 0 := by
        rw [hBd0, a0, a1]; apply clip_lo; linarith [hp (σ * SL n m B + 2 * XL n)]
      have hOe : T (Q + 19) = clip (4 / 3 * T (Q + 18) - 1 / 6 + π (Q + 17)) := by
        rw [hO, hBdz]; congr 1; ring
      have MAE := mesa_alg5_eq yc (yc - Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (-gq * E0 + π Q))
          (yc - Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (-gq * E1 + π (Q + 1)))
          (yc + Γ * (2 * (Z0 - M0) - 1) / N + Γ / (2 * N) + (gq * E0 + π (Q + 2)))
          (yc + Γ * (2 * (Z1 - M1) - 1) / N + Γ / (2 * N) + (gq * E1 + π (Q + 3)))
          _ _ _ _ _ θ (hμ 0) (hμ 1) (hμ 2) (hμ 3) (hμ 4)
        (by rw [← hmesa]; exact hl) (by rw [← hmesa]; exact hu)
      rw [← hΦμ, ← hmesa] at MAE
      rw [hOe, clip_eq' (s := mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) qq)
            (fun d => circA n m B qq + kap n m Γ B π base E0 E1 c qq d) (circG n m B qq) x - c)
          (by linarith) (by linarith) (by linarith)]
      ring
  ·
    have a0n : 0 ≤ T (base + 6 * (n - 1)) := by
      by_cases h0 : OkE n Z0 (n - 1)
      · exact (ER0.1 h0).2.2.1
      · linarith [ER0.2 h0]
    have a1n : 0 ≤ T (base + XL n + 6 * (n - 1)) := by
      by_cases h1 : OkE n Z1 (n - 1)
      · exact (ER1.1 h1).2.2.1
      · linarith [ER1.2 h1]
    have dsum : 3 / 4 - 2 * δ ≤ T (base + 6 * (n - 1)) + T (base + XL n + 6 * (n - 1)) := by
      rcases not_and_or.mp hok with h | h
      · linarith [ER0.2 h]
      · linarith [ER1.2 h]
    have Bdl : 5 / 8 - 3 * δ ≤ T (base + 2 * XL n) := by
      rw [hBd0]
      refine le_trans ?_ (clip_ge_min _ (by linarith [hp (σ * SL n m B + 2 * XL n)]))
      exact le_min (by linarith) (by linarith [hp (σ * SL n m B + 2 * XL n)])
    have hO0 : T (base + P0 n m B + m + 19) = 0 := by
      rw [hO]; apply clip_lo; linarith [hp (base + P0 n m B + m + 17)]
    rw [hO0]
    refine ⟨le_rfl, Or.inl (by linarith), ?_⟩
    intro q hq1 hq2 hd _ _
    obtain ⟨c0, c1, _, _⟩ := near_q n hn x hx σ q hq1 hq2 hd
    exact absurd ⟨clean_ok _ _ _ c0, clean_ok _ _ _ c1⟩ hok

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25 NetworkEquilibriumCLS.LinearNash.FGHS25.TLB NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem solution (n m : ℕ) (Γ : ℚ) (B : ConstrSOSP.Circuit) (hB : B.WF) (hn : 1 ≤ n) (h2n : 2 * n ≤ B.n)
    (h5m : 5 * m ≤ B.n) (hΓ : 0 ≤ (Γ : ℝ))
    (hA : ∀ q : GQ n, 0.45 ≤ circA n m B q ∧ circA n m B q ≤ 0.55)
    (hG : ∀ q i, |circG n m B q i| ≤ 1 / 100)
    (π : ℕ → ℝ) (δ θ : ℝ) (hπ : ∀ k, |π k| ≤ δ) (hθ : θ ≤ 1 / 1000)
    (hδ1 : 2 ^ (n + 7) * ((n + m + 10) * δ) ≤ 1 / 1000)
    (hδ2 : (8 * (Γ : ℝ) * n + 200 * (n + m + 10)) * δ ≤ θ)
    (σ : ℕ) (hσ : σ < 4) (c : ℝ) (hc : |c| ≤ 4 * δ) (E0 E1 : ℝ) (hE0b : |E0| ≤ n * δ) (hE1b : |E1| ≤ n * δ)
    (hE0 : ExtRes n 0 ((σ % 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v) (2 + σ * SL n m B) δ E0)
    (hE1 : ExtRes n 1 ((σ / 2 : ℕ) : ℝ) (fun y v => tv (tlBuild n m Γ B) π y v)
      (2 + σ * SL n m B + XL n) δ E1)
    (x : Fin 2 → ℝ) (hx : InCube x) :
    0 ≤ tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) ∧
    (tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c ≤ θ ∨
      ∃ q : GQ n, q.1.val % 2 = σ % 2 ∧ q.2.val % 2 = σ / 2 ∧
        tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c ≤
          mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x) ∧
    (∀ q : GQ n, q.1.val % 2 = σ % 2 → q.2.val % 2 = σ / 2 →
      dInf x (gridPt (2 ^ n - 1) q) < 3 / (4 * ((2 ^ n - 1 : ℕ) : ℝ)) →
      2 * θ ≤ mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x →
      mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x
        ≤ 1 - θ →
      tv (tlBuild n m Γ B) π x (2 + σ * SL n m B + SL n m B - 1) + c =
        mesa (1 / ((2 ^ n - 1 : ℕ) : ℝ)) Γ (gridPt (2 ^ n - 1) q)
            (fun d => circA n m B q + kap n m Γ B π (2 + σ * SL n m B) E0 E1 c q d) (circG n m B q) x) :=
  NetworkEquilibriumCLS.LinearNash.FGHS25.LC.slot_x n m Γ B hB hn h2n h5m hΓ hA hG π δ θ hπ hθ hδ1 hδ2 σ hσ c hc E0 E1 hE0b hE1b hE0 hE1 x hx
