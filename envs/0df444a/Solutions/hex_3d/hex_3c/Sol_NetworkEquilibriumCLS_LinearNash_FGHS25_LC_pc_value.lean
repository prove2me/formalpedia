-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.LC.pc_value
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:26:30.666848+00:00
-- url     : https://prove2.me/submissions/7e505140-f10a-4fd1-ac0f-5bf6894557d0

import Definitions.hex_e7.hex_76.Def_NetworkEquilibriumCLS_LinearNash_FGHS25TL
import Mathlib
import Definitions.hex_2e.hex_11.Def_NetworkEquilibriumCLS_LinearNash_LinearKKT2D
import Definitions.hex_3f.hex_3c.Def_ConstrSOSP_Circuit_eval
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

set_option maxHeartbeats 3000000 in

theorem pc_value (n m : ℕ) (hn : 1 ≤ n) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) (H : PieceHyp n m Γ V P S0f S1f v0 v1 bd abit π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ)
    (hδ : (m + 2) * δ ≤ 1 / 1000)
    (G0 G1 C0 C1 U0 U1 R0 R1 c0 c1 : ℝ) (ab : ℕ → Bool)
    (hG0 : |G0| ≤ 1 / 100) (hG1 : |G1| ≤ 1 / 100) (hC0 : |C0| ≤ 1 / 100) (hC1 : |C1| ≤ 1 / 100)
    (hc0 : |c0| ≤ 1 / 100) (hc1 : |c1| ≤ 1 / 100) (hR0 : 0 ≤ R0 ∧ R0 ≤ 1) (hR1 : 0 ≤ R1 ∧ R1 ≤ 1)
    (hU0 : U0 = 3 / 8 + R0 / 4 + c0) (hU1 : U1 = 3 / 8 + R1 / 4 + c1)
    (hS0 : V S0f = 1 / 2 + G0 * (U0 - 1 / 2) + C0) (hS1 : V S1f = 1 / 2 + G1 * (U1 - 1 / 2) + C1)
    (hab : ∀ k, k < m → V (abit k) = bv (ab k))
    (ha : 0.45 ≤ ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) ∧
      ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) ≤ 0.55) :
    V (P + m + 1) = G0 * (2 * R0 - 1) / (2 ^ n - 1) + G1 * (2 * R1 - 1) / (2 ^ n - 1) +
      ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) +
      (2 * (4 / (2 ^ n - 1) * (G0 * c0 + C0 + G1 * c1 + C1) + π (P - 2) +
        ∑ k ∈ Finset.range m, π (P + k - 1)) + π (P + m - 1)) := by
  have hpb : ∀ k, -δ ≤ π k ∧ π k ≤ δ := fun k => abs_le.mp (hπ k)
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) (hπ 0)
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hδs : δ ≤ 1 / 1000 := by
    have := le_of_mul_le' (k := 1) (by linarith) hδ0 hδ; linarith
  have hN : (1 : ℝ) ≤ 2 ^ n - 1 := by
    have : (2:ℝ) ≤ 2 ^ n := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    linarith
  set N : ℝ := 2 ^ n - 1 with hNdef
  have hNp : 0 < N := by linarith
  set Q := G0 * (U0 - 1 / 2) + C0 + G1 * (U1 - 1 / 2) + C1 with hQ
  have hQb : |Q| ≤ 1 / 20 := by
    have e0 : |U0 - 1 / 2| ≤ 1 := by rw [hU0]; apply abs_le_of <;> linarith [abs_le.mp hc0]
    have e1 : |U1 - 1 / 2| ≤ 1 := by rw [hU1]; apply abs_le_of <;> linarith [abs_le.mp hc1]
    have f0 : |G0 * (U0 - 1 / 2)| ≤ 1 / 100 := by simpa using abs_mul_le' hG0 e0 (by norm_num)
    have f1 : |G1 * (U1 - 1 / 2)| ≤ 1 / 100 := by simpa using abs_mul_le' hG1 e1 (by norm_num)
    apply abs_le_of <;> linarith [abs_le.mp f0, abs_le.mp f1, abs_le.mp hC0, abs_le.mp hC1]
  have h4Q : |4 / N * Q| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have := mul_le_mul (four_div_le hN) hQb (abs_nonneg Q) (by norm_num)
    linarith
  have hW : V P = 1 / 4 + 4 / N * Q + π (P - 2) := by
    rw [H.W, hS0, hS1]
    apply clip_eq' (by rw [hQ]; ring) <;> linarith [abs_le.mp h4Q, hpb (P - 2)]
  set a := ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) with ha_def
  have hpre : ∀ k, k ≤ m → 0 ≤ ∑ k' ∈ Finset.range k, bv (ab k') / 2 ^ (k' + 2) ∧
      ∑ k' ∈ Finset.range k, bv (ab k') / 2 ^ (k' + 2) ≤ a / 2 := by
    intro k hk
    have e : ∀ k'', ∑ k' ∈ Finset.range k'', bv (ab k') / 2 ^ (k' + 2) =
        (1 / 2) * ∑ k' ∈ Finset.range k'', bv (ab k') / 2 ^ (k' + 1) := by
      intro k''; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
    rw [e]
    constructor
    · apply mul_nonneg (by norm_num); apply Finset.sum_nonneg; intro i _; exact div_nonneg (bv_nn _) (by positivity)
    · have : ∑ k' ∈ Finset.range k, bv (ab k') / 2 ^ (k' + 1) ≤ a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
          (fun i _ _ => div_nonneg (bv_nn _) (by positivity))
      linarith
  have hπs : ∀ k, k ≤ m → |∑ k' ∈ Finset.range k, π (P + k' - 1)| ≤ k * δ := by
    intro k _
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc _ ≤ ∑ k' ∈ Finset.range k, δ := Finset.sum_le_sum (fun i _ => hπ _)
      _ = k * δ := by simp
  have hchain : ∀ k, k ≤ m → V (P + k) = V P + ∑ k' ∈ Finset.range k, bv (ab k') / 2 ^ (k' + 2) +
      ∑ k' ∈ Finset.range k, π (P + k' - 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ihk := ih (by omega)
      rw [show P + (k + 1) = P + 1 + k by ring, H.Sa k (by omega), hab k (by omega), ihk]
      have h1 := hpre (k + 1) hk
      have h2 := abs_le.mp (hπs (k + 1) hk)
      have hk' : ((k + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hk
      have hkδ : ((k + 1 : ℕ) : ℝ) * δ ≤ 1 / 1000 := le_of_mul_le' (by linarith) hδ0 hδ
      rw [hW]
      apply clip_eq' (by rw [Finset.sum_range_succ, Finset.sum_range_succ]; ring) <;>
        linarith [abs_le.mp h4Q, hpb (P - 2), hpb (P + k - 1), ha.1, ha.2, h1.1, h1.2, h2.1, h2.2]
  have hm' := hchain m le_rfl
  have h1 := hpre m le_rfl
  have h2 := abs_le.mp (hπs m le_rfl)
  rw [H.Pc, hm', hW]
  have hsplit : ∑ k' ∈ Finset.range m, bv (ab k') / 2 ^ (k' + 2) = a / 2 := by
    rw [ha_def, Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; rw [pow_succ]; ring
  rw [hsplit]
  have hQe : 4 / N * Q = 4 / N * (G0 * (3 / 8 + R0 / 4 + c0 - 1 / 2) + C0 + G1 * (3 / 8 + R1 / 4 + c1 - 1 / 2) + C1) := by
    rw [hQ, hU0, hU1]
  have hmδ : (m : ℝ) * δ ≤ 1 / 1000 := le_of_mul_le' (by linarith) hδ0 hδ
  have hNi : 1 / N ≤ 1 := by rw [div_le_one hNp]; exact hN
  have b0 : |G0 * (2 * R0 - 1) / N| ≤ 1 / 100 := frac_small hG0 hR0 hN
  have b1 : |G1 * (2 * R1 - 1) / N| ≤ 1 / 100 := frac_small hG1 hR1 hN
  have b2 : |4 / N * (G0 * c0 + C0 + G1 * c1 + C1)| ≤ 1 / 5 := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have : |G0 * c0 + C0 + G1 * c1 + C1| ≤ 1 / 20 := by
      have f0 : |G0 * c0| ≤ 1 / 100 := by simpa using abs_mul_le' hG0 (le_trans hc0 (by norm_num : (1:ℝ)/100 ≤ 1)) (by norm_num)
      have f1 : |G1 * c1| ≤ 1 / 100 := by simpa using abs_mul_le' hG1 (le_trans hc1 (by norm_num : (1:ℝ)/100 ≤ 1)) (by norm_num)
      apply abs_le_of <;> linarith [abs_le.mp f0, abs_le.mp f1, abs_le.mp hC0, abs_le.mp hC1]
    have := mul_le_mul (four_div_le hN) this (abs_nonneg _) (by norm_num)
    linarith
  apply clip_eq'
  · rw [hQe]; field_simp; ring
  · linarith [abs_le.mp b0, abs_le.mp b1, abs_le.mp b2, hpb (P - 2), hpb (P + m - 1), ha.1, ha.2, h2.1, h2.2]
  · linarith [abs_le.mp b0, abs_le.mp b1, abs_le.mp b2, hpb (P - 2), hpb (P + m - 1), ha.1, ha.2, h2.1, h2.2]

theorem steep (n m : ℕ) (hn : 1 ≤ n) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) (H : PieceHyp n m Γ V P S0f S1f v0 v1 bd abit π) (yc R0 R1 E0 E1 : ℝ)
    (hc : V (P + m + 1) = yc) (h0 : V v0 = 1 / 4 + R0 / 2 ^ (n + 1) + E0)
    (h1 : V v1 = 1 / 4 + R1 / 2 ^ (n + 1) + E1) :
    V (P + m + 2) = clip (yc - Γ * (2 * R0 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (-(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * E0 + π (P + m))) ∧
    V (P + m + 3) = clip (yc - Γ * (2 * R1 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (-(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * E1 + π (P + m + 1))) ∧
    V (P + m + 4) = clip (yc + Γ * (2 * R0 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E0 + π (P + m + 2))) ∧
    V (P + m + 5) = clip (yc + Γ * (2 * R1 - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) +
      (Γ * 2 ^ (n + 2) / (2 ^ n - 1) * E1 + π (P + m + 3))) := by
  have hN : (2:ℝ) ^ n - 1 ≠ 0 := by
    have : (2:ℝ) ≤ 2 ^ n := by
      calc (2:ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
    intro h; linarith
  have e : (2:ℝ) ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
  have e' : (2:ℝ) ^ (n + 1) = 2 * 2 ^ n := by rw [pow_add]; ring
  have k : ∀ R E : ℝ, -(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * (1 / 4 + R / 2 ^ (n + 1) + E) +
      (Γ * (2 ^ n + 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1))) =
      - Γ * (2 * R - 1) / (2 ^ n - 1) + Γ / (2 * (2 ^ n - 1)) + -(Γ * 2 ^ (n + 2) / (2 ^ n - 1)) * E := by
    intro R E
    rw [e, e']
    have : (2:ℝ) ^ n ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [H.Pr, hc, h0]; congr 1; linear_combination k R0 E0
  · rw [H.Pt, hc, h1]; congr 1; linear_combination k R1 E1
  · rw [H.Pl, hc, h0]; congr 1; linear_combination (-1 : ℝ) * k R0 E0 + 2 * Γ / (2 * (2 ^ n - 1))
  · rw [H.Pb, hc, h1]; congr 1; linear_combination (-1 : ℝ) * k R1 E1 + 2 * Γ / (2 * (2 ^ n - 1))

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

namespace NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash

theorem min_gadget (u v π1 π2 : ℝ) (hu : 1 / 16 ≤ u ∧ u ≤ 15 / 16) (hv : 1 / 16 ≤ v ∧ v ≤ 15 / 16)
    (h1 : |π1| ≤ 1 / 1000) (h2 : |π2| ≤ 1 / 1000) :
    clip (1 * u + (-1) * clip (1 * u + (-1) * v + 0 + π1) + 0 + π2) = min (u + π2) (v - π1 + π2) := by
  have a1 := abs_le.mp h1; have a2 := abs_le.mp h2
  by_cases h : u - v + π1 ≤ 0
  · rw [clip_lo (1 * u + (-1) * v + 0 + π1) (by linarith), min_eq_left (by linarith)]
    exact clip_eq' (by ring) (by linarith) (by linarith)
  · push Not at h
    rw [clip_eq' (r := 1 * u + (-1) * v + 0 + π1) (s := u - v + π1) (by ring) h.le (by linarith),
      min_eq_right (by linarith)]
    exact clip_eq' (by ring) (by linarith) (by linarith)

theorem min_rng {a b lo hi : ℝ} (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    lo ≤ min a b ∧ min a b ≤ hi := ⟨le_min ha.1 hb.1, le_trans (min_le_left _ _) ha.2⟩

theorem aff_min' (x y : ℝ) {k : ℝ} (c : ℝ) (hk : 0 ≤ k) : k * min x y + c = min (k * x + c) (k * y + c) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (by nlinarith)]
  · rw [min_eq_right h, min_eq_right (by nlinarith)]

theorem min_aff_eq {x y X Y k c : ℝ} (hk : 0 ≤ k) (hX : k * x + c = X) (hY : k * y + c = Y) :
    k * min x y + c = min X Y := by
  rw [aff_min' _ _ _ hk, hX, hY]

theorem aff_min (x y : ℝ) {k : ℝ} (hk : 0 ≤ k) (c d : ℝ) : k * min x y - c + d = min (k * x - c + d) (k * y - c + d) := by
  rw [show k * min x y - c + d = k * min x y + (d - c) by ring, aff_min' _ _ _ hk]; congr 1 <;> ring

theorem piece_min (n m : ℕ) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) (H : PieceHyp n m Γ V P S0f S1f v0 v1 bd abit π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ)
    (hδ : δ ≤ 1 / 1000) (yc yr yt yl yb : ℝ) (hyc : 0.3 ≤ yc ∧ yc ≤ 0.7)
    (hc : V (P + m + 1) = yc) (hr : V (P + m + 2) = clip yr) (ht : V (P + m + 3) = clip yt)
    (hl : V (P + m + 4) = clip yl) (hb : V (P + m + 5) = clip yb) :
    4 / 3 * V (P + m + 18) - 1 / 6 = min (yc + muv π (P + m) 0) (min (clip yr + muv π (P + m) 1)
      (min (clip yt + muv π (P + m) 2) (min (clip yl + muv π (P + m) 3) (clip yb + muv π (P + m) 4)))) := by
  have hp := fun k => abs_le.mp (hπ k)
  have hpk : ∀ k, |π k| ≤ 1 / 1000 := fun k => le_trans (hπ k) hδ
  set Q := P + m with hQ
  have hrs : ∀ j, j < 4 → ∀ y, V (Q + 2 + j) = clip y → V (Q + 7 + j) = 1 / 8 + 3 / 4 * clip y + π (Q + 5 + j) := by
    intro j hj y hy
    rw [H.rs j hj, hy]
    have := clip_nonneg y; have := clip_le_one y
    exact clip_eq' (by ring) (by linarith [hp (Q + 5 + j)]) (by linarith [hp (Q + 5 + j)])
  have rc : V (Q + 6) = 1 / 8 + 3 / 4 * yc + π (Q + 4) := by
    rw [H.rc, hc]; exact clip_eq' (by ring) (by linarith [hp (Q + 4)]) (by linarith [hp (Q + 4)])
  have rr := hrs 0 (by norm_num) yr hr
  have rt := hrs 1 (by norm_num) yt ht
  have rl := hrs 2 (by norm_num) yl hl
  have rb := hrs 3 (by norm_num) yb hb
  simp only [Nat.add_zero] at rr rt rl rb
  have cr := clip_nonneg yr; have cr' := clip_le_one yr
  have ct := clip_nonneg yt; have ct' := clip_le_one yt
  have cl := clip_nonneg yl; have cl' := clip_le_one yl
  have cb := clip_nonneg yb; have cb' := clip_le_one yb
  have g : ∀ j, j < 4 → (1 / 16 ≤ V (Q + 9 - j) ∧ V (Q + 9 - j) ≤ 15 / 16) →
      (1 / 16 ≤ V (Q + 10 + 2 * j) ∧ V (Q + 10 + 2 * j) ≤ 15 / 16) →
      V (Q + 12 + 2 * j) = min (V (Q + 9 - j) + π (Q + 10 + 2 * j))
      (V (Q + 10 + 2 * j) - π (Q + 9 + 2 * j) + π (Q + 10 + 2 * j)) := by
    intro j hj hu hv
    rw [H.mo j hj, H.mw j hj]
    exact min_gadget _ _ _ _ hu hv (hpk _) (hpk _)
  have pp := fun k => abs_le.mp (hpk k)
  have rg : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → ∀ k, 1 / 8 - 1 / 1000 ≤ 1 / 8 + 3 / 4 * x + π k ∧
      1 / 8 + 3 / 4 * x + π k ≤ 7 / 8 + 1 / 1000 := fun x h0 h1 k => ⟨by linarith [pp k], by linarith [pp k]⟩
  have Rr := rr ▸ rg _ cr cr' (Q + 5)
  have Rt := rt ▸ rg _ ct ct' (Q + 6)
  have Rl := rl ▸ rg _ cl cl' (Q + 7)
  have Rb := rb ▸ rg _ cb cb' (Q + 8)
  have Rc : 1 / 8 - 1 / 1000 ≤ V (Q + 6) ∧ V (Q + 6) ≤ 7 / 8 + 1 / 1000 := by
    rw [rc]; norm_num at hyc; constructor <;> linarith [pp (Q + 4)]
  have g0 := g 0 (by norm_num)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.sub_zero] at g0
  have g0' := g0 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have B12 : 1 / 8 - 3 / 1000 ≤ V (Q + 12) ∧ V (Q + 12) ≤ 7 / 8 + 3 / 1000 := by
    rw [g0']; exact min_rng ⟨by linarith [pp (Q + 10)], by linarith [pp (Q + 10)]⟩
      ⟨by linarith [pp (Q + 9), pp (Q + 10)], by linarith [pp (Q + 9), pp (Q + 10)]⟩
  have g1 := g 1 (by norm_num)
  simp only [show Q + 9 - 1 = Q + 8 by omega, show Q + 10 + 2 * 1 = Q + 12 by ring,
    show Q + 12 + 2 * 1 = Q + 14 by ring, show Q + 9 + 2 * 1 = Q + 11 by ring] at g1
  have g1' := g1 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have B14 : 1 / 8 - 5 / 1000 ≤ V (Q + 14) ∧ V (Q + 14) ≤ 7 / 8 + 5 / 1000 := by
    rw [g1']; exact min_rng ⟨by linarith [pp (Q + 12)], by linarith [pp (Q + 12)]⟩
      ⟨by linarith [pp (Q + 11), pp (Q + 12)], by linarith [pp (Q + 11), pp (Q + 12)]⟩
  have g2 := g 2 (by norm_num)
  simp only [show Q + 9 - 2 = Q + 7 by omega, show Q + 10 + 2 * 2 = Q + 14 by ring,
    show Q + 12 + 2 * 2 = Q + 16 by ring, show Q + 9 + 2 * 2 = Q + 13 by ring] at g2
  have g2' := g2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have B16 : 1 / 8 - 7 / 1000 ≤ V (Q + 16) ∧ V (Q + 16) ≤ 7 / 8 + 7 / 1000 := by
    rw [g2']; exact min_rng ⟨by linarith [pp (Q + 14)], by linarith [pp (Q + 14)]⟩
      ⟨by linarith [pp (Q + 13), pp (Q + 14)], by linarith [pp (Q + 13), pp (Q + 14)]⟩
  have g3 := g 3 (by norm_num)
  simp only [show Q + 9 - 3 = Q + 6 by omega, show Q + 10 + 2 * 3 = Q + 16 by ring,
    show Q + 12 + 2 * 3 = Q + 18 by ring, show Q + 9 + 2 * 3 = Q + 15 by ring] at g3
  have g3' := g3 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have h12 : 4 / 3 * V (Q + 12) + (-1 / 6 + 4 / 3 * (- π (Q + 11) + π (Q + 12) - π (Q + 13) + π (Q + 14) -
      π (Q + 15) + π (Q + 16))) = min (clip yl + muv π Q 3) (clip yb + muv π Q 4) := by
    rw [g0']
    refine min_aff_eq (by norm_num) ?_ ?_
    · rw [rl]; simp [muv]; ring
    · rw [rb]; simp [muv]; ring
  have h14 : 4 / 3 * V (Q + 14) + (-1 / 6 + 4 / 3 * (- π (Q + 13) + π (Q + 14) -
      π (Q + 15) + π (Q + 16))) = min (clip yt + muv π Q 2) (min (clip yl + muv π Q 3) (clip yb + muv π Q 4)) := by
    rw [g1']
    refine min_aff_eq (by norm_num) ?_ ?_
    · rw [rt]; simp [muv]; ring
    · rw [← h12]; ring
  have h16 : 4 / 3 * V (Q + 16) + (-1 / 6 + 4 / 3 * (- π (Q + 15) + π (Q + 16))) =
      min (clip yr + muv π Q 1) (min (clip yt + muv π Q 2) (min (clip yl + muv π Q 3) (clip yb + muv π Q 4))) := by
    rw [g2']
    refine min_aff_eq (by norm_num) ?_ ?_
    · rw [rr]; simp [muv]; ring
    · rw [← h14]; ring
  rw [show 4 / 3 * V (Q + 18) - 1 / 6 = 4 / 3 * V (Q + 18) + (-1 / 6) by ring, g3']
  refine min_aff_eq (by norm_num) ?_ ?_
  · rw [rc]; simp [muv]; ring
  · rw [← h16]; ring

end NetworkEquilibriumCLS.LinearNash.FGHS25.LC

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25 NetworkEquilibriumCLS.LinearNash.FGHS25.TLB NetworkEquilibriumCLS.LinearNash.FGHS25.LC

theorem solution (n m : ℕ) (hn : 1 ≤ n) (Γ : ℝ) (V : ℕ → ℝ) (P S0f S1f v0 v1 bd : ℕ) (abit : ℕ → ℕ)
    (π : ℕ → ℝ) (H : PieceHyp n m Γ V P S0f S1f v0 v1 bd abit π) (δ : ℝ) (hπ : ∀ k, |π k| ≤ δ)
    (hδ : (m + 2) * δ ≤ 1 / 1000)
    (G0 G1 C0 C1 U0 U1 R0 R1 c0 c1 : ℝ) (ab : ℕ → Bool)
    (hG0 : |G0| ≤ 1 / 100) (hG1 : |G1| ≤ 1 / 100) (hC0 : |C0| ≤ 1 / 100) (hC1 : |C1| ≤ 1 / 100)
    (hc0 : |c0| ≤ 1 / 100) (hc1 : |c1| ≤ 1 / 100) (hR0 : 0 ≤ R0 ∧ R0 ≤ 1) (hR1 : 0 ≤ R1 ∧ R1 ≤ 1)
    (hU0 : U0 = 3 / 8 + R0 / 4 + c0) (hU1 : U1 = 3 / 8 + R1 / 4 + c1)
    (hS0 : V S0f = 1 / 2 + G0 * (U0 - 1 / 2) + C0) (hS1 : V S1f = 1 / 2 + G1 * (U1 - 1 / 2) + C1)
    (hab : ∀ k, k < m → V (abit k) = bv (ab k))
    (ha : 0.45 ≤ ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) ∧
      ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) ≤ 0.55) :
    V (P + m + 1) = G0 * (2 * R0 - 1) / (2 ^ n - 1) + G1 * (2 * R1 - 1) / (2 ^ n - 1) +
      ∑ k ∈ Finset.range m, bv (ab k) / 2 ^ (k + 1) +
      (2 * (4 / (2 ^ n - 1) * (G0 * c0 + C0 + G1 * c1 + C1) + π (P - 2) +
        ∑ k ∈ Finset.range m, π (P + k - 1)) + π (P + m - 1)) :=
  NetworkEquilibriumCLS.LinearNash.FGHS25.LC.pc_value n m hn Γ V P S0f S1f v0 v1 bd abit π H δ hπ hδ G0 G1 C0 C1 U0 U1 R0 R1 c0 c1 ab hG0 hG1 hC0 hC1 hc0 hc1 hR0 hR1 hU0 hU1 hS0 hS1 hab ha
