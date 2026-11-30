-- Prove2me | Definitions.hex_47.hex_d5.Def_LinearSetReconciliation327_Main_ZR_Calls1
-- name    : LinearSetReconciliation327_Main_ZR_Calls1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:18:48.834379+00:00
-- url     : https://prove2.me/theorems/47d5b7e5-d147-5f85-b0d2-69b2274e8b31
-- title:
--   Theorem 6.5 library chunk Calls1
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_d1.hex_f8.Def_LinearSetReconciliation327_Main_ZR_Base

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
def vbOf (E : RAMEnv) : ℕ := E.det dVB % 2 ^ E.W
def cfgOf (E : RAMEnv) : ℕ := E.det dCfg % 2 ^ E.W
def fpCell (E : RAMEnv) : ℕ := vbOf E + 2
def Fresh (m : ℕ → ℕ) (f : ℕ) : Prop := ∀ x, f ≤ x → m x = 0
def embedBlock {M Mb : ℕ} (bo : ℕ) (v : Fin Mb → ZMod 2) : Fin M → ZMod 2 :=
  fun p => if h : bo ≤ p.val ∧ p.val < bo + Mb then v ⟨p.val - bo, by omega⟩ else 0
def callK : ℕ := 5000
structure CallCtx (E : RAMEnv) (M : ℕ) (m : ℕ → ℕ) : Prop where
  W_ge : 8 ≤ E.W
  cfg_eq : cfgOf E = vbOf E + 128
  payload : wordsOf E.W M + 2 ≤ vbOf E
  fp_ge : vbOf E + 4096 ≤ m (fpCell E)
  fresh : Fresh m (m (fpCell E))
  M_lt : M + E.W ≤ 2 ^ E.W
  hTW : E.det dTW % 2 ^ E.W = E.W
structure TplOK (E : RAMEnv) (M : ℕ) (m : ℕ → ℕ) (t : Tpl) : Prop where
  Wc_pos : 1 ≤ t.Wc
  Wc_le : t.Wc + 2 ≤ E.W
  vsize_ge : 2 ^ t.Wc + 1 ≤ t.vsize
  RS_ge : t.vsize + 2 * t.pw ≤ t.RS
  room : m (fpCell E) + t.RS + 64 < 2 ^ E.W
  fuel_lt : t.fuelDec < 2 ^ E.W ∧ t.fuelUp < 2 ^ E.W
  det_lt : t.detBase + 2 ^ t.Wc < 2 ^ E.W
  perm_le : t.permOff + t.permCnt < 2 ^ E.W
  coeff_le : t.coeffOff + t.coeffCnt < 2 ^ E.W
  pw_le : t.pw ≤ t.vsize
  pw_eq : t.pw = wordsOf t.Wc t.Mb
  block : t.bo + t.Mb ≤ M
def tplCfg (t : Tpl) (S fuel : ℕ) : Cfg :=
  ⟨t.Wc, fuel, S, t.pw, t.bo, t.Mb, t.detBase, t.permOff, t.permCnt, t.coeffOff, t.coeffCnt,
    t.vsize⟩
open Finset
theorem cl_bits_sum_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega
theorem cl_bits_sum_bit (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w k : ℕ) (hk : k < w) :
    (∑ k' ∈ range w, f k' * 2 ^ k') / 2 ^ k % 2 = f k := by
  induction w with
  | zero => omega
  | succ w ih =>
    rw [sum_range_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
    · have e : f w * 2 ^ w = 2 ^ k * (f w * 2 ^ (w - k)) := by
        rw [show w = k + (w - k) by omega, pow_add]; simp only [Nat.add_sub_cancel_left]; ring
      rw [e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.add_mod, ih hk]
      have : f w * 2 ^ (w - k) % 2 = 0 := by
        rw [Nat.mul_mod, show 2 ^ (w - k) % 2 = 0 from by
          rw [Nat.two_pow_mod_two_eq_zero]; omega]; simp
      rw [this, Nat.add_zero]
      have := hf k; omega
    · subst hk
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
        Nat.div_eq_of_lt (cl_bits_sum_lt f hf k), Nat.zero_add]
      have := hf k; omega
theorem cl_zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem cl_zmod2_val_le (u : ZMod 2) : u.val ≤ 1 := by
  rcases cl_zmod2_cases u with h | h <;> subst h <;> decide
def clBit (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) : ℕ :=
  if h : a * W + k < M then (y ⟨a * W + k, h⟩).val else 0
theorem clBit_le (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) : clBit W y a k ≤ 1 := by
  unfold clBit; split_ifs
  · exact cl_zmod2_val_le _
  · omega
theorem cl_packMem_eq (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a = ∑ k ∈ range W, clBit W y a k * 2 ^ k := by
  have hg : ∀ k ∈ range W, clBit W y a k * 2 ^ k =
      (if h : a * W + k < M then (if y ⟨a * W + k, h⟩ = 1 then 2 ^ k else 0) else 0) := by
    intro k _
    unfold clBit
    split_ifs with h1 h2
    · rw [h2, show ZMod.val (1 : ZMod 2) = 1 from rfl, one_mul]
    · rcases cl_zmod2_cases (y ⟨a * W + k, h1⟩) with h3 | h3
      · rw [h3]; simp
      · exact absurd h3 h2
    · simp
  rw [sum_congr rfl hg]
  unfold packMem
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.val % W) ?_ ?_ ?_ ?_
  · intro p _ _; exact mem_range.mpr (Nat.mod_lt _ hW)
  · intro p1 _ h1 p2 _ h2 he
    have c1 : p1.val / W = a := by by_contra hc; apply h1; simp [hc]
    have c2 : p2.val / W = a := by by_contra hc; apply h2; simp [hc]
    have e1 := Nat.div_add_mod p1.val W
    have e2 := Nat.div_add_mod p2.val W
    rw [c1] at e1; rw [c2] at e2
    exact Fin.ext (by omega)
  · intro k hk hne
    have hkW := mem_range.mp hk
    by_cases h : a * W + k < M
    · rw [dif_pos h] at hne
      have hy : y ⟨a * W + k, h⟩ = 1 := by by_contra hc; simp [hc] at hne
      have hd : (a * W + k) / W = a := by
        rw [show a * W + k = k + a * W by ring, Nat.add_mul_div_right _ _ hW,
          Nat.div_eq_of_lt hkW, Nat.zero_add]
      have hm : (a * W + k) % W = k := by
        rw [show a * W + k = k + a * W by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hkW]
      refine ⟨⟨a * W + k, h⟩, mem_univ _, ?_, hm⟩
      simp only [hd, hy, and_self, if_true]; positivity
    · rw [dif_neg h] at hne; exact absurd rfl hne
  · intro p _ hp
    have c1 : p.val / W = a := by by_contra hc; apply hp; simp [hc]
    have hy : y p = 1 := by by_contra hc; apply hp; simp [hc]
    have e1 := Nat.div_add_mod p.val W
    rw [c1] at e1
    have hlt : a * W + p.val % W < M := by have := p.isLt; rw [mul_comm]; omega
    rw [dif_pos hlt]
    have hpe : (⟨a * W + p.val % W, hlt⟩ : Fin M) = p := Fin.ext (by simp only; rw [mul_comm]; omega)
    rw [hpe]; simp [c1, hy]
theorem cl_packMem_lt (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a < 2 ^ W := by
  rw [cl_packMem_eq W hW]; exact cl_bits_sum_lt _ (clBit_le W y a) W
theorem cl_packMem_bit (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) (hk : k < W) :
    packMem W y a / 2 ^ k % 2 = clBit W y a k := by
  rw [cl_packMem_eq W hW]; exact cl_bits_sum_bit _ (clBit_le W y a) W k hk
theorem cl_bit_of_mod (x n W : ℕ) (h : n < W) : x % 2 ^ W / 2 ^ n % 2 = x / 2 ^ n % 2 := by
  have e : 2 ^ W = 2 ^ n * 2 ^ (W - n) := by rw [← pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self]
  apply Nat.mod_mod_of_dvd
  exact dvd_pow_self 2 (by omega)
theorem cl_bit_low (x k t i : ℕ) (hi : i < k) : (x + t * 2 ^ k) / 2 ^ i % 2 = x / 2 ^ i % 2 := by
  have e : t * 2 ^ k = 2 ^ i * (2 * (t * 2 ^ (k - i - 1))) := by
    have : 2 ^ k = 2 ^ i * 2 * 2 ^ (k - i - 1) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [this]; ring
  rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
theorem cl_bit_high (x k t i : ℕ) (hx : x < 2 ^ k) (hi : k ≤ i) :
    (x + t * 2 ^ k) / 2 ^ i = t / 2 ^ (i - k) := by
  have e : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, mul_comm t, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hx, zero_add]
theorem cl_mod_pow_sum (z n : ℕ) : z % 2 ^ n = ∑ i ∈ range n, (z / 2 ^ i % 2) * 2 ^ i := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Nat.mod_pow_succ, ih, Finset.sum_range_succ]; ring
theorem cl_eq_of_bits {x y W : ℕ} (hx : x < 2 ^ W) (hy : y < 2 ^ W)
    (h : ∀ b < W, x / 2 ^ b % 2 = y / 2 ^ b % 2) : x = y := by
  rw [← Nat.mod_eq_of_lt hx, ← Nat.mod_eq_of_lt hy, cl_mod_pow_sum, cl_mod_pow_sum]
  exact Finset.sum_congr rfl (fun b hb => by rw [h b (mem_range.mp hb)])
theorem cl_bitAt_packMem (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (p : ℕ) :
    bitAt W (packMem W y) p = if h : p < M then (y ⟨p, h⟩).val else 0 := by
  unfold bitAt
  rw [cl_packMem_bit W hW y _ _ (Nat.mod_lt _ hW)]
  unfold clBit
  have e : p / W * W + p % W = p := by rw [mul_comm]; exact Nat.div_add_mod p W
  simp only [e]
def clNb (g : Cfg) (a : ℕ) : ℕ :=
  if g.Mb < a * g.Wc + g.Wc then (if a * g.Wc < g.Mb then g.Mb - a * g.Wc else 0) else g.Wc
theorem cl_unpack_eval (W : ℕ) (mem : ℕ → ℕ) (g : Cfg) (a : ℕ) (hW : g.Wc < W) :
    ((mem ((g.bo + a * g.Wc) / W) % 2 ^ W) / 2 ^ ((g.bo + a * g.Wc) % W) +
      (mem ((g.bo + a * g.Wc) / W + 1) % 2 ^ W * 2 ^ (W - (g.bo + a * g.Wc) % W)) % 2 ^ W)
      % 2 ^ clNb g a = unpackW W mem g a := by
  set p := g.bo + a * g.Wc with hp
  set q := p / W
  set r := p % W
  have hrW : r < W := Nat.mod_lt _ (by omega)
  have hpq : p = q * W + r := by rw [mul_comm]; exact (Nat.div_add_mod p W).symm
  set nb := clNb g a with hnb
  have hnbW : nb ≤ g.Wc := by simp only [hnb, clNb]; split_ifs <;> omega
  have hiff : ∀ i < g.Wc, (a * g.Wc + i < g.Mb ↔ i < nb) := by
    intro i hi; simp only [hnb, clNb]; split_ifs <;> omega
  set v0 := mem q % 2 ^ W
  set v1 := mem (q + 1) % 2 ^ W
  have hW' : 2 ^ W = 2 ^ r * 2 ^ (W - r) := by rw [← pow_add]; congr 1; omega
  have hy : v1 * 2 ^ (W - r) % 2 ^ W = v1 % 2 ^ r * 2 ^ (W - r) := by
    rw [hW', Nat.mul_mod_mul_right]
  have hx : v0 / 2 ^ r < 2 ^ (W - r) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← mul_comm, ← hW']
    exact Nat.mod_lt _ (by positivity)
  rw [hy]
  set z := v0 / 2 ^ r + v1 % 2 ^ r * 2 ^ (W - r)
  rw [cl_mod_pow_sum]
  unfold unpackW
  rw [← Finset.sum_filter]
  have hfilt : (range g.Wc).filter (fun i => a * g.Wc + i < g.Mb) = range nb := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact (hiff i h1).mp h2
    · intro h; exact ⟨by omega, (hiff i (by omega)).mpr h⟩
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  congr 1
  unfold bitAt
  rw [← hp]
  have hWp : 0 < W := by omega
  by_cases hri : r + i < W
  · have e : p + i = (r + i) + W * q := by rw [hpq]; ring
    rw [e, Nat.add_mul_div_left _ _ hWp, Nat.div_eq_of_lt hri, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hri]
    rw [cl_bit_low _ _ _ _ (by omega), Nat.div_div_eq_div_mul, ← pow_add, cl_bit_of_mod _ _ _ hri]
  · have e : p + i = (r + i - W) + W * (q + 1) := by rw [hpq]; zify [show W ≤ r + i by omega]; ring
    have hlt : r + i - W < W := by omega
    rw [e, Nat.add_mul_div_left _ _ hWp, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [cl_bit_high _ _ _ _ hx (by omega), show i - (W - r) = r + i - W by omega,
      cl_bit_of_mod _ _ _ (by omega), cl_bit_of_mod _ _ _ hlt]
theorem cl_unpack_lt (W : ℕ) (mem : ℕ → ℕ) (g : Cfg) (a : ℕ) : unpackW W mem g a < 2 ^ g.Wc := by
  unfold unpackW
  have : ∀ i, (if a * g.Wc + i < g.Mb then bitAt W mem (g.bo + a * g.Wc + i) * 2 ^ i else 0) =
      (if a * g.Wc + i < g.Mb then bitAt W mem (g.bo + a * g.Wc + i) else 0) * 2 ^ i := by
    intro i; split_ifs <;> simp
  simp only [this]
  apply cl_bits_sum_lt
  intro k; split_ifs
  · unfold bitAt; omega
  · omega
def updV (o v r n : ℕ) : ℕ := o % 2 ^ r + v % 2 ^ n * 2 ^ r + o / 2 ^ (r + n) * 2 ^ (r + n)
theorem updV_lt {o v r n W : ℕ} (ho : o < 2 ^ W) (hrn : r + n ≤ W) : updV o v r n < 2 ^ W := by
  unfold updV
  have h1 : o % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
  have h2 : v % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  have hX : o % 2 ^ r + v % 2 ^ n * 2 ^ r < 2 ^ (r + n) := by
    rw [pow_add]
    have : v % 2 ^ n * 2 ^ r + 2 ^ r ≤ 2 ^ r * 2 ^ n := by
      have : (v % 2 ^ n + 1) * 2 ^ r ≤ 2 ^ n * 2 ^ r := Nat.mul_le_mul_right _ h2
      nlinarith
    omega
  have ht : o / 2 ^ (r + n) < 2 ^ (W - (r + n)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show W - (r + n) + (r + n) = W by omega]
    exact ho
  have : (o / 2 ^ (r + n) + 1) * 2 ^ (r + n) ≤ 2 ^ W := by
    calc (o / 2 ^ (r + n) + 1) * 2 ^ (r + n) ≤ 2 ^ (W - (r + n)) * 2 ^ (r + n) :=
          Nat.mul_le_mul_right _ ht
      _ = 2 ^ W := by rw [← pow_add]; congr 1; omega
  nlinarith
theorem updV_bit {o v r n b : ℕ} :
    updV o v r n / 2 ^ b % 2 = if r ≤ b ∧ b < r + n then v / 2 ^ (b - r) % 2 else o / 2 ^ b % 2 := by
  unfold updV
  have h1 : o % 2 ^ r < 2 ^ r := Nat.mod_lt _ (by positivity)
  have h2 : v % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
  have hX : o % 2 ^ r + v % 2 ^ n * 2 ^ r < 2 ^ (r + n) := by
    rw [pow_add]
    have : (v % 2 ^ n + 1) * 2 ^ r ≤ 2 ^ n * 2 ^ r := Nat.mul_le_mul_right _ h2
    nlinarith
  by_cases hb : b < r + n
  · rw [cl_bit_low _ _ _ _ hb]
    by_cases hbr : b < r
    · rw [if_neg (by omega), cl_bit_low _ _ _ _ hbr, cl_bit_of_mod _ _ _ hbr]
    · rw [if_pos ⟨by omega, hb⟩, cl_bit_high _ _ _ _ h1 (by omega), cl_bit_of_mod _ _ _ (by omega)]
  · rw [if_neg (by omega), cl_bit_high _ _ _ _ hX (by omega), Nat.div_div_eq_div_mul, ← pow_add,
      show r + n + (b - (r + n)) = b by omega]
def cX : Ex := .det (.c dCfg)
def cA (i : ℕ) : Ex := .add cX (.c i)
def cR (i : ℕ) : Ex := .m (cA i)
def wX : Ex := .det (.c dTW)
def CfgIndep (E : RAMEnv) (e : Ex) (m : ℕ → ℕ) : Prop :=
  ∀ m' : ℕ → ℕ, (∀ x, (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → m' x = m x) → e.eval E m' = e.eval E m
theorem cl_small {E : RAMEnv} (hW : 8 ≤ E.W) {i : ℕ} (hi : i < 256) : i < 2 ^ E.W :=
  lt_of_lt_of_le hi (by
    calc 256 = 2 ^ 8 := by norm_num
      _ ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW)
theorem cl_W_lt {E : RAMEnv} : E.W < 2 ^ E.W := Nat.lt_two_pow_self
theorem cA_eval {E : RAMEnv} (hW : 8 ≤ E.W) {i : ℕ} (hi : i < 64) (hc : cfgOf E + 64 < 2 ^ E.W)
    (mm : ℕ → ℕ) : (cA i).eval E mm = cfgOf E + i := by
  simp only [cA, cX, Ex.eval]
  rw [Nat.mod_eq_of_lt (cl_small hW (show dCfg < 256 by decide)),
    Nat.mod_eq_of_lt (cl_small hW (show i < 256 by omega))]
  unfold cfgOf
  rw [Nat.mod_eq_of_lt (a := E.det dCfg % 2 ^ E.W + i) (by unfold cfgOf at hc; omega)]
theorem cR_eval {E : RAMEnv} (hW : 8 ≤ E.W) {i : ℕ} (hi : i < 64) (hc : cfgOf E + 64 < 2 ^ E.W)
    (mm : ℕ → ℕ) : (cR i).eval E mm = mm (cfgOf E + i) % 2 ^ E.W := by
  simp only [cR, Ex.eval, cA_eval hW hi hc]
theorem wX_eval {E : RAMEnv} (hW : 8 ≤ E.W) (hTW : E.det dTW % 2 ^ E.W = E.W) (mm : ℕ → ℕ) :
    wX.eval E mm = E.W := by
  simp only [wX, Ex.eval]
  rw [Nat.mod_eq_of_lt (cl_small hW (show dTW < 256 by decide)), hTW]
section
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem wpS (hG : LenOK G) {a v : Ex} {s : St} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop}
    (ha : a.depth ≤ 16) (hv : v.depth ≤ 15) {A V : ℕ} (hA : a.eval E m = A) (hV : v.eval E m = V)
    (h : WP G progs E s (Function.update m A V) (fun c m' => Q (a.size + v.size + 1 + c) m')) :
    WP G progs E (.seq (.store a v) s) m Q :=
  wp_seq (wp_store ha hv (by rw [hA, hV]; exact h))
theorem wpS1 {a v : Ex} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop}
    (ha : a.depth ≤ 16) (hv : v.depth ≤ 15) {A V : ℕ} (hA : a.eval E m = A) (hV : v.eval E m = V)
    (h : Q (a.size + v.size + 1) (Function.update m A V)) :
    WP G progs E (.store a v) m Q :=
  wp_store ha hv (by rw [hA, hV]; exact h)
end
def vDirect : St := .store (cA 35) (.m (.add (cR 2) (cR 34)))
def vNb : St :=
  .ite (.lt (cR 5) (.add (.mul (cR 34) (cR 0)) (cR 0)))
    (.ite (.lt (.mul (cR 34) (cR 0)) (cR 5)) (.store (cA 39) (.sub (cR 5) (.mul (cR 34) (cR 0))))
      (.store (cA 39) (.c 0)))
    (.store (cA 39) (cR 0))
def vUnpack : St :=
  .seq (.store (cA 36) (.add (cR 4) (.mul (cR 34) (cR 0))))
  (.seq (.store (cA 37) (.div (cR 36) wX))
  (.seq (.store (cA 38) (.mod (cR 36) wX))
  (.seq vNb
  (.store (cA 35) (.mod (.add (.shr (.m (cR 37)) (cR 38)) (.shl (.m (.add (cR 37) (.c 1)))
      (.sub wX (cR 38)))) (.shl (.c 1) (cR 39)))))))
def vIT : St :=
  .ite (.lt (cR 34) (cR 3)) (.ite (.m (.add (.add (cR 2) (cR 11)) (cR 34))) vDirect vUnpack) vDirect
def vreadSt' (dst a : Ex) : St := .seq (.store (cA 34) a) (.seq vIT (.store dst (cR 35)))
section vread
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem wp_vNb (hL : LenOK G) (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W) {mm : ℕ → ℕ}
    {Wc Mb av : ℕ} (h0 : mm (cfgOf E + 0) = Wc) (h5 : mm (cfgOf E + 5) = Mb)
    (h34 : mm (cfgOf E + 34) = av) (hb : av * Wc + Wc < 2 ^ E.W) (hMb : Mb < 2 ^ E.W)
    (hav : av < 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c nb, c ≤ 100 → nb = (if Mb < av * Wc + Wc then (if av * Wc < Mb then Mb - av * Wc else 0)
      else Wc) → Q c (Function.update mm (cfgOf E + 39) nb)) :
    WP G progs E vNb mm Q := by
  have hWc : Wc < 2 ^ E.W := by omega
  have hA : ∀ i < 64, ∀ m', (cA i).eval E m' = cfgOf E + i := fun i hi m' => cA_eval hW hi hc m'
  have r0 : (cR 0).eval E mm = Wc := by rw [cR_eval hW (by norm_num) hc, h0, Nat.mod_eq_of_lt hWc]
  have r5 : (cR 5).eval E mm = Mb := by rw [cR_eval hW (by norm_num) hc, h5, Nat.mod_eq_of_lt hMb]
  have r34 : (cR 34).eval E mm = av := by rw [cR_eval hW (by norm_num) hc, h34, Nat.mod_eq_of_lt hav]
  have hm : (Ex.mul (cR 34) (cR 0)).eval E mm = av * Wc := by
    simp only [Ex.eval, r0, r34]; exact Nat.mod_eq_of_lt (by omega)
  unfold vNb
  refine wp_ite (by simp [Ex.depth, cR, cA, cX]) ?_ ?_ hL
  · intro hcond
    have hlt : Mb < av * Wc + Wc := by
      by_contra hn
      apply hcond
      simp (disch := omega) only [Ex.eval, hm, r0, r5, r34, Nat.mod_eq_of_lt, if_neg hn,
        Nat.zero_mod]
    refine wp_ite (by simp [Ex.depth, cR, cA, cX]) ?_ ?_ hL
    · intro hc2
      have hlt2 : av * Wc < Mb := by
        by_contra hn
        apply hc2
        simp (disch := omega) only [Ex.eval, hm, r0, r5, r34, Nat.mod_eq_of_lt, if_neg hn,
          Nat.zero_mod]
      refine wpS1 (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX])
        (hA 39 (by norm_num) mm) (V := Mb - av * Wc) ?_ ?_
      · simp (disch := omega) only [Ex.eval, hm, r0, r5, r34, Nat.mod_eq_of_lt]
        rw [show Mb + 2 ^ E.W - av * Wc = (Mb - av * Wc) + 2 ^ E.W by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · exact hQ _ _ (by simp [Ex.size, cR, cA, cX]) (by rw [if_pos hlt, if_pos hlt2])
    · intro hc2
      have hlt2 : ¬ av * Wc < Mb := by
        intro hn
        simp (disch := omega) only [Ex.eval, hm, r0, r5, r34, Nat.mod_eq_of_lt, if_pos hn] at hc2
        omega
      refine wpS1 (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX])
        (hA 39 (by norm_num) mm) (V := 0) (by simp [Ex.eval]) ?_
      exact hQ _ _ (by simp [Ex.size, cR, cA, cX]) (by rw [if_pos hlt, if_neg hlt2])
  · intro hcond
    have hlt : ¬ Mb < av * Wc + Wc := by
      intro hn
      simp (disch := omega) only [Ex.eval, hm, r0, r5, r34, Nat.mod_eq_of_lt, if_pos hn] at hcond
      omega
    refine wpS1 (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX])
      (hA 39 (by norm_num) mm) (V := Wc) (by simp (disch := omega) only [r0, Nat.mod_eq_of_lt]) ?_
    exact hQ _ _ (by simp [Ex.size, cR, cA, cX]) (by rw [if_neg hlt])
theorem wp_vUnpack (hL : LenOK G) (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W)
    (hTW : E.det dTW % 2 ^ E.W = E.W) {mm : ℕ → ℕ} (g : Cfg) {av : ℕ}
    (h0 : mm (cfgOf E + 0) = g.Wc) (h4 : mm (cfgOf E + 4) = g.bo) (h5 : mm (cfgOf E + 5) = g.Mb)
    (h34 : mm (cfgOf E + 34) = av) (hWc : g.Wc + 2 ≤ E.W)
    (hb : g.bo + av * g.Wc + g.Wc < 2 ^ E.W) (hMb : g.Mb < 2 ^ E.W) (hav : av < 2 ^ E.W)
    (hq : (g.bo + av * g.Wc) / E.W + 1 < cfgOf E)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ 300 → (∀ x, (x < cfgOf E + 35 ∨ cfgOf E + 40 ≤ x) → m' x = mm x) →
      m' (cfgOf E + 35) = unpackW E.W mm g av → Q c m') :
    WP G progs E vUnpack mm Q := by
  set C := cfgOf E with hC
  have hWc' : g.Wc < 2 ^ E.W := by omega
  have hbo : g.bo < 2 ^ E.W := by omega
  have hA : ∀ i < 64, ∀ m', (cA i).eval E m' = C + i := fun i hi m' => cA_eval hW hi hc m'
  have hR : ∀ i < 64, ∀ m', (cR i).eval E m' = m' (C + i) % 2 ^ E.W := fun i hi m' => cR_eval hW hi hc m'
  have hWX : ∀ m', wX.eval E m' = E.W := fun m' => wX_eval hW hTW m'
  have hW0 : 0 < E.W := by omega
  set p0 := g.bo + av * g.Wc with hp0
  have hp0lt : p0 < 2 ^ E.W := by omega
  set q := p0 / E.W with hq'
  set r := p0 % E.W with hr'
  have hrW : r < E.W := Nat.mod_lt _ hW0
  have hqlt : q < 2 ^ E.W := lt_of_le_of_lt (Nat.div_le_self _ _) hp0lt
  have hrlt : r < 2 ^ E.W := lt_of_lt_of_le hrW (le_of_lt cl_W_lt)
  unfold vUnpack
  refine wpS hL (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX]) (hA 36 (by norm_num) mm)
    (V := p0) ?_ ?_
  · simp only [Ex.eval, hR 4 (by norm_num), hR 34 (by norm_num), hR 0 (by norm_num), h0, h4, h34,
      Nat.mod_eq_of_lt hWc', Nat.mod_eq_of_lt hbo, Nat.mod_eq_of_lt hav]
    rw [Nat.mod_eq_of_lt (show av * g.Wc < 2 ^ E.W by omega), Nat.mod_eq_of_lt hp0lt]
  set m1 := Function.update mm (C + 36) p0 with hm1
  have m1_36 : m1 (C + 36) = p0 := by simp [m1]
  refine wpS hL (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
    (hA 37 (by norm_num) m1) (V := q) ?_ ?_
  · simp only [Ex.eval, hR 36 (by norm_num), hWX, m1_36, Nat.mod_eq_of_lt hp0lt]
    exact Nat.mod_eq_of_lt hqlt
  set m2 := Function.update m1 (C + 37) q with hm2
  have m2_36 : m2 (C + 36) = p0 := by simp [m2, m1]
  refine wpS hL (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
    (hA 38 (by norm_num) m2) (V := r) ?_ ?_
  · simp only [Ex.eval, hR 36 (by norm_num), hWX, m2_36, Nat.mod_eq_of_lt hp0lt]
    exact Nat.mod_eq_of_lt hrlt
  set m3 := Function.update m2 (C + 38) r with hm3
  have m3e : ∀ x, x ≠ C + 36 → x ≠ C + 37 → x ≠ C + 38 → m3 x = mm x := by
    intro x h1 h2 h3; simp [m3, m2, m1, Function.update_of_ne h1, Function.update_of_ne h2,
      Function.update_of_ne h3]
  refine wp_seq ?_ hL
  refine wp_vNb hL hW hc (Wc := g.Wc) (Mb := g.Mb) (av := av)
    (by rw [m3e _ (by omega) (by omega) (by omega)]; exact h0)
    (by rw [m3e _ (by omega) (by omega) (by omega)]; exact h5)
    (by rw [m3e _ (by omega) (by omega) (by omega)]; exact h34) (by omega) hMb hav ?_
  intro c1 nb hc1 hnb
  have hnb' : nb = clNb g av := by rw [hnb]; rfl
  have hnbW : nb ≤ g.Wc := by rw [hnb]; split_ifs <;> omega
  set m4 := Function.update m3 (C + 39) nb with hm4
  have m4e : ∀ x, x ≠ C + 36 → x ≠ C + 37 → x ≠ C + 38 → x ≠ C + 39 → m4 x = mm x := by
    intro x h1 h2 h3 h4'; rw [hm4, Function.update_of_ne h4']; exact m3e x h1 h2 h3
  have m4_37 : m4 (C + 37) = q := by simp [m4, m3, m2]
  have m4_38 : m4 (C + 38) = r := by simp [m4, m3]
  have m4_39 : m4 (C + 39) = nb := by simp [m4]
  have hnblt : nb < 2 ^ E.W := by omega
  refine wpS1 (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
    (hA 35 (by norm_num) m4) (V := unpackW E.W mm g av) ?_ ?_
  · have e1 : (Ex.m (cR 37)).eval E m4 = mm q % 2 ^ E.W := by
      simp only [Ex.eval, hR 37 (by norm_num), m4_37, Nat.mod_eq_of_lt hqlt]
      rw [m4e q (by omega) (by omega) (by omega) (by omega)]
    have e2 : (Ex.m (.add (cR 37) (.c 1))).eval E m4 = mm (q + 1) % 2 ^ E.W := by
      simp only [Ex.eval, hR 37 (by norm_num), m4_37, Nat.mod_eq_of_lt hqlt]
      rw [Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show q + 1 < 2 ^ E.W by omega),
        m4e (q + 1) (by omega) (by omega) (by omega) (by omega)]
    have e3 : (Ex.sub wX (cR 38)).eval E m4 = E.W - r := by
      simp only [Ex.eval, hR 38 (by norm_num), m4_38, hWX, Nat.mod_eq_of_lt hrlt]
      rw [show E.W + 2 ^ E.W - r = (E.W - r) + 2 ^ E.W by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := @cl_W_lt E; omega)]
    have e4 : (Ex.shl (.c 1) (cR 39)).eval E m4 = 2 ^ nb := by
      simp only [Ex.eval, hR 39 (by norm_num), m4_39, Nat.mod_eq_of_lt hnblt]
      rw [Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), one_mul,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    have e5 : (cR 38).eval E m4 = r := by rw [hR 38 (by norm_num), m4_38, Nat.mod_eq_of_lt hrlt]
    simp only [Ex.eval] at e1 e2 e3 e4 ⊢
    rw [e1, e2, e3, e4, e5]
    have hx : mm q % 2 ^ E.W / 2 ^ r % 2 ^ E.W = mm q % 2 ^ E.W / 2 ^ r :=
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by positivity)))
    rw [hx, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (show nb ≤ E.W by omega)),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
        (Nat.pow_le_pow_right (by norm_num) (show nb ≤ E.W by omega))), hnb']
    have := cl_unpack_eval E.W mm g av (by omega)
    rw [← hp0] at this
    exact this
  · refine hQ _ _ ?_ ?_ (by simp)
    · simp only [Ex.size, cR, cA, cX, wX]; omega
    · intro x hx
      rw [Function.update_of_ne (by omega)]
      exact m4e x (by omega) (by omega) (by omega) (by omega)
theorem cl_unpackW_congr (W : ℕ) (m m' : ℕ → ℕ) (g : Cfg) (a : ℕ)
    (h : ∀ i < g.Wc, a * g.Wc + i < g.Mb → m ((g.bo + a * g.Wc + i) / W) = m' ((g.bo + a * g.Wc + i) / W)) :
    unpackW W m g a = unpackW W m' g a := by
  unfold unpackW
  refine Finset.sum_congr rfl (fun i hi => ?_)
  split_ifs with h1
  · unfold bitAt; rw [h i (mem_range.mp hi) h1]
  · rfl
theorem wp_vDirect {mm : ℕ → ℕ} (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W) {S av : ℕ}
    (h2 : mm (cfgOf E + 2) = S) (h34 : mm (cfgOf E + 34) = av) (hlt : S + av < 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c, c ≤ 50 → Q c (Function.update mm (cfgOf E + 35) (mm (S + av) % 2 ^ E.W))) :
    WP G progs E vDirect mm Q := by
  have hR : ∀ i < 64, ∀ m', (cR i).eval E m' = m' (cfgOf E + i) % 2 ^ E.W :=
    fun i hi m' => cR_eval hW hi hc m'
  unfold vDirect
  refine wpS1 (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX])
    (cA_eval hW (by norm_num) hc mm) (V := mm (S + av) % 2 ^ E.W) ?_ ?_
  · simp only [Ex.eval, hR 2 (by norm_num), hR 34 (by norm_num), h2, h34]
    rw [Nat.mod_eq_of_lt (show S < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show av < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt hlt]
  · exact hQ _ (by simp [Ex.size, cR, cA, cX])
theorem wp_vIT (hL : LenOK G) (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W)
    (hTW : E.det dTW % 2 ^ E.W = E.W) {m : ℕ → ℕ} {av : ℕ}
    (hWc : (readCfg m (cfgOf E)).Wc + 2 ≤ E.W)
    (hbo : (readCfg m (cfgOf E)).bo + (readCfg m (cfgOf E)).pw * (readCfg m (cfgOf E)).Wc < 2 ^ E.W)
    (htop : (readCfg m (cfgOf E)).top < 2 ^ E.W)
    (hpay : ((readCfg m (cfgOf E)).bo + (readCfg m (cfgOf E)).pw * (readCfg m (cfgOf E)).Wc) / E.W + 2
      ≤ cfgOf E)
    (hS : cfgOf E + 64 ≤ (readCfg m (cfgOf E)).S)
    (hMb : (readCfg m (cfgOf E)).Mb < 2 ^ E.W) (hav : av < (readCfg m (cfgOf E)).vsize)
    (hfl : av < (readCfg m (cfgOf E)).pw → m ((readCfg m (cfgOf E)).flag av) < 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ 400 → (∀ x, (x < cfgOf E + 35 ∨ cfgOf E + 40 ≤ x) →
        m' x = Function.update m (cfgOf E + 34) av x) →
      m' (cfgOf E + 35) = VV E.W m (readCfg m (cfgOf E)) av % 2 ^ E.W → Q c m') :
    WP G progs E vIT (Function.update m (cfgOf E + 34) av) Q := by
  set C := cfgOf E with hC
  set g := readCfg m C with hg
  set mm := Function.update m (C + 34) av with hmm
  have htop' : g.S + g.vsize + 2 * g.pw < 2 ^ E.W := htop
  have hR : ∀ i < 64, ∀ m', (cR i).eval E m' = m' (C + i) % 2 ^ E.W := fun i hi m' => cR_eval hW hi hc m'
  have mmf : ∀ k, k ≠ 34 → mm (C + k) = m (C + k) := fun k hk => by
    rw [hmm, Function.update_of_ne (by omega)]
  have mm34 : mm (C + 34) = av := by simp [mm]
  have f0 : m (C + 0) = g.Wc := rfl
  have f2 : m (C + 2) = g.S := rfl
  have f3 : m (C + 3) = g.pw := rfl
  have f4 : m (C + 4) = g.bo := rfl
  have f5 : m (C + 5) = g.Mb := rfl
  have f11 : m (C + 11) = g.vsize := rfl
  have hav' : av < 2 ^ E.W := by omega
  unfold vIT
  refine wp_ite (by simp [Ex.depth, cR, cA, cX]) ?_ ?_ hL
  · intro hcond
    have hpw : av < g.pw := by
      by_contra hn
      apply hcond
      simp only [Ex.eval, hR 34 (by norm_num), hR 3 (by norm_num), mm34, mmf 3 (by norm_num), f3]
      rw [Nat.mod_eq_of_lt hav', Nat.mod_eq_of_lt (show g.pw < 2 ^ E.W by omega), if_neg hn,
        Nat.zero_mod]
    have hfa : g.flag av = g.S + g.vsize + av := rfl
    have hfl' := hfl hpw
    have hcv : (Ex.m (.add (.add (cR 2) (cR 11)) (cR 34))).eval E mm = m (g.flag av) := by
      simp only [Ex.eval, hR 34 (by norm_num), hR 2 (by norm_num), hR 11 (by norm_num), mm34,
        mmf 2 (by norm_num), mmf 11 (by norm_num), f2, f11]
      rw [Nat.mod_eq_of_lt hav', Nat.mod_eq_of_lt (show g.S < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show g.vsize < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show g.S + g.vsize < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show g.S + g.vsize + av < 2 ^ E.W by omega), hmm,
        Function.update_of_ne (by omega), ← hfa, Nat.mod_eq_of_lt hfl']
    refine wp_ite (by simp [Ex.depth, cR, cA, cX]) ?_ ?_ hL
    · intro hc2
      rw [hcv] at hc2
      refine wp_vDirect hW hc (S := g.S) (by rw [mmf 2 (by norm_num)]; rfl) mm34 (by omega) ?_
      intro c hc'
      refine hQ _ _ (by simp only [Ex.size, cR, cA, cX]; omega) ?_ ?_
      · intro x hx; rw [Function.update_of_ne (by omega)]
      · rw [Function.update_self]
        unfold VV
        rw [if_neg (by rintro ⟨-, h⟩; exact hc2 h), hmm, Function.update_of_ne (by omega)]
    · intro hc2
      rw [hcv] at hc2
      have hmul : (av + 1) * g.Wc ≤ g.pw * g.Wc := Nat.mul_le_mul_right _ hpw
      rw [Nat.succ_mul] at hmul
      have hb : g.bo + av * g.Wc + g.Wc < 2 ^ E.W := by omega
      have hq : (g.bo + av * g.Wc) / E.W + 1 < C := by
        have : (g.bo + av * g.Wc) / E.W ≤ (g.bo + g.pw * g.Wc) / E.W :=
          Nat.div_le_div_right (by omega)
        omega
      refine wp_vUnpack hL hW hc hTW g (by rw [mmf 0 (by norm_num)]; rfl) (by rw [mmf 4 (by norm_num)]; rfl)
        (by rw [mmf 5 (by norm_num)]; rfl) mm34 hWc hb hMb hav' hq ?_
      intro c m' hc' hfr h35
      refine hQ _ _ (by simp only [Ex.size, cR, cA, cX]; omega) hfr ?_
      rw [h35]
      have hU : unpackW E.W mm g av = unpackW E.W m g av := by
        apply cl_unpackW_congr
        intro i hi _
        have : (g.bo + av * g.Wc + i) / E.W ≤ (g.bo + g.pw * g.Wc) / E.W := by
          apply Nat.div_le_div_right
          omega
        rw [hmm, Function.update_of_ne (by omega)]
      rw [hU]
      unfold VV
      rw [if_pos ⟨hpw, hc2⟩, Nat.mod_eq_of_lt (lt_of_lt_of_le (cl_unpack_lt _ _ _ _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · intro hcond
    have hpw : ¬ av < g.pw := by
      intro hn
      simp only [Ex.eval, hR 34 (by norm_num), hR 3 (by norm_num), mm34, mmf 3 (by norm_num), f3] at hcond
      rw [Nat.mod_eq_of_lt hav', Nat.mod_eq_of_lt (show g.pw < 2 ^ E.W by omega), if_pos hn,
        Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)] at hcond
      omega
    refine wp_vDirect hW hc (S := g.S) (by rw [mmf 2 (by norm_num)]; rfl) mm34 (by omega) ?_
    intro c hc'
    refine hQ _ _ (by simp only [Ex.size, cR, cA, cX]; omega) ?_ ?_
    · intro x hx; rw [Function.update_of_ne (by omega)]
    · rw [Function.update_self]
      unfold VV
      rw [if_neg (by rintro ⟨h, -⟩; exact hpw h), hmm, Function.update_of_ne (by omega)]
end vread
def vreadSt (dst a : Ex) : St := .seq (.store (cA 34) a) (.seq vIT (.store dst (cR 35)))
theorem readCfg_congr {m m' : ℕ → ℕ} {cfg : ℕ} (h : ∀ i < 12, m' (cfg + i) = m (cfg + i)) :
    readCfg m' cfg = readCfg m cfg := by
  have h0 := h 0 (by norm_num)
  simp only [Nat.add_zero] at h0
  simp only [readCfg, h0, h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num),
    h 5 (by norm_num), h 6 (by norm_num), h 7 (by norm_num), h 8 (by norm_num), h 9 (by norm_num),
    h 10 (by norm_num), h 11 (by norm_num)]
theorem wp_vread {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : EmuOK G)
    {dst a : Ex} (hd : dst.depth ≤ 8) (ha : a.depth ≤ 8) {m : ℕ → ℕ}
    (hW : 8 ≤ E.W) (hcfg : cfgOf E + 64 < 2 ^ E.W) (hTW : E.det dTW % 2 ^ E.W = E.W)
    (hsane : let g := readCfg m (cfgOf E)
      g.Wc + 2 ≤ E.W ∧ g.bo + g.pw * g.Wc < 2 ^ E.W ∧ g.top < 2 ^ E.W ∧
      (g.bo + g.pw * g.Wc) / E.W + 2 ≤ cfgOf E ∧ cfgOf E + 64 ≤ g.S)
    (hdst : dst.eval E m < cfgOf E ∨ cfgOf E + 64 ≤ dst.eval E m)
    (hav : a.eval E m < (readCfg m (cfgOf E)).vsize)
    (hdI : CfgIndep E dst m) (hsz : dst.size + a.size ≤ 500)
    (hMb : (readCfg m (cfgOf E)).Mb < 2 ^ E.W)
    (hfl : a.eval E m < (readCfg m (cfgOf E)).pw →
      m ((readCfg m (cfgOf E)).flag (a.eval E m)) < 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', (∀ x, (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ dst.eval E m → m' x = m x) →
      readCfg m' (cfgOf E) = readCfg m (cfgOf E) →
      (∀ i < 34, m' (cfgOf E + i) = m (cfgOf E + i)) →
      m' (dst.eval E m) = VV E.W m (readCfg m (cfgOf E)) (a.eval E m) % 2 ^ E.W →
      c ≤ callK → Q c m') :
    WP G progs E (vreadSt dst a) m Q := by
  have hL := hG.1
  obtain ⟨hWc, hbo, htop, hpay, hS⟩ := hsane
  unfold vreadSt
  refine wpS hL (by simp [Ex.depth, cA, cX]) (by omega) (cA_eval hW (by norm_num) hcfg m)
    (V := a.eval E m) rfl ?_
  refine wp_seq ?_ hL
  refine wp_vIT hL hW hcfg hTW hWc hbo htop hpay hS hMb hav hfl ?_
  intro c m2 hc hfr h35
  have hm2 : ∀ x, (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → m2 x = m x := by
    intro x hx; rw [hfr x (by omega), Function.update_of_ne (by omega)]
  refine wpS1 (by omega) (by simp [Ex.depth, cR, cA, cX]) (hdI m2 hm2)
    (cR_eval hW (by norm_num) hcfg m2) ?_
  have hcell : ∀ i < 34, Function.update m2 (dst.eval E m) (m2 (cfgOf E + 35) % 2 ^ E.W) (cfgOf E + i)
      = m (cfgOf E + i) := by
    intro i hi
    rw [Function.update_of_ne (by omega), hfr _ (by omega), Function.update_of_ne (by omega)]
  refine hQ _ _ ?_ (readCfg_congr (fun i hi => hcell i (by omega))) hcell ?_ ?_
  · intro x hx hne; rw [Function.update_of_ne hne, hm2 x hx]
  · rw [Function.update_self, h35, Nat.mod_mod]
  · simp only [Ex.size, cR, cA, cX, callK]; omega
def stList : List (ℕ × Ex) → St → St
  | [], s => s
  | p :: l, s => .seq (.store (cA p.1) p.2) (stList l s)
def stCost (l : List (ℕ × Ex)) : ℕ := (l.map (fun p => p.2.size + 5)).sum
def updL (C : ℕ) (idx : List ℕ) (f : ℕ → ℕ) (m : ℕ → ℕ) : ℕ → ℕ :=
  fun x => if C ≤ x ∧ x - C ∈ idx then f (x - C) else m x
theorem stList_len {G : EmuGen} {progs : List Program} (l : List (ℕ × Ex)) (s : St) :
    (stList l s).len G progs = stCost l + s.len G progs := by
  induction l with
  | nil => simp [stList, stCost]
  | cons p l ih =>
    simp only [stList, St.len, ih, stCost, List.map_cons, List.sum_cons, cA, cX, Ex.size]; ring
theorem wp_stList {G : EmuGen} {progs : List Program} {E : RAMEnv} (hL : LenOK G) (hW : 8 ≤ E.W)
    (hc : cfgOf E + 64 < 2 ^ E.W) (P : ℕ → Prop) (m0 : ℕ → ℕ) (f : ℕ → ℕ) (s : St) :
    ∀ (l : List (ℕ × Ex)), (∀ p ∈ l, p.1 < 64 ∧ p.2.depth ≤ 15 ∧ ¬ P (cfgOf E + p.1) ∧
      ∀ mm : ℕ → ℕ, (∀ x, P x → mm x = m0 x) → p.2.eval E mm = f p.1) →
    ∀ (m : ℕ → ℕ), (∀ x, P x → m x = m0 x) → ∀ {Q : ℕ → (ℕ → ℕ) → Prop},
    WP G progs E s (updL (cfgOf E) (l.map Prod.fst) f m) (fun c m' => Q (stCost l + c) m') →
    WP G progs E (stList l s) m Q := by
  intro l
  induction l with
  | nil =>
    intro _ m _ Q h
    have e : updL (cfgOf E) (List.map Prod.fst ([] : List (ℕ × Ex))) f m = m := by
      funext x; simp [updL]
    simp only [stList]; rw [e] at h; simpa [stCost] using h
  | cons p l ih =>
    intro hl m hm Q h
    obtain ⟨h1, h2, h3, h4⟩ := hl p (by simp)
    simp only [stList]
    refine wpS hL (by simp [Ex.depth, cA, cX]) h2 (cA_eval hW h1 hc m) (h4 m hm) ?_
    refine ih (fun q hq => hl q (by simp [hq])) _ ?_ ?_
    · intro x hx; rw [Function.update_of_ne (by rintro rfl; exact h3 hx)]; exact hm x hx
    · have e : updL (cfgOf E) (l.map Prod.fst) f (Function.update m (cfgOf E + p.1) (f p.1)) =
          updL (cfgOf E) ((p :: l).map Prod.fst) f m := by
        funext x
        simp only [updL, List.map_cons, List.mem_cons]
        by_cases hx : x = cfgOf E + p.1
        · subst hx; simp
        · rw [Function.update_of_ne hx]
          by_cases h5 : cfgOf E ≤ x ∧ x - cfgOf E ∈ l.map Prod.fst
          · rw [if_pos h5, if_pos ⟨h5.1, Or.inr h5.2⟩]
          · rw [if_neg h5, if_neg (by rintro ⟨h6, h7 | h7⟩ <;> [omega; exact h5 ⟨h6, h7⟩])]
      rw [e]
      refine wp_mono h (fun c m' hq => ?_)
      have : (cA p.1).size + p.2.size + 1 + (stCost l + c) = stCost (p :: l) + c := by
        simp only [stCost, List.map_cons, List.sum_cons, cA, cX, Ex.size]; ring
      rw [this]; exact hq
def tbX (κ : Ex) : Ex := .add (.det (.c dTpl)) (.mul (.c 16) κ)
def tfX (f : ℕ) : Ex := .det (.add (cR 13) (.c f))
def fpA : Ex := .add (.det (.c dVB)) (.c 2)
def L2 (fo : ℕ) : List (ℕ × Ex) :=
  [(0, tfX tWc), (1, tfX fo), (2, .m fpA), (3, tfX tPw), (4, tfX tBo), (5, tfX tMb),
    (6, tfX tDetBase), (7, tfX tPermOff), (8, tfX tPermCnt), (9, tfX tCoeffOff), (10, tfX tCoeffCnt),
    (11, tfX tVsize), (12, wX)]
def f2 (E : RAMEnv) (fo tb fp : ℕ) (i : ℕ) : ℕ :=
  if i = 1 then E.det (tb + fo) % 2 ^ E.W else if i = 2 then fp % 2 ^ E.W else
    if i = 12 then E.W else E.det (tb + i) % 2 ^ E.W
theorem fpA_eval {E : RAMEnv} (hW : 8 ≤ E.W) (hvb : vbOf E + 2 < 2 ^ E.W) (mm : ℕ → ℕ) :
    fpA.eval E mm = fpCell E := by
  simp only [fpA, Ex.eval, fpCell]
  rw [Nat.mod_eq_of_lt (cl_small hW (show dVB < 256 by decide)),
    Nat.mod_eq_of_lt (cl_small hW (show 2 < 256 by decide))]
  exact Nat.mod_eq_of_lt hvb
theorem tfX_eval {E : RAMEnv} (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W) {tb f : ℕ}
    (htb : tb + f < 2 ^ E.W) (hf : f < 64) {mm : ℕ → ℕ} (h13 : mm (cfgOf E + 13) = tb) :
    (tfX f).eval E mm = E.det (tb + f) % 2 ^ E.W := by
  simp only [tfX, Ex.eval, cR_eval hW (show 13 < 64 by norm_num) hc, h13]
  rw [Nat.mod_eq_of_lt (show tb < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show f < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt htb]
theorem wp_L2 {G : EmuGen} {progs : List Program} {E : RAMEnv} (hL : LenOK G) (hW : 8 ≤ E.W)
    (hc : cfgOf E + 64 < 2 ^ E.W) (hTW : E.det dTW % 2 ^ E.W = E.W) (hvb : vbOf E + 2 < cfgOf E)
    {fo tb : ℕ} (hfo : fo < 16) (htb : tb + 16 ≤ 2 ^ E.W) (s : St) {mm : ℕ → ℕ}
    (h13 : mm (cfgOf E + 13) = tb) {Q : ℕ → (ℕ → ℕ) → Prop}
    (h : WP G progs E s (updL (cfgOf E) ((L2 fo).map Prod.fst) (f2 E fo tb (mm (fpCell E))) mm)
      (fun c m' => Q (stCost (L2 fo) + c) m')) :
    WP G progs E (stList (L2 fo) s) mm Q := by
  refine wp_stList hL hW hc (fun x => (x < cfgOf E ∨ cfgOf E + 64 ≤ x) ∨ x = cfgOf E + 13) mm
    (f2 E fo tb (mm (fpCell E))) s (L2 fo) ?_ mm (fun _ _ => rfl) h
  have hT : ∀ f, f < 16 → ∀ mm' : ℕ → ℕ, (∀ x, ((x < cfgOf E ∨ cfgOf E + 64 ≤ x) ∨ x = cfgOf E + 13) →
      mm' x = mm x) → (tfX f).eval E mm' = E.det (tb + f) % 2 ^ E.W := by
    intro f hf mm' hmm
    exact tfX_eval hW hc (by omega) (by omega) (by rw [hmm _ (Or.inr rfl), h13])
  have hfp : vbOf E + 2 < 2 ^ E.W := by omega
  intro p hp
  simp only [L2, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, by simp [Ex.depth, tfX, cR, cA, cX, fpA, wX], by omega, fun mm' hmm => ?_⟩
  · rw [hT _ (by decide) mm' hmm]; simp [f2, tWc]
  · rw [hT _ hfo mm' hmm]; simp [f2]
  · simp only [Ex.eval, fpA_eval hW hfp, f2]
    rw [hmm _ (Or.inl (Or.inl (by unfold fpCell; omega)))]; simp
  all_goals first
    | (rw [hT _ (by decide) mm' hmm]; simp [f2, tPw, tBo, tMb, tDetBase, tPermOff, tPermCnt, tCoeffOff,
        tCoeffCnt, tVsize])
    | (simp only [wX_eval hW hTW, f2]; simp)
def cpBody : St :=
  .seq (.store (.add (.add (cR 2) (cR 3)) (cR 14)) (.m (.add (cR 15) (cR 14))))
    (.store (cA 14) (.add (cR 14) (.c 1)))
def cpLoop : St := .loop (.lt (cR 14) (cR 34)) cpBody
def cpMem (C S pw : ℕ) (L : List ℕ) (mB : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  fun x => if S + pw ≤ x ∧ x < S + pw + i then L.getD (x - (S + pw)) 0 else
    if x = C + 14 then i else mB x
theorem wp_cpLoop {G : EmuGen} {progs : List Program} {E : RAMEnv} (hL : LenOK G) (hW : 8 ≤ E.W)
    (hc : cfgOf E + 64 < 2 ^ E.W) {S pw lst : ℕ} {L : List ℕ} {mB : ℕ → ℕ}
    (h2 : mB (cfgOf E + 2) = S) (h3 : mB (cfgOf E + 3) = pw) (h15 : mB (cfgOf E + 15) = lst)
    (h34 : mB (cfgOf E + 34) = L.length) (hS : cfgOf E + 64 ≤ S) (hroom : S + pw + L.length < 2 ^ E.W)
    (hLm : ∀ j < L.length, mB (lst + j) = L.getD j 0) (hLlt : ∀ j < L.length, L.getD j 0 < 2 ^ E.W)
    (hLloc : ∀ j < L.length, lst + j < S ∧ (lst + j < cfgOf E ∨ cfgOf E + 64 ≤ lst + j)) :
    ∀ d i, L.length - i = d → i ≤ L.length → ∀ {Q : ℕ → (ℕ → ℕ) → Prop},
      (∀ c, c ≤ 100 * d + 20 → Q c (cpMem (cfgOf E) S pw L mB L.length)) →
      WP G progs E cpLoop (cpMem (cfgOf E) S pw L mB i) Q := by
  set C := cfgOf E with hC
  have hR : ∀ i < 64, ∀ m', (cR i).eval E m' = m' (C + i) % 2 ^ E.W := fun i hi m' => cR_eval hW hi hc m'
  have hlen : L.length < 2 ^ E.W := by omega
  have rd : ∀ i k, k < 64 → k ≠ 14 → cpMem C S pw L mB i (C + k) = mB (C + k) := by
    intro i k hk hk'
    simp only [cpMem]; rw [if_neg (by omega), if_neg (by omega)]
  have rd14 : ∀ i, cpMem C S pw L mB i (C + 14) = i := by
    intro i; simp only [cpMem]; rw [if_neg (by omega)]; simp
  intro d
  induction d with
  | zero =>
    intro i hd hi Q hQ
    have hi' : i = L.length := by omega
    subst hi'
    refine wp_loop (by simp [Ex.depth, cR, cA, cX]) ?_ (fun h => absurd ?_ h) hL
    · intro _; exact hQ _ (by simp [Ex.size, cR, cA, cX])
    · simp only [Ex.eval, hR 14 (by norm_num), hR 34 (by norm_num), rd14, rd _ 34 (by norm_num) (by norm_num),
        h34, Nat.mod_eq_of_lt hlen, lt_irrefl, if_false, Nat.zero_mod]
  | succ d ih =>
    intro i hd hi Q hQ
    have hil : i < L.length := by omega
    have hilt : i < 2 ^ E.W := by omega
    refine wp_loop (by simp [Ex.depth, cR, cA, cX]) (fun h => absurd h ?_) ?_ hL
    · simp only [Ex.eval, hR 14 (by norm_num), hR 34 (by norm_num), rd14, rd _ 34 (by norm_num) (by norm_num),
        h34, Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hilt, if_pos hil]
      rw [Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)]; omega
    intro _
    unfold cpBody
    have hloc := hLloc i hil
    refine wpS hL (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX])
      (A := S + pw + i) (V := L.getD i 0) ?_ ?_ ?_
    · simp only [Ex.eval, hR 14 (by norm_num), hR 2 (by norm_num), hR 3 (by norm_num), rd14,
        rd _ 2 (by norm_num) (by norm_num), rd _ 3 (by norm_num) (by norm_num), h2, h3,
        Nat.mod_eq_of_lt hilt]
      rw [Nat.mod_eq_of_lt (show S < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show pw < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt (show S + pw < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show S + pw + i < 2 ^ E.W by omega)]
    · simp only [Ex.eval, hR 14 (by norm_num), hR 15 (by norm_num), rd14,
        rd _ 15 (by norm_num) (by norm_num), h15, Nat.mod_eq_of_lt hilt]
      have hlst : lst < 2 ^ E.W := by omega
      rw [Nat.mod_eq_of_lt hlst, Nat.mod_eq_of_lt (show lst + i < 2 ^ E.W by omega)]
      simp only [cpMem]
      rw [if_neg (by omega), if_neg (by omega), hLm i hil, Nat.mod_eq_of_lt (hLlt i hil)]
    · refine wpS1 (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX])
        (cA_eval hW (by norm_num) hc _) (V := i + 1) ?_ ?_
      · simp only [Ex.eval, hR 14 (by norm_num)]
        rw [Function.update_of_ne (by omega), rd14, Nat.mod_eq_of_lt hilt,
          Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show i + 1 < 2 ^ E.W by omega)]
      · have e : Function.update (Function.update (cpMem C S pw L mB i) (S + pw + i) (L.getD i 0))
            (C + 14) (i + 1) = cpMem C S pw L mB (i + 1) := by
          funext x
          simp only [Function.update_apply, cpMem]
          by_cases hx : x = C + 14
          · subst hx; simp only [if_true]; rw [if_neg (by omega)]
          · rw [if_neg hx]
            by_cases hx2 : x = S + pw + i
            · subst hx2; rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]; congr 1; omega
            · rw [if_neg hx2]
              by_cases hx3 : S + pw ≤ x ∧ x < S + pw + i
              · rw [if_pos hx3, if_pos ⟨hx3.1, by omega⟩]
              · rw [if_neg hx3, if_neg (show ¬ (S + pw ≤ x ∧ x < S + pw + (i + 1)) by omega)]
                simp [hx]
        rw [e]
        exact ih (i + 1) (by omega) (by omega) (fun c hc' => hQ _ (by simp only [Ex.size, cR, cA, cX]; omega))
theorem wordsOf_mul_ge (Wc Mb : ℕ) (h : 1 ≤ Wc) : Mb ≤ wordsOf Wc Mb * Wc := by
  unfold wordsOf
  have h1 := Nat.div_add_mod (Mb + Wc - 1) Wc
  have h2 := Nat.mod_lt (Mb + Wc - 1) (show 0 < Wc by omega)
  rw [mul_comm] at h1
  omega
theorem wordsOf_mul_le (Wc Mb : ℕ) (h : 1 ≤ Wc) : wordsOf Wc Mb * Wc ≤ Mb + Wc - 1 := by
  unfold wordsOf
  have h1 := Nat.div_add_mod (Mb + Wc - 1) Wc
  rw [mul_comm] at h1
  omega
theorem lt_wordsOf {W M p : ℕ} (hW : 0 < W) (hp : p < M) : p / W < wordsOf W M := by
  unfold wordsOf
  have h := Nat.div_mul_le_self p W
  apply Nat.lt_of_succ_le
  rw [Nat.le_div_iff_mul_le hW, Nat.succ_mul]
  omega
theorem unpackW_packMem {W Wc M : ℕ} (hW : 0 < W) (hWc : 0 < Wc) (y : Fin M → ZMod 2) (g : Cfg)
    (hgW : g.Wc = Wc) (hblk : g.bo + g.Mb ≤ M) (mm : ℕ → ℕ)
    (hmm : ∀ x < wordsOf W M, mm x = packMem W y x) (a : ℕ) :
    unpackW W mm g a = packMem Wc (blockOf y g.bo g.Mb) a := by
  rw [cl_packMem_eq Wc hWc]
  unfold unpackW
  rw [hgW]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  unfold clBit
  by_cases h1 : a * Wc + i < g.Mb
  · rw [if_pos h1, dif_pos h1]
    have hpM : g.bo + a * Wc + i < M := by omega
    have e : bitAt W mm (g.bo + a * Wc + i) = bitAt W (packMem W y) (g.bo + a * Wc + i) := by
      unfold bitAt; rw [hmm _ (lt_wordsOf hW hpM)]
    rw [e, cl_bitAt_packMem W hW, dif_pos hpM]
    unfold blockOf
    rw [dif_pos (by omega)]
    first | (simp only [Nat.add_assoc]; done) | (congr 2; apply Fin.ext; simp only; omega) | (congr 1; apply Fin.ext; simp only; omega)
  · rw [if_neg h1, dif_neg h1, zero_mul]
theorem tbX_eval {E : RAMEnv} (hW : 8 ≤ E.W) {κ : Ex} {mm : ℕ → ℕ} {κv : ℕ} (hk : κ.eval E mm = κv)
    (hκa : E.det dTpl + 16 * κv + 16 ≤ 2 ^ E.W) : (tbX κ).eval E mm = E.det dTpl + 16 * κv := by
  simp only [tbX, Ex.eval, hk]
  rw [Nat.mod_eq_of_lt (cl_small hW (show dTpl < 256 by decide)),
    Nat.mod_eq_of_lt (show E.det dTpl < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (cl_small hW (show 16 < 256 by decide)),
    Nat.mod_eq_of_lt (show 16 * κv < 2 ^ E.W by omega), Nat.mod_eq_of_lt (by omega)]
theorem updL_out {C : ℕ} {idx : List ℕ} {f mm : ℕ → ℕ} (hidx : ∀ j ∈ idx, j < 64) {x : ℕ}
    (hx : x < C ∨ C + 64 ≤ x) : updL C idx f mm x = mm x := by
  unfold updL
  rw [if_neg]
  rintro ⟨h1, h2⟩
  have := hidx _ h2
  omega
theorem updL_in {C : ℕ} {idx : List ℕ} {f mm : ℕ → ℕ} {j : ℕ} (hj : j ∈ idx) :
    updL C idx f mm (C + j) = f j := by
  unfold updL; rw [if_pos ⟨by omega, by simpa using hj⟩]; simp
theorem updL_nin {C : ℕ} {idx : List ℕ} {f mm : ℕ → ℕ} {j : ℕ} (hj : j ∉ idx) :
    updL C idx f mm (C + j) = mm (C + j) := by
  unfold updL; rw [if_neg (by simpa using hj)]
theorem cpMem_zero (C S pw : ℕ) (L : List ℕ) (mB : ℕ → ℕ) :
    cpMem C S pw L mB 0 = Function.update mB (C + 14) 0 := by
  funext x; simp only [cpMem, Function.update_apply]; rw [if_neg (by omega)]
theorem cpMem_out {C S pw : ℕ} {L : List ℕ} {mB : ℕ → ℕ} {i x : ℕ}
    (h1 : ¬ (S + pw ≤ x ∧ x < S + pw + i)) (h2 : x ≠ C + 14) : cpMem C S pw L mB i x = mB x := by
  simp only [cpMem]; rw [if_neg h1, if_neg h2]
theorem cpMem_in {C S pw : ℕ} {L : List ℕ} {mB : ℕ → ℕ} {i j : ℕ} (hj : j < i) :
    cpMem C S pw L mB i (S + pw + j) = L.getD j 0 := by
  simp only [cpMem]; rw [if_pos ⟨by omega, by omega⟩]; congr 1; omega
def L1d (κ lst len v1 : Ex) : List (ℕ × Ex) :=
  [(13, tbX κ), (15, lst), (34, len), (17, v1), (16, .c 0), (19, .c 0), (20, .c 0), (21, .c 0),
    (22, .c 0), (23, .c 0), (24, .c 0), (25, .c 0), (26, .c 0), (27, .c 0), (28, .c 0), (29, .c 0),
    (30, .c 0), (31, .c 0)]
def f1d (tb lv nv v1v : ℕ) (i : ℕ) : ℕ :=
  if i = 13 then tb else if i = 15 then lv else if i = 34 then nv else if i = 17 then v1v else 0
def fpSt : St := .store fpA (.add (.m fpA) (tfX tRS))
def decCall (κ : Ex) (k : ℕ) (lst len v1 v2 : Ex) : St :=
  .seq (.store (cA 18) v2) (stList (L1d κ lst len v1) (stList (L2 tFuelDec)
    (.seq (.store (cA 14) (.c 0)) (.seq cpLoop (.seq fpSt (.emu k dCfg))))))
theorem wp_decCall {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : EmuOK G)
    {κ lst len v1 v2 : Ex} {k : ℕ} (hκ : κ.depth ≤ 8) (hl : lst.depth ≤ 8) (hlen : len.depth ≤ 8)
    (h1 : v1.depth ≤ 8) (h2 : v2.depth ≤ 8)
    {M : ℕ} {m : ℕ → ℕ} (hctx : CallCtx E M m) (y : Fin M → ZMod 2)
    (hy : ∀ a < wordsOf E.W M, m a = packMem E.W y a)
    (htpl : TplOK E M m (tplAt E.det (κ.eval E m)))
    (Ec : RAMEnv) (hag : TplAgree E Ec (tplAt E.det (κ.eval E m)))
    (hEcW : Ec.W = (tplAt E.det (κ.eval E m)).Wc)
    (L : List ℕ) (hL : L.length = len.eval E m)
    (hLm : ∀ i < L.length, m (lst.eval E m + i) = L.getD i 0)
    (hLroom : (tplAt E.det (κ.eval E m)).pw + L.length ≤ (tplAt E.det (κ.eval E m)).vsize)
    (hv1 : v1.eval E m ≤ 2 ^ (tplAt E.det (κ.eval E m)).Wc)
    (hv2 : v2.eval E m ≤ 2 ^ (tplAt E.det (κ.eval E m)).Wc)
    (hκI : CfgIndep E κ m) (hlI : CfgIndep E lst m) (hnI : CfgIndep E len m) (h1I : CfgIndep E v1 m)
    (hsz : κ.size + lst.size + len.size + v1.size + v2.size ≤ 500)
    (hκa : E.det dTpl + 16 * κ.eval E m + 16 ≤ 2 ^ E.W)
    (hLloc : ∀ i < L.length, (lst.eval E m + i < cfgOf E ∨ cfgOf E + 64 ≤ lst.eval E m + i) ∧
      lst.eval E m + i < m (fpCell E))
    (hLlt : ∀ i < L.length, L.getD i 0 < 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m',
      let t := tplAt E.det (κ.eval E m)
      let g := tplCfg t (m (fpCell E)) t.fuelDec
      let c0 : RAMState := ⟨0, fun r => if r.val = 1 then v1.eval E m else
          if r.val = 2 then v2.eval E m else 0,
        fun a => if a < t.pw then packMem t.Wc (blockOf y t.bo t.Mb) a else L.getD (a - t.pw) 0⟩
      let P := progs.getD k []
      (∀ x, x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ fpCell E → m' x = m x) →
      m' (fpCell E) = m (fpCell E) + t.RS → Fresh m' (m (fpCell E) + t.RS) →
      readCfg m' (cfgOf E) = g →
      ((∃ kk ≤ t.fuelDec, Halted P ((step P Ec)^[kk] c0) ∧
          (∀ j < kk, ¬ Halted P ((step P Ec)^[j] c0)) ∧ m' (cfgOf E + 32) = 1 ∧
          (∀ i : Fin 16, m' (cfgOf E + 16 + i.val) = ((step P Ec)^[kk] c0).regs i) ∧
          (∀ a < t.vsize, VV E.W m' g a = ((step P Ec)^[kk] c0).mem a) ∧
          (∀ a, t.vsize ≤ a → ((step P Ec)^[kk] c0).mem a = 0) ∧
          (∀ a < t.pw, m' (g.flag a) ≤ 1) ∧
          c ≤ callK * (kk + L.length + 1)) ∨
       ((∀ kk ≤ t.fuelDec, ¬ Halted P ((step P Ec)^[kk] c0)) ∧ m' (cfgOf E + 32) = 0 ∧
          c ≤ callK * (t.fuelDec + L.length + 1))) → Q c m') :
    WP G progs E (decCall κ k lst len v1 v2) m Q := by
  have hLen := hG.1
  obtain ⟨hW, hcfgeq, hpay, hfpge, hfresh, hMlt, hTW⟩ := hctx
  obtain ⟨tWc1, tWcle, tvs, tRSge, troom, ⟨tfd, tfu⟩, tdet, tperm, tcoeff, tpwle, tpweq, tblk⟩ := htpl
  set C := cfgOf E with hC
  set κv := κ.eval E m with hκv
  set t := tplAt E.det κv with ht
  set fp := m (fpCell E) with hfp
  set tb := E.det dTpl + 16 * κv with htb
  set lv := lst.eval E m with hlv
  set nv := len.eval E m with hnv
  set v1v := v1.eval E m with hv1v
  set v2v := v2.eval E m with hv2v
  have hfpc : fpCell E = vbOf E + 2 := rfl
  have hc : C + 64 < 2 ^ E.W := by omega
  have hCfp : C + 64 ≤ fp := by omega
  have hfpC : fpCell E < C := by omega
  have hW2 : E.W < 2 ^ E.W := cl_W_lt
  have hmul1 := wordsOf_mul_ge t.Wc t.Mb tWc1
  have hmul2 := wordsOf_mul_le t.Wc t.Mb tWc1
  rw [← tpweq] at hmul1 hmul2
  have hlen' : L.length = nv := hL
  have e0 : E.det (tb + 0) = t.Wc := rfl
  have e1 : E.det (tb + 1) = t.fuelDec := rfl
  have e3 : E.det (tb + 3) = t.pw := rfl
  have e4 : E.det (tb + 4) = t.bo := rfl
  have e5 : E.det (tb + 5) = t.Mb := rfl
  have e6 : E.det (tb + 6) = t.detBase := rfl
  have e7 : E.det (tb + 7) = t.permOff := rfl
  have e8 : E.det (tb + 8) = t.permCnt := rfl
  have e9 : E.det (tb + 9) = t.coeffOff := rfl
  have e10 : E.det (tb + 10) = t.coeffCnt := rfl
  have e11 : E.det (tb + 11) = t.vsize := rfl
  have e12 : E.det (tb + 12) = t.RS := rfl
  set m1 := Function.update m (C + 18) v2v with hm1
  have hm1o : ∀ x, (x < C ∨ C + 64 ≤ x) → m1 x = m x := fun x hx => by
    rw [hm1, Function.update_of_ne (by omega)]
  set idx1 := (L1d κ lst len v1).map Prod.fst with hidx1
  set m2 := updL C idx1 (f1d tb lv nv v1v) m1 with hm2
  have hi1 : ∀ j ∈ idx1, j < 64 := by intro j hj; simp [hidx1, L1d] at hj; omega
  set idx2 := (L2 tFuelDec).map Prod.fst with hidx2
  have hi2 : ∀ j ∈ idx2, j < 64 := by intro j hj; simp [hidx2, L2] at hj; omega
  set m3 := updL C idx2 (f2 E tFuelDec tb fp) m2 with hm3
  have hm3o : ∀ x, (x < C ∨ C + 64 ≤ x) → m3 x = m x := fun x hx => by
    rw [hm3, updL_out hi2 hx, hm2, updL_out hi1 hx, hm1o x hx]
  set m5 := cpMem C fp t.pw L m3 L.length with hm5
  set m6 := Function.update m5 (fpCell E) (fp + t.RS) with hm6
  have m3c : ∀ i, i ∉ idx2 → m3 (C + i) = m2 (C + i) := fun i h => updL_nin h
  have m3f : ∀ i ∈ idx2, m3 (C + i) = f2 E tFuelDec tb fp i := fun i h => updL_in h
  have m2f : ∀ i ∈ idx1, m2 (C + i) = f1d tb lv nv v1v i := fun i h => updL_in h
  have m2c : ∀ i, i ∉ idx1 → m2 (C + i) = m1 (C + i) := fun i h => updL_nin h
  have m6c : ∀ i, i < 64 → i ≠ 14 → m6 (C + i) = m3 (C + i) := by
    intro i hi h14
    rw [hm6, Function.update_of_ne (by omega), hm5, cpMem_out (by omega) (by omega)]
  have m6o : ∀ x, (x < C ∨ C + 64 ≤ x) → x ≠ fpCell E →
      ¬ (fp + t.pw ≤ x ∧ x < fp + t.pw + L.length) → m6 x = m x := by
    intro x hx hne hcp
    rw [hm6, Function.update_of_ne hne, hm5, cpMem_out hcp (by omega), hm3o x hx]
  have m6cp : ∀ j < L.length, m6 (fp + t.pw + j) = L.getD j 0 := by
    intro j hj
    rw [hm6, Function.update_of_ne (by omega), hm5, cpMem_in hj]
  have m6fp : m6 (fpCell E) = fp + t.RS := by rw [hm6, Function.update_self]
  have bWc : t.Wc < 2 ^ E.W := by omega
  have bpw : t.pw < 2 ^ E.W := by omega
  have bbo : t.bo < 2 ^ E.W := by omega
  have bMb : t.Mb < 2 ^ E.W := by omega
  have bdb : t.detBase < 2 ^ E.W := by omega
  have bpo : t.permOff < 2 ^ E.W := by omega
  have bpc : t.permCnt < 2 ^ E.W := by omega
  have bco : t.coeffOff < 2 ^ E.W := by omega
  have bcc : t.coeffCnt < 2 ^ E.W := by omega
  have bvs : t.vsize < 2 ^ E.W := by omega
  have bRS : t.RS < 2 ^ E.W := by omega
  have bfp : fp < 2 ^ E.W := by omega
  have mem2 : ∀ i ∈ idx2, m6 (C + i) = f2 E tFuelDec tb fp i := fun i h => by
    rw [m6c i (hi2 i h) (by rintro rfl; simp [hidx2, L2] at h), m3f i h]
  have fq : ∀ i ∈ idx2, i ≠ 1 → i ≠ 2 → i ≠ 12 → m6 (C + i) = E.det (tb + i) % 2 ^ E.W := by
    intro i hi a b c; rw [mem2 i hi]; simp only [f2, if_neg a, if_neg b, if_neg c]
  have c0 : m6 C = t.Wc := by
    have := fq 0 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num)
    rw [Nat.add_zero] at this; rw [this]; exact Nat.mod_eq_of_lt bWc
  have c1 : m6 (C + 1) = t.fuelDec := by
    rw [mem2 1 (by simp [hidx2, L2])]; simp only [f2, if_pos rfl]; exact Nat.mod_eq_of_lt tfd
  have c2 : m6 (C + 2) = fp := by
    rw [mem2 2 (by simp [hidx2, L2])]; simp only [f2]; rw [if_neg (by norm_num), if_pos (by trivial)]
    exact Nat.mod_eq_of_lt bfp
  have c3 : m6 (C + 3) = t.pw := by
    rw [fq 3 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e3, Nat.mod_eq_of_lt bpw]
  have c4 : m6 (C + 4) = t.bo := by
    rw [fq 4 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e4, Nat.mod_eq_of_lt bbo]
  have c5 : m6 (C + 5) = t.Mb := by
    rw [fq 5 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e5, Nat.mod_eq_of_lt bMb]
  have c6 : m6 (C + 6) = t.detBase := by
    rw [fq 6 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e6, Nat.mod_eq_of_lt bdb]
  have c7 : m6 (C + 7) = t.permOff := by
    rw [fq 7 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e7, Nat.mod_eq_of_lt bpo]
  have c8 : m6 (C + 8) = t.permCnt := by
    rw [fq 8 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e8, Nat.mod_eq_of_lt bpc]
  have c9 : m6 (C + 9) = t.coeffOff := by
    rw [fq 9 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e9, Nat.mod_eq_of_lt bco]
  have c10 : m6 (C + 10) = t.coeffCnt := by
    rw [fq 10 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e10, Nat.mod_eq_of_lt bcc]
  have c11 : m6 (C + 11) = t.vsize := by
    rw [fq 11 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num), e11, Nat.mod_eq_of_lt bvs]
  have c12 : m6 (C + 12) = E.W := by
    rw [mem2 12 (by simp [hidx2, L2])]; simp only [f2]
    rw [if_neg (by norm_num), if_neg (by norm_num), if_pos (by trivial)]
  have c13 : m6 (C + 13) = tb := by
    rw [m6c 13 (by norm_num) (by norm_num), m3c 13 (by simp [hidx2, L2]), m2f 13 (by simp [hidx1, L1d])]
    simp [f1d]
  have c15 : m6 (C + 15) = lv := by
    rw [m6c 15 (by norm_num) (by norm_num), m3c 15 (by simp [hidx2, L2]), m2f 15 (by simp [hidx1, L1d])]
    simp [f1d]
  have c34 : m6 (C + 34) = nv := by
    rw [m6c 34 (by norm_num) (by norm_num), m3c 34 (by simp [hidx2, L2]), m2f 34 (by simp [hidx1, L1d])]
    simp [f1d]
  have creg : ∀ i < 16, m6 (C + 16 + i) = if i = 1 then v1v else if i = 2 then v2v else 0 := by
    intro i hi
    rw [show C + 16 + i = C + (16 + i) by ring, m6c _ (by omega) (by omega),
      m3c _ (by simp [hidx2, L2]; omega)]
    by_cases h2 : i = 2
    · subst h2; rw [m2c _ (by simp [hidx1, L1d]), hm1, Function.update_self]; simp
    · rw [m2f _ (by simp [hidx1, L1d]; omega)]
      simp only [f1d]
      split_ifs <;> omega
  have hg : readCfg m6 C = tplCfg t fp t.fuelDec := by
    simp only [readCfg, tplCfg, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  have m3e : ∀ i, i < 64 → i ≠ 14 → m3 (C + i) = m6 (C + i) := fun i h1 h2 => (m6c i h1 h2).symm
  have hm2fp : m2 (fpCell E) = fp := by
    rw [hm2, updL_out hi1 (Or.inl hfpC), hm1o _ (Or.inl hfpC)]
  unfold decCall
  refine wpS hLen (by simp [Ex.depth, cA, cX]) (by omega) (cA_eval hW (by norm_num) hc m) (V := v2v) rfl ?_
  refine wp_stList hLen hW hc (fun x => x < C ∨ C + 64 ≤ x) m (f1d tb lv nv v1v) _ (L1d κ lst len v1) ?_
    m1 hm1o ?_
  · intro p hp
    simp only [L1d, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, by simp [Ex.depth, tbX]; omega, by simp only; omega, fun mm h => ?_⟩
      rw [tbX_eval hW (hκI mm h) hκa]; rfl
    · refine ⟨by norm_num, by simp only; omega, by simp only; omega, fun mm h => ?_⟩
      rw [hlI mm h]; rfl
    · refine ⟨by norm_num, by simp only; omega, by simp only; omega, fun mm h => ?_⟩
      rw [hnI mm h]; rfl
    · refine ⟨by norm_num, by simp only; omega, by simp only; omega, fun mm h => ?_⟩
      rw [h1I mm h]; rfl
    all_goals exact ⟨by norm_num, by simp [Ex.depth], by simp only; omega, fun mm h => by simp [Ex.eval, f1d]⟩
  rw [← hC, ← hidx1, ← hm2]
  refine wp_L2 hLen hW hc hTW (by omega) (fo := tFuelDec) (tb := tb) (by decide) (by omega) _
    (by rw [← m3c 13 (by simp [hidx2, L2]), m3e 13 (by norm_num) (by norm_num), c13]) ?_
  rw [hm2fp, ← hC, ← hidx2, ← hm3]
  refine wpS hLen (by simp [Ex.depth, cA, cX]) (by simp [Ex.depth]) (cA_eval hW (by norm_num) hc m3)
    (V := 0) (by simp [Ex.eval]) ?_
  rw [← cpMem_zero C fp t.pw L m3]
  refine wp_seq ?_ hLen
  refine wp_cpLoop hLen hW hc (S := fp) (pw := t.pw) (lst := lv) (L := L) (mB := m3)
    ((m3e 2 (by norm_num) (by norm_num)).trans c2) ((m3e 3 (by norm_num) (by norm_num)).trans c3)
    ((m3e 15 (by norm_num) (by norm_num)).trans c15)
    ((m3e 34 (by norm_num) (by norm_num)).trans (c34.trans hlen'.symm)) hCfp (by omega)
    (fun j hj => by rw [hm3o _ (hLloc j hj).1, hLm j hj]) hLlt
    (fun j hj => ⟨(hLloc j hj).2, (hLloc j hj).1⟩) (L.length - 0) 0 rfl (by omega) ?_
  intro c3 hc3
  beta_reduce
  unfold fpSt
  refine wpS hLen (by simp [Ex.depth, fpA]) (by simp [Ex.depth, fpA, tfX, cR, cA, cX])
    (fpA_eval hW (by omega) _) (V := fp + t.RS) ?_ ?_
  · have h5fp : m5 (fpCell E) = fp := by
      rw [hm5, cpMem_out (by omega) (by omega), hm3o _ (Or.inl hfpC)]
    have h513 : m5 (C + 13) = tb := by
      rw [hm5, cpMem_out (by omega) (by omega), m3e 13 (by norm_num) (by norm_num), c13]
    rw [← hm5]
    simp only [Ex.eval, fpA_eval hW (by omega), h5fp, tfX_eval hW hc (f := tRS) (show tb + tRS < 2 ^ E.W by unfold tRS; omega) (by decide) h513]
    rw [Nat.mod_eq_of_lt bfp, show E.det (tb + tRS) = t.RS from rfl, Nat.mod_eq_of_lt bRS, Nat.mod_eq_of_lt (by omega)]
  rw [← hm5, ← hm6]
  have hcs : childStart E.W m6 C = ⟨0, fun r => if r.val = 1 then v1v else if r.val = 2 then v2v else 0,
      fun a => if a < t.pw then packMem t.Wc (blockOf y t.bo t.Mb) a else L.getD (a - t.pw) 0⟩ := by
    unfold childStart
    rw [hg]
    simp only [tplCfg, RAMState.mk.injEq, true_and]
    constructor
    · funext r
      exact creg r.val r.isLt
    · funext a
      unfold VV
      simp only [Cfg.flag]
      by_cases ha : a < t.pw
      · have hfl0 : m6 (fp + t.vsize + a) = 0 := by
          rw [m6o _ (Or.inr (by omega)) (by omega) (by omega)]; exact hfresh _ (by omega)
        have h1 : a < t.vsize := by omega
        simp only [h1, ha, hfl0, and_self, if_true]
        refine unpackW_packMem (Wc := t.Wc) (by omega) (by omega) y _ rfl tblk m6 ?_ a
        intro x hx
        have hxC : x < C := by omega
        rw [m6o x (Or.inl hxC) (by omega) (by omega)]; exact hy x hx
      · simp only [ha, false_and, if_false]
        by_cases hv : a < t.vsize
        · simp only [hv, if_true]
          by_cases hl : a < t.pw + L.length
          · rw [show fp + a = fp + t.pw + (a - t.pw) by omega, m6cp _ (by omega)]
          · rw [m6o _ (Or.inr (by omega)) (by omega) (by omega), hfresh _ (by omega)]
            rw [List.getD_eq_default _ _ (by omega)]
        · simp only [hv, if_false]; rw [List.getD_eq_default _ _ (by omega)]
  refine hG.2 progs k dCfg E Ec m6 _ (cl_small hW (by decide)) ?_ ?_ ?_
  · show EmuAgree E Ec (readCfg m6 C); rw [hg]; exact hag
  · show EmuPre E.W m6 C
    unfold EmuPre
    simp only [hg, tplCfg, Cfg.top, Cfg.flag]
    have hdiv : (t.bo + t.pw * t.Wc) / E.W ≤ wordsOf E.W M := by
      unfold wordsOf; exact Nat.div_le_div_right (by omega)
    refine ⟨tWc1, tWcle, tvs, by omega, hc, Or.inl hCfp, tfd, tdet, by omega, by omega, hmul1, by omega,
      by omega, by omega, ?_, ?_, c12, bpc, bcc⟩
    · intro i hi; rw [creg i hi]; split_ifs <;> omega
    · intro a ha
      rw [m6o _ (Or.inr (by omega)) (by omega) (by omega)]; exact hfresh _ (by omega)
  · intro c m' hpost
    change EmuPost E.W Ec (progs.getD k []) C m6 m' c at hpost
    unfold EmuPost at hpost
    simp only [hg, hcs, tplCfg, Cfg.top] at hpost
    obtain ⟨hfr, hcase⟩ := hpost
    have hrc : readCfg m' C = tplCfg t fp t.fuelDec := by
      rw [← hg]; apply readCfg_congr; intro i hi; exact hfr _ (Or.inl (by omega)) (Or.inl (by omega))
    refine hQ _ m' ?_ ?_ ?_ hrc ?_
    · intro x hx1 hx2 hx3; rw [hfr x (Or.inl hx1) (by omega)]; exact m6o x hx2 hx3 (by omega)
    · rw [hfr _ (Or.inl (by omega)) (Or.inl (by omega)), m6fp]
    · intro x hx
      rw [hfr x (Or.inr (by omega)) (Or.inr (by omega)), m6o x (Or.inr (by omega)) (by omega) (by omega)]
      exact hfresh _ (by omega)
    · rcases hcase with ⟨kk, hkk, hH, hfirst, h32, hce, hregs, hVV, hz, hTO, -⟩ | ⟨hnh, h32, hce⟩
      · left
        refine ⟨kk, hkk, hH, hfirst, h32, hregs, hVV, hz, fun a ha => ?_, ?_⟩
        · have hf := hTO.2.2.2 a ha
          split_ifs at hf
          · exact hf.le
          · exact hf.le.trans (by norm_num)
        simp only [stCost, L1d, L2, List.map, List.sum_cons, List.sum_nil, Ex.size, tbX, tfX, cR, cA, cX,
          fpA, wX, callK, emuK] at hce hc3 ⊢
        omega
      · right
        refine ⟨hnh, h32, ?_⟩
        simp only [stCost, L1d, L2, List.map, List.sum_cons, List.sum_nil, Ex.size, tbX, tfX, cR, cA, cX,
          fpA, wX, callK, emuK] at hce hc3 ⊢
        omega
theorem cl_step_halted {P : Program} {E : RAMEnv} {s : RAMState} (h : Halted P s) : step P E s = s := by
  unfold Halted at h
  unfold step
  split at h
  · rename_i heq; simp [heq]
  · exact h.elim
theorem iter_halted {P : Program} {E : RAMEnv} {s : RAMState} (h : Halted P s) (n : ℕ) :
    (step P E)^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, cl_step_halted h, ih]
theorem packMem_ge {W M : ℕ} (hW : 0 < W) (y : Fin M → ZMod 2) {a : ℕ} (ha : wordsOf W M ≤ a) :
    packMem W y a = 0 := by
  unfold packMem
  apply Finset.sum_eq_zero
  intro p _
  have := lt_wordsOf hW p.isLt
  rw [if_neg (by omega)]
end LinearSetReconciliation327.Main.Z
end


