-- Prove2me | Definitions.hex_35.hex_dd.Def_LinearSetReconciliation327_Main_ZR_Dec01
-- name    : LinearSetReconciliation327_Main_ZR_Dec01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:35:45.667971+00:00
-- url     : https://prove2.me/theorems/35dd9ac0-f05f-5a6c-a2b0-73eb9bc4dd4f
-- title:
--   Theorem 6.5 library chunk Dec01
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_8b.hex_2f.Def_LinearSetReconciliation327_Main_ZR_Calls2

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
open Finset
open Classical in
noncomputable def pbit {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) : ℕ :=
  if ∃ p : Fin M, p.val = q ∧ y p = 1 then 1 else 0
theorem pbit_le {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) : pbit y q ≤ 1 := by
  unfold pbit; split_ifs <;> omega
theorem pbit_eq_one {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) :
    pbit y q = 1 ↔ ∃ p : Fin M, p.val = q ∧ y p = 1 := by
  unfold pbit; split_ifs with h <;> simp [h]
theorem d01_bits_sum_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega
theorem d01_bits_sum_bit (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w k : ℕ) (hk : k < w) :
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
        Nat.div_eq_of_lt (d01_bits_sum_lt f hf k), Nat.zero_add]
      have := hf k; omega
theorem d01_packMem_bits (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a = ∑ b ∈ range W, pbit y (a * W + b) * 2 ^ b := by
  classical
  have hR : ∑ b ∈ range W, pbit y (a * W + b) * 2 ^ b
      = ∑ b ∈ (range W).filter (fun b => ∃ p : Fin M, p.val = a * W + b ∧ y p = 1), 2 ^ b := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro b _
    by_cases h : ∃ p : Fin M, p.val = a * W + b ∧ y p = 1
    · rw [if_pos h, (pbit_eq_one y _).2 h, one_mul]
    · rw [if_neg h]
      have : pbit y (a * W + b) = 0 := by
        have h1 := pbit_le y (a * W + b)
        have h2 : pbit y (a * W + b) ≠ 1 := fun e => h ((pbit_eq_one y _).1 e)
        omega
      rw [this, zero_mul]
  rw [hR, packMem]
  have hL : (∑ p : Fin M, (if p.val / W = a ∧ y p = 1 then 2 ^ (p.val % W) else 0))
      = ∑ b ∈ (Finset.univ.filter (fun p : Fin M => p.val / W = a ∧ y p = 1)).image
          (fun p => p.val % W), 2 ^ b := by
    rw [Finset.sum_image]
    · rw [Finset.sum_filter]
    · intro p hp p' hp' heq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp hp'
      have heq' : p.val % W = p'.val % W := heq
      refine Fin.ext ?_
      rw [← Nat.div_add_mod p.val W, hp.1, ← Nat.div_add_mod p'.val W, hp'.1, heq']
  rw [hL]
  have himg : (Finset.univ.filter (fun p : Fin M => p.val / W = a ∧ y p = 1)).image
        (fun p => p.val % W)
      = (Finset.range W).filter (fun b => ∃ p : Fin M, p.val = a * W + b ∧ y p = 1) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, Finset.mem_range, true_and]
    constructor
    · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
      refine ⟨Nat.mod_lt _ hW, p, ?_, hp2⟩
      rw [← hp1, Nat.mul_comm]
      exact (Nat.div_add_mod p.val W).symm
    · rintro ⟨hb, p, hp, hp2⟩
      refine ⟨p, ⟨?_, hp2⟩, ?_⟩
      · rw [hp, Nat.mul_comm a W, Nat.mul_add_div hW, Nat.div_eq_of_lt hb, Nat.add_zero]
      · rw [hp, Nat.mul_comm a W, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  rw [himg]
theorem d01_packMem_lt (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a < 2 ^ W := by
  rw [d01_packMem_bits W hW]
  exact d01_bits_sum_lt (fun b => pbit y (a * W + b)) (fun k => pbit_le y _) W
theorem d01_packMem_bit (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (q : ℕ) :
    packMem W y (q / W) / 2 ^ (q % W) % 2 = pbit y q := by
  rw [d01_packMem_bits W hW]
  rw [d01_bits_sum_bit (fun b => pbit y (q / W * W + b)) (fun k => pbit_le y _) W (q % W)
    (Nat.mod_lt _ hW)]
  rw [Nat.div_add_mod']
theorem div_lt_wordsOf {W n p : ℕ} (hW : 0 < W) (hp : p < n) : p / W < wordsOf W n := by
  unfold wordsOf
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul]
  have := Nat.div_mul_le_self p W
  omega
theorem hintMem_nil_lt {W M : ℕ} (y : Fin M → ZMod 2) {a : ℕ} (h : a < wordsOf W M) :
    hintMem W y [] a = packMem W y a := by simp [hintMem, h]
theorem hintMem_nil_ge {W M : ℕ} (y : Fin M → ZMod 2) {a : ℕ} (h : wordsOf W M ≤ a) :
    hintMem W y [] a = 0 := by simp [hintMem, Nat.not_lt.2 h]
def eVB : Ex := .det (.c dVB)
def eCell (k : ℕ) : Ex := .add eVB (.c k)
def eRd (k : ℕ) : Ex := .m (eCell k)
def eN : Ex := .det (.c dN)
def eTW : Ex := .det (.c dTW)
def eFree : Ex := .det (.c dFree)
def eT : Ex := .det (.c dT)
section Eval
variable {E : RAMEnv} {m : ℕ → ℕ}
theorem ev_c {v : ℕ} (h : v < 2 ^ E.W) : (Ex.c v).eval E m = v := Nat.mod_eq_of_lt h
theorem ev_detc {k : ℕ} (hk : k < 2 ^ E.W) (hd : E.det k < 2 ^ E.W) :
    (Ex.det (.c k)).eval E m = E.det k := by
  show E.det (k % 2 ^ E.W) % 2 ^ E.W = _
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd]
theorem ev_add {a b : Ex} (h : a.eval E m + b.eval E m < 2 ^ E.W) :
    (Ex.add a b).eval E m = a.eval E m + b.eval E m := Nat.mod_eq_of_lt h
theorem ev_add_eq {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x + y < 2 ^ E.W) : (Ex.add a b).eval E m = x + y := by
  have h' : a.eval E m + b.eval E m < 2 ^ E.W := by rw [ha, hb]; exact h
  rw [ev_add h', ha, hb]
theorem ev_m (a : Ex) : (Ex.m a).eval E m = m (a.eval E m) % 2 ^ E.W := rfl
theorem small_lt (hW : 8 ≤ E.W) {k : ℕ} (hk : k < 256) : k < 2 ^ E.W :=
  lt_of_lt_of_le (by simpa using hk) (Nat.pow_le_pow_right (by norm_num) hW)
theorem ev_vb (hW : 8 ≤ E.W) (hV : E.det dVB < 2 ^ E.W) : eVB.eval E m = E.det dVB :=
  ev_detc (small_lt hW (by decide)) hV
theorem d01_ev_cell (hW : 8 ≤ E.W) (hV : E.det dVB + 4096 < 2 ^ E.W) {k : ℕ} (hk : k ≤ 4096) :
    (eCell k).eval E m = E.det dVB + k := by
  unfold eCell
  rw [ev_add, ev_vb hW (by omega), ev_c (by omega)] <;>
  rw [ev_vb hW (by omega), ev_c (by omega)]; omega
theorem d01_ev_rd (hW : 8 ≤ E.W) (hV : E.det dVB + 4096 < 2 ^ E.W) {k : ℕ} (hk : k ≤ 4096) :
    (eRd k).eval E m = m (E.det dVB + k) % 2 ^ E.W := by
  unfold eRd; rw [ev_m, d01_ev_cell hW hV hk]
theorem d01_ev_rd' (hW : 8 ≤ E.W) (hV : E.det dVB + 4096 < 2 ^ E.W) {k : ℕ} (hk : k ≤ 4096)
    (hv : m (E.det dVB + k) < 2 ^ E.W) :
    (eRd k).eval E m = m (E.det dVB + k) := by
  rw [d01_ev_rd hW hV hk, Nat.mod_eq_of_lt hv]
end Eval
section WPH
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem wp_st {a v : Ex} {m : ℕ → ℕ} {Q : ℕ → (ℕ → ℕ) → Prop} (ha : a.depth ≤ 16)
    (hv : v.depth ≤ 15) {A V : ℕ} (hA : a.eval E m = A) (hV : v.eval E m = V)
    (h : Q (a.size + v.size + 1) (Function.update m A V)) : WP G progs E (.store a v) m Q :=
  wp_store ha hv (by rw [hA, hV]; exact h)
theorem wp_loop_count (hG : LenOK G) {c : Ex} {s : St} (hc : c.depth ≤ 16)
    (I : ℕ → (ℕ → ℕ) → Prop) (A : ℕ) (F : (ℕ → ℕ) → Prop)
    (hstep : ∀ k m, I k m → c.eval E m ≠ 0 → 0 < k ∧
      WP G progs E s m (fun c1 m1 => c.size + 1 + c1 + 1 ≤ A ∧ I (k - 1) m1))
    (hexit : ∀ k m, I k m → c.eval E m = 0 → F m) :
    ∀ k m, I k m → WP G progs E (.loop c s) m (fun c' m' => c' ≤ A * k + (c.size + 1) ∧ F m') := by
  intro k
  induction k with
  | zero =>
    intro m hI
    refine wp_loop hc (fun h0 => ⟨by omega, hexit 0 m hI h0⟩) (fun h1 => ?_)
    exact absurd (hstep 0 m hI h1).1 (lt_irrefl 0)
  | succ k ih =>
    intro m hI
    refine wp_loop hc (fun h0 => ⟨by rw [Nat.mul_succ]; omega, hexit _ m hI h0⟩) (fun h1 => ?_)
    refine wp_mono (hstep _ m hI h1).2 ?_
    rintro c1 m1 ⟨hA, hI1⟩
    rw [Nat.add_sub_cancel] at hI1
    refine wp_mono (ih m1 hI1) ?_
    rintro c2 m2 ⟨hc2, hF⟩
    exact ⟨by rw [Nat.mul_succ]; omega, hF⟩
end WPH
theorem map_range_getD (L : List ℕ) :
    (List.range L.length).map (fun i => L.getD i 0) = L := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
def dec0Body : St :=
  .seq (.ite (.band (.shr (.m (.div (eRd 3) eTW)) (.mod (eRd 3) eTW)) (.c 1))
          (.seq (.store (.add (eRd 0) (eRd 1)) (eRd 3)) (.store (eCell 1) (.add (eRd 1) (.c 1))))
          .skip)
       (.store (eCell 3) (.add (eRd 3) (.c 1)))
def dec0St : St :=
  .seq (.store (eCell 0) eFree) (.seq (.store (eCell 1) (.c 0)) (.seq (.store (eCell 3) (.c 0))
    (.loop (.lt (eRd 3) eN) dec0Body)))
noncomputable def setBits {M : ℕ} (y : Fin M → ZMod 2) (p : ℕ) : List ℕ :=
  (List.range p).filter (fun q => decide (pbit y q = 1))
theorem setBits_succ {M : ℕ} (y : Fin M → ZMod 2) (p : ℕ) :
    setBits y (p + 1) = setBits y p ++ (if pbit y p = 1 then [p] else []) := by
  unfold setBits
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : pbit y p = 1 <;> simp [h]
theorem setBits_length_le {M : ℕ} (y : Fin M → ZMod 2) (p : ℕ) : (setBits y p).length ≤ p := by
  unfold setBits
  exact (List.length_filter_le _ _).trans (by simp)
theorem setBits_support {n : ℕ} (y : Fin n → ZMod 2) :
    (setBits y n).Nodup ∧ ∀ v : ℕ, v ∈ setBits y n ↔ ∃ i : Fin n, i.val = v ∧ y i = 1 := by
  refine ⟨List.Nodup.filter _ List.nodup_range, fun v => ?_⟩
  unfold setBits
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff, pbit_eq_one]
  constructor
  · exact fun h => h.2
  · rintro ⟨i, hi, hy⟩; exact ⟨hi ▸ i.isLt, i, hi, hy⟩
theorem outList_outState (m : ℕ → ℕ) (VB : ℕ) :
    outList (outState m VB) = (List.range (m (VB + 1))).map (fun i => m (m VB + i)) := rfl
theorem outList_of_array (m : ℕ → ℕ) (VB A : ℕ) (L : List ℕ) (hA : m VB = A)
    (hl : m (VB + 1) = L.length) (hv : ∀ i < L.length, m (A + i) = L.getD i 0) :
    outList (outState m VB) = L := by
  rw [outList_outState, hA, hl]
  conv_rhs => rw [← map_range_getD L]
  exact List.map_congr_left (fun i hi => hv i (List.mem_range.1 hi))
section Mode0
variable {G : EmuGen} {progs : List Program}
theorem dec0_main (hG : LenOK G) (E : RAMEnv) (n : ℕ) (h : M0OK E n) (y : Fin n → ZMod 2) :
    WP G progs E dec0St (decStart E y) (fun c m' => c ≤ 100 * (n + 1) ∧
      OutputsSupport (outState m' (E.det dVB % 2 ^ E.W)) y) := by
  have hW := h.W_ge
  have hpool := h.pool
  have hwork := h.work
  have hpay := h.payload
  rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num] at hpool
  have h256 : (256 : ℕ) ≤ 2 ^ E.W :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have hWlt : E.W < 2 ^ E.W := Nat.lt_two_pow_self
  set VB := E.det dVB with hVBdef
  set F := E.det dFree with hFdef
  set P := 2 ^ E.W with hP
  have hV : VB + 4096 < P := lt_of_le_of_lt hwork (lt_of_le_of_lt (Nat.le_add_right _ _) hpool)
  have hVmod : VB % P = VB := Nat.mod_eq_of_lt (by omega)
  have hW0 : 0 < E.W := by omega
  have evN : ∀ m : ℕ → ℕ, eN.eval E m = n := fun m =>
    by unfold eN; rw [ev_detc (small_lt hW (by decide)) (by rw [h.hn]; omega), h.hn]
  have evTW : ∀ m : ℕ → ℕ, eTW.eval E m = E.W := fun m =>
    by unfold eTW; rw [ev_detc (small_lt hW (by decide)) (by rw [h.hTW]; omega), h.hTW]
  have evF : ∀ m : ℕ → ℕ, eFree.eval E m = F := fun m =>
    by unfold eFree; rw [ev_detc (small_lt hW (by decide)) (by omega)]
  have rd : ∀ (m : ℕ → ℕ) (k v : ℕ), k ≤ 4096 → m (VB + k) = v → v < P → (eRd k).eval E m = v :=
    fun m k v hk hm hv => by rw [d01_ev_rd' hW hV hk (by rw [hm]; exact hv), hm]
  have cell : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (eCell k).eval E m = VB + k :=
    fun m k hk => d01_ev_cell hW hV hk
  let I : ℕ → (ℕ → ℕ) → Prop := fun k m => ∃ p, p + k = n ∧ m (VB + 3) = p ∧ m VB = F ∧
    m (VB + 1) = (setBits y p).length ∧
    (∀ i < (setBits y p).length, m (F + i) = (setBits y p).getD i 0) ∧
    (∀ a < VB, m a = decStart E y a)
  have hloop := wp_loop_count (G := G) (progs := progs) (E := E) hG (c := .lt (eRd 3) eN)
    (s := dec0Body) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) I 100
    (fun m => OutputsSupport (outState m (E.det dVB % 2 ^ E.W)) y) ?step ?exit
  case exit =>
    rintro k m ⟨p, hpk, h3, h0, h1, hv, -⟩ hc
    have hp : p < P := by omega
    have : ¬ p < n := by
      intro hlt
      have h' : (Ex.lt (eRd 3) eN).eval E m = 1 := by
        show (if (eRd 3).eval E m < eN.eval E m then 1 else 0) % P = 1
        rw [rd m 3 p (by omega) h3 hp, evN, if_pos hlt]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    have hpn : p = n := by omega
    subst hpn
    unfold OutputsSupport
    rw [show E.det dVB % 2 ^ E.W = VB from hVmod, outList_of_array m VB F _ h0 h1 hv]
    exact setBits_support y
  case step =>
    rintro k m ⟨p, hpk, h3, h0, h1, hv, hpm⟩ hc
    have hp : p < P := by omega
    have hpn : p < n := by
      by_contra hlt
      apply hc
      show (if (eRd 3).eval E m < eN.eval E m then 1 else 0) % P = 0
      rw [rd m 3 p (by omega) h3 hp, evN, if_neg hlt]; exact Nat.zero_mod _
    refine ⟨by omega, ?_⟩
    have hlen := setBits_length_le y p
    set L := setBits y p with hL
    have hdivw : p / E.W < wordsOf E.W n := div_lt_wordsOf hW0 hpn
    have hbit : (Ex.band (.shr (.m (.div (eRd 3) eTW)) (.mod (eRd 3) eTW)) (.c 1)).eval E m =
        pbit y p := by
      have e1 : (Ex.div (eRd 3) eTW).eval E m = p / E.W := by
        show ((eRd 3).eval E m / eTW.eval E m) % P = _
        rw [rd m 3 p (by omega) h3 hp, evTW]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hp)
      have e2 : (Ex.m (.div (eRd 3) eTW)).eval E m = packMem E.W y (p / E.W) := by
        rw [ev_m, e1, hpm _ (by omega)]
        show hintMem E.W y [] (p / E.W) % P = _
        rw [hintMem_nil_lt y hdivw, Nat.mod_eq_of_lt (d01_packMem_lt E.W hW0 y _)]
      have e3 : (Ex.mod (eRd 3) eTW).eval E m = p % E.W := by
        show ((eRd 3).eval E m % eTW.eval E m) % P = _
        rw [rd m 3 p (by omega) h3 hp, evTW]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mod_le _ _) hp)
      show (((Ex.m (.div (eRd 3) eTW)).eval E m / 2 ^ (Ex.mod (eRd 3) eTW).eval E m) % P &&&
        (Ex.c 1).eval E m) % P = _
      rw [e2, e3, ev_c (by omega), Nat.and_one_is_mod,
        Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega : E.W ≠ 0)), d01_packMem_bit E.W hW0,
        Nat.mod_eq_of_lt (lt_of_le_of_lt (pbit_le y p) (by omega))]
    refine wp_seq ?_
    refine wp_ite (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (fun hb => ?_) (fun hb => ?_)
    · 
      rw [hbit] at hb
      have hb1 : pbit y p = 1 := by have := pbit_le y p; omega
      refine wp_seq (wp_st (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (A := F + L.length) (V := p) ?_
        (rd m 3 p (by omega) h3 hp) (wp_st (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (A := VB + 1) (V := L.length + 1)
        (cell _ 1 (by omega)) ?_ (wp_st (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (A := VB + 3) (V := p + 1)
        (cell _ 3 (by omega)) ?_ ?_)))
      · exact ev_add_eq (rd m 0 F (by omega) h0 (by omega))
          (rd m 1 L.length (by omega) h1 (by omega)) (by omega)
      · have hm1 : (Function.update m (F + L.length) p) (VB + 1) = L.length := by
          rw [Function.update_apply, if_neg (by omega)]; exact h1
        exact ev_add_eq (rd _ 1 L.length (by omega) hm1 (by omega)) (ev_c (by omega)) (by omega)
      · have hm3 : (Function.update (Function.update m (F + L.length) p) (VB + 1) (L.length + 1))
            (VB + 3) = p := by
          rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega), h3]
        exact ev_add_eq (rd _ 3 p (by omega) hm3 hp) (ev_c (by omega)) (by omega)
      · refine ⟨by simp only [Ex.size, eRd, eCell, eVB, eTW, eN]; omega, p + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), h0]
        · simp only [Function.update_apply]
          rw [if_neg (by omega), setBits_succ, ← hL, if_pos hb1]; simp
        · rw [setBits_succ, ← hL, if_pos hb1]
          intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega)]
          by_cases hil : i < L.length
          · rw [if_neg (by omega), hv i hil]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hil]
          · have : i = L.length := by omega
            subst this
            rw [if_pos rfl]; simp
        · intro a ha
          simp only [Function.update_apply]
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact hpm a ha
    · 
      rw [hbit] at hb
      refine wp_skip (wp_st (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (A := VB + 3) (V := p + 1)
        (cell _ 3 (by omega)) ?_ ?_)
      · exact ev_add_eq (rd _ 3 p (by omega) h3 hp) (ev_c (by omega)) (by omega)
      · refine ⟨by simp only [Ex.size, eRd, eCell, eVB, eTW, eN]; omega, p + 1, by omega, ?_, ?_, ?_, ?_, ?_⟩
        · simp
        · rw [Function.update_apply, if_neg (by omega), h0]
        · rw [Function.update_apply, if_neg (by omega), setBits_succ, ← hL, if_neg (by omega : ¬ pbit y p = 1)]; simp [h1]
        · rw [setBits_succ, ← hL, if_neg (by omega : ¬ pbit y p = 1)]
          intro i hi
          simp only [List.append_nil] at hi ⊢
          rw [Function.update_apply, if_neg (by omega), hv i hi]
        · intro a ha
          rw [Function.update_apply, if_neg (by omega)]; exact hpm a ha
  refine wp_seq (wp_st (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (A := VB) (V := F) (by rw [cell _ 0 (by omega), Nat.add_zero])
    (evF _) (wp_seq (wp_st (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (A := VB + 1) (V := 0) (cell _ 1 (by omega))
    (ev_c (by omega)) (wp_seq (wp_st (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (by simp [Ex.depth, eRd, eCell, eVB, eN, eTW, eFree, eT]) (A := VB + 3) (V := 0)
    (cell _ 3 (by omega)) (ev_c (by omega)) ?_)))))
  refine wp_mono (hloop n _ ⟨0, by omega, ?_, ?_, ?_, ?_, ?_⟩) ?_
  · simp
  · simp [Function.update_apply]
  · simp [Function.update_apply, setBits]
  · intro i hi; simp [setBits] at hi
  · intro a ha
    rw [Function.update_apply, if_neg (by omega), Function.update_apply, if_neg (by omega),
      Function.update_apply, if_neg (by omega)]
  · rintro c m' ⟨hc, hF⟩
    refine ⟨?_, hF⟩
    simp only [Ex.size, eRd, eCell, eVB, eFree, eN] at hc ⊢
    omega
def lenG : EmuGen := ⟨fun _ _ _ => [], fun _ => 0⟩
theorem lenOK_lenG : LenOK lenG := fun _ _ _ => rfl
theorem dec0_ok : ∀ (G : EmuGen) (progs : List Program), Dec0Spec G progs dec0St :=
  fun _ progs => ⟨100, fun E n h y => dec0_main (G := lenG) (progs := progs) lenOK_lenG E n h y⟩
end Mode0
theorem step_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) : ∀ i, (step P Ec s).regs i ≤ B := by
  intro i
  have hw : ∀ (d : Fin 16) (v : ℕ), Function.update s.regs d (v % 2 ^ Ec.W) i ≤ B := by
    intro d v; rw [Function.update_apply]; split_ifs
    · exact le_trans (Nat.mod_lt _ (by positivity)).le hB
    · exact h i
  unfold step
  split <;> first | exact h i | exact hw _ _
theorem iter_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) (k : ℕ) : ∀ i, ((step P Ec)^[k] s).regs i ≤ B := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact step_regs_le hB ih
theorem halted_step {P : Program} {E : RAMEnv} {s : RAMState} (h : Halted P s) :
    step P E s = s := by
  have hp : P[s.pc]? = some .halt := by
    unfold Halted at h; split at h <;> simp_all
  unfold step; rw [hp]
theorem halted_iter {P : Program} {E : RAMEnv} {s : RAMState} (h : Halted P s) (k : ℕ) :
    (step P E)^[k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, halted_step h]
theorem VV_congr2 (W : ℕ) (hW : 0 < W) (m m₁ : ℕ → ℕ) (g : Cfg) (B1 : ℕ)
    (hB : g.bo + g.Mb ≤ B1 * W)
    (hag : ∀ x, (x < B1 ∨ (g.S ≤ x ∧ x < g.top)) → m x = m₁ x)
    (a : ℕ) (ha : a < g.vsize) : VV W m g a = VV W m₁ g a := by
  have hflag : a < g.pw → m (g.flag a) = m₁ (g.flag a) := fun h =>
    hag _ (Or.inr ⟨by unfold Cfg.flag; omega, by unfold Cfg.flag Cfg.top; omega⟩)
  have hun : unpackW W m g a = unpackW W m₁ g a := by
    unfold unpackW
    refine Finset.sum_congr rfl (fun i _ => ?_)
    split_ifs with h
    · unfold bitAt
      rw [hag _ (Or.inl ?_)]
      rw [Nat.div_lt_iff_lt_mul hW]; omega
    · rfl
  have hS : m (g.S + a) = m₁ (g.S + a) := hag _ (Or.inr ⟨by omega, by unfold Cfg.top; omega⟩)
  unfold VV
  by_cases hp : a < g.pw
  · rw [hflag hp, hun, hS]
  · simp [hp, hS]
theorem le_mul_wordsOf (W M : ℕ) (hW : 0 < W) : M ≤ wordsOf W M * W := by
  unfold wordsOf
  have := Nat.lt_div_mul_add (a := M + W - 1) hW
  omega
def eTplPw : Ex := .det (.add (.det (.c dTpl)) (.c tPw))
def dec1Copy : St :=
  .seq (.ite (.lt (.add (eRd 144) (eRd 3)) (eRd 139))
          (vreadSt (.add (eRd 0) (eRd 3)) (.add (eRd 144) (eRd 3)))
          (.store (.add (eRd 0) (eRd 3)) (.c 0)))
       (.store (eCell 3) (.add (eRd 3) (.c 1)))
def dec1Out : St :=
  .seq (.store (eCell 3) (.c 0)) (.seq (.loop (.lt (eRd 3) (eRd 145)) dec1Copy)
    (.store (eCell 1) (eRd 145)))
def dec1Tail : St :=
  .seq (.store (eCell 0) (eRd 2))
  (.seq (.store (eCell 1) (.c 0))
   (.ite (eRd 160) (.ite (.lt (eRd 145) (.add eT (.c 1))) dec1Out .skip) .skip))
def dec1St : St :=
  .seq (.store (eCell 2) eFree)
  (.seq (decCall (.c 0) kCdec (.c 0) (.c 0) eTplPw (.c 0)) dec1Tail)
def Post1 (progs : List Program) (E : RAMEnv) (D : M1) (y : Fin D.R → ZMod 2) :
    ℕ → (ℕ → ℕ) → Prop := fun c m' =>
  c ≤ (callK + 1000) * ((tplAt E.det 0).fuelDec + D.t + 1) ∧
  ∀ x : Fin D.n → ZMod 2, (Finset.univ.filter fun i => x i = 1).card ≤ D.t →
    (∃ s' : RAMState, HaltsWithin (progs.getD kCdec []) D.Ecr ((tplAt E.det 0).fuelDec : ℝ)
      (decoderStart D.Wcr y []) s' ∧ OutputsSupport s' x) →
    OutputsSupport (outState m' (E.det dVB % 2 ^ E.W)) x
section Mode1
variable {G : EmuGen} {progs : List Program}
theorem copy_ok (hG : EmuOK G) (E : RAMEnv) (VB out : ℕ)
    (m₁ : ℕ → ℕ) (g : Cfg) (hW : 8 ≤ E.W) (hVB : E.det dVB = VB) (hV : VB + 4096 < 2 ^ E.W)
    (hcfg : cfgOf E = VB + 128) (hTW : E.det dTW % 2 ^ E.W = E.W)
    (hrc : readCfg m₁ (VB + 128) = g)
    (hs1 : g.Wc + 2 ≤ E.W) (hs2 : g.bo + g.pw * g.Wc < 2 ^ E.W) (hs3 : g.top < 2 ^ E.W)
    (hs4 : (g.bo + g.pw * g.Wc) / E.W + 2 ≤ VB + 128) (hs5 : VB + 192 ≤ g.S)
    (hcong : g.bo + g.Mb ≤ VB * E.W) (hout : g.top ≤ out) (hm0 : m₁ VB = out)
    (hMbg : g.Mb < 2 ^ E.W) (hflg : ∀ a < g.pw, m₁ (g.flag a) ≤ 1)
    (hρ : out + m₁ (VB + 145) % 2 ^ E.W < 2 ^ E.W) :
    WP G progs E dec1Out m₁ (fun c m' => c ≤ (callK + 200) * (m₁ (VB + 145) % 2 ^ E.W) + 200 ∧
      m' VB = out ∧ m' (VB + 1) = m₁ (VB + 145) % 2 ^ E.W ∧
      ∀ j < m₁ (VB + 145) % 2 ^ E.W, m' (out + j) =
        if (m₁ (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W < m₁ (VB + 139) % 2 ^ E.W then
          VV E.W m₁ g ((m₁ (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W) % 2 ^ E.W else 0) := by
  have hG' : LenOK G := hG.1
  have hS_top : g.S ≤ g.top := by unfold Cfg.top; omega
  set P := 2 ^ E.W with hP
  set ρ1 := m₁ (VB + 145) % P with hρ1
  set ρ0 := m₁ (VB + 144) % P with hρ0
  set vs := m₁ (VB + 139) % P with hvs
  have hV' : E.det dVB + 4096 < P := by rw [hVB]; exact hV
  have ev : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (eRd k).eval E m = m (VB + k) % P :=
    fun m k hk => by have := d01_ev_rd (m := m) hW hV' hk; rwa [hVB] at this
  have cell : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (eCell k).eval E m = VB + k :=
    fun m k hk => by have := d01_ev_cell (m := m) hW hV' hk; rwa [hVB] at this
  have hvsg : vs ≤ g.vsize := by
    have : g.vsize = m₁ (VB + 139) := by
      rw [← hrc]; show m₁ (VB + 128 + 11) = _; rw [show VB + 128 + 11 = VB + 139 by omega]
    rw [this]; exact Nat.mod_le _ _
  have hP0 : 0 < P := by positivity
  have hW0 : 0 < E.W := by omega
  let val : ℕ → ℕ := fun j =>
    if (ρ0 + j) % P < vs then VV E.W m₁ g ((ρ0 + j) % P) % P else 0
  let I : ℕ → (ℕ → ℕ) → Prop := fun k m => ∃ i, i + k = ρ1 ∧ m (VB + 3) = i ∧
    (∀ x, x ≠ VB + 3 → (x < out ∨ out + ρ1 ≤ x) → (x < VB + 162 ∨ VB + 192 ≤ x) → m x = m₁ x) ∧
    (∀ j < i, m (out + j) = val j)
  have hrcI : ∀ m : ℕ → ℕ, (∀ x, x ≠ VB + 3 → (x < out ∨ out + ρ1 ≤ x) →
      (x < VB + 162 ∨ VB + 192 ≤ x) → m x = m₁ x) → readCfg m (VB + 128) = g := by
    intro m hfr
    rw [← hrc]; unfold readCfg
    congr 1 <;> exact hfr _ (by omega) (by omega) (by omega)
  have hloop := wp_loop_count (G := G) (progs := progs) (E := E) hG' (c := .lt (eRd 3) (eRd 145))
    (s := dec1Copy) (by simp [Ex.depth, eRd, eCell, eVB]) I (callK + 100)
    (fun m => m (VB + 3) = ρ1 ∧ (∀ x, x ≠ VB + 3 → (x < out ∨ out + ρ1 ≤ x) →
      (x < VB + 162 ∨ VB + 192 ≤ x) → m x = m₁ x) ∧ (∀ j < ρ1, m (out + j) = val j)) ?step ?exit
  case exit =>
    rintro k m ⟨i, hik, h3, hfr, hv⟩ hc
    have hi : i < P := by omega
    have : ¬ i < ρ1 := by
      intro hlt
      have h' : (Ex.lt (eRd 3) (eRd 145)).eval E m = 1 := by
        show (if (eRd 3).eval E m < (eRd 145).eval E m then 1 else 0) % P = 1
        rw [ev m 3 (by omega), ev m 145 (by omega), h3, hfr _ (by omega) (by omega) (by omega),
          Nat.mod_eq_of_lt hi, if_pos hlt]
        exact Nat.mod_eq_of_lt (by omega)
      omega
    have hiρ : i = ρ1 := by omega
    subst hiρ
    exact ⟨h3, hfr, hv⟩
  case step =>
    rintro k m ⟨i, hik, h3, hfr, hv⟩ hc
    have hi : i < P := by omega
    have hiρ : i < ρ1 := by
      by_contra hlt
      apply hc
      show (if (eRd 3).eval E m < (eRd 145).eval E m then 1 else 0) % P = 0
      rw [ev m 3 (by omega), ev m 145 (by omega), h3, hfr _ (by omega) (by omega) (by omega),
        Nat.mod_eq_of_lt hi, if_neg hlt]; exact Nat.zero_mod _
    refine ⟨by omega, ?_⟩
    have hrcm := hrcI m hfr
    have hm0' : m (VB + 0) = out := by rw [hfr _ (by omega) (by omega) (by omega)]; exact hm0
    have hdeval : (Ex.add (eRd 0) (eRd 3)).eval E m = out + i := by
      show ((eRd 0).eval E m + (eRd 3).eval E m) % P = _
      rw [ev m 0 (by omega), ev m 3 (by omega), hm0', h3, Nat.mod_eq_of_lt (by omega : out < P),
        Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
    have haeval : (Ex.add (eRd 144) (eRd 3)).eval E m = (ρ0 + i) % P := by
      show ((eRd 144).eval E m + (eRd 3).eval E m) % P = _
      rw [ev m 144 (by omega), ev m 3 (by omega), h3, hfr _ (by omega) (by omega) (by omega),
        Nat.mod_eq_of_lt hi]
    have hceval : (Ex.lt (.add (eRd 144) (eRd 3)) (eRd 139)).eval E m =
        if (ρ0 + i) % P < vs then 1 else 0 := by
      show (if (Ex.add (eRd 144) (eRd 3)).eval E m < (eRd 139).eval E m then 1 else 0) % P = _
      rw [haeval, ev m 139 (by omega), hfr _ (by omega) (by omega) (by omega)]
      split_ifs <;> simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
    have h3' : (eRd 3).eval E m = i := by rw [ev m 3 (by omega), h3, Nat.mod_eq_of_lt hi]
    refine wp_seq ?_
    refine wp_ite (by simp [Ex.depth, eRd, eCell, eVB]) (fun hb => ?_) (fun hb => ?_)
    · rw [hceval] at hb
      have hA : (ρ0 + i) % P < vs := by by_contra h'; rw [if_neg h'] at hb; exact hb rfl
      refine wp_vread hG (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
        hW (by rw [hcfg]; omega) hTW ?_ ?_ ?_ ?_ (by simp [Ex.size, eRd, eCell, eVB]) ?_ ?_ ?_
      · dsimp only; rw [hcfg, hrcm]; exact ⟨hs1, hs2, hs3, hs4, by omega⟩
      · rw [hcfg, hdeval]; omega
      · rw [hcfg, hrcm, haeval]; omega
      · intro m'' hm''
        rw [hcfg] at hm''
        show ((eRd 0).eval E m'' + (eRd 3).eval E m'') % P =
          ((eRd 0).eval E m + (eRd 3).eval E m) % P
        rw [ev m'' 0 (by omega), ev m'' 3 (by omega), ev m 0 (by omega), ev m 3 (by omega),
          hm'' (VB + 0) (by omega), hm'' (VB + 3) (by omega)]
      · rw [hcfg, hrcm]; exact hMbg
      · rw [hcfg, hrcm, haeval]
        intro hpa
        have hfl1 := hflg _ hpa
        rw [hfr _ (by unfold Cfg.flag; omega) (by unfold Cfg.flag Cfg.top at *; omega)
          (by unfold Cfg.flag; omega)]
        omega
      intro c m' hfr' hrc' h34 hval hc'
      rw [hcfg] at hfr' hrc' h34
      rw [hdeval, haeval, hcfg, hrcm] at hval
      have hVVe : VV E.W m g ((ρ0 + i) % P) = VV E.W m₁ g ((ρ0 + i) % P) :=
        VV_congr2 E.W hW0 m m₁ g VB hcong (fun x hx => by
          rcases hx with hx | ⟨hx1, hx2⟩
          · exact hfr _ (by omega) (by omega) (by omega)
          · exact hfr _ (by omega) (by omega) (by omega)) _ (by omega)
      rw [hVVe] at hval
      have hm3 : m' (VB + 3) = i := by rw [hfr' _ (by omega) (by omega), h3]
      refine wp_st (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
        (A := VB + 3) (V := i + 1) (cell _ 3 (by omega))
        (ev_add_eq (by rw [ev m' 3 (by omega), hm3, Nat.mod_eq_of_lt hi]) (ev_c (by omega))
          (by omega)) ?_
      refine ⟨?_, i + 1, by omega, by simp, ?_, ?_⟩
      · simp only [Ex.size, eRd, eCell, eVB] at hc' ⊢; omega
      · intro x hx1 hx2 hx3
        rw [Function.update_apply, if_neg hx1]
        by_cases hxc : x < VB + 128 ∨ VB + 192 ≤ x
        · rw [hfr' x hxc (by omega)]; exact hfr x hx1 hx2 hx3
        · have := h34 (x - (VB + 128)) (by omega)
          rw [show VB + 128 + (x - (VB + 128)) = x by omega] at this
          rw [this]; exact hfr x hx1 hx2 hx3
      · intro j hj
        rw [Function.update_apply, if_neg (by omega)]
        by_cases hji : j < i
        · rw [hfr' _ (by omega) (by omega)]; exact hv j hji
        · have : j = i := by omega
          subst this
          rw [hval]; simp only [val, if_pos hA]; rfl
    · rw [hceval] at hb
      have hA : ¬ (ρ0 + i) % P < vs := by intro h'; rw [if_pos h'] at hb; exact one_ne_zero hb
      refine wp_st (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
        (A := out + i) (V := 0) hdeval (ev_c (by omega)) ?_
      have hm3 : (Function.update m (out + i) 0) (VB + 3) = i := by
        rw [Function.update_apply, if_neg (by omega), h3]
      refine wp_st (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
        (A := VB + 3) (V := i + 1) (cell _ 3 (by omega))
        (ev_add_eq (by rw [ev _ 3 (by omega), hm3, Nat.mod_eq_of_lt hi]) (ev_c (by omega))
          (by omega)) ?_
      refine ⟨?_, i + 1, by omega, by simp, ?_, ?_⟩
      · simp only [Ex.size, eRd, eCell, eVB]; omega
      · intro x hx1 hx2 hx3
        rw [Function.update_apply, if_neg hx1, Function.update_apply, if_neg (by omega)]
        exact hfr x hx1 hx2 hx3
      · intro j hj
        rw [Function.update_apply, if_neg (by omega)]
        by_cases hji : j < i
        · rw [Function.update_apply, if_neg (by omega)]; exact hv j hji
        · have : j = i := by omega
          subst this
          rw [Function.update_apply, if_pos rfl]; simp only [val, if_neg hA]
  refine wp_seq (wp_st (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
    (A := VB + 3) (V := 0) (cell _ 3 (by omega)) (ev_c (by omega)) ?_)
  refine wp_seq (wp_mono (hloop ρ1 _ ⟨0, by omega, by simp, ?_, by simp⟩) ?_)
  · intro x hx1 _ _; rw [Function.update_apply, if_neg hx1]
  rintro c m ⟨hc, h3, hfr, hv⟩
  have h145 : m (VB + 145) = m₁ (VB + 145) := hfr _ (by omega) (by omega) (by omega)
  refine wp_st (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
    (A := VB + 1) (V := ρ1) (cell _ 1 (by omega)) (by rw [ev m 145 (by omega), h145]) ?_
  refine ⟨?_, ?_, by simp, ?_⟩
  · have hmul : (callK + 100) * ρ1 ≤ (callK + 200) * ρ1 := Nat.mul_le_mul_right _ (by omega)
    simp only [Ex.size, eRd, eCell, eVB] at hc ⊢; omega
  · rw [Function.update_apply, if_neg (by omega), hfr _ (by omega) (by omega) (by omega), hm0]
  · intro j hj
    rw [Function.update_apply, if_neg (by omega)]; exact hv j hj
theorem outList_length_le {n : ℕ} (s : RAMState) (x : Fin n → ZMod 2) (h : OutputsSupport s x) :
    s.regs 1 ≤ (Finset.univ.filter fun i => x i = 1).card := by
  have hl : (outList s).length = s.regs 1 := by simp [outList]
  rw [← hl, ← List.toFinset_card_of_nodup h.1]
  refine le_trans (Finset.card_le_card (t := (Finset.univ.filter fun i => x i = 1).image Fin.val) ?_)
    Finset.card_image_le
  intro v hv
  rw [List.mem_toFinset, h.2] at hv
  obtain ⟨i, hi, hx⟩ := hv
  exact Finset.mem_image.2 ⟨i, by simp [hx], hi⟩
theorem cost_comb {A f t c c2 : ℕ} (h1 : c2 ≤ (A + 200) * t + 400) (h2 : c ≤ A * (f + 1)) :
    c + c2 ≤ (A + 1000) * (f + t + 1) := by nlinarith
theorem dec1_tail (hG : EmuOK G) (E : RAMEnv) (D : M1) (hM : M1OK progs E D) (hR : Room1 E D)
    (y : Fin D.R → ZMod 2) (c00 : ℕ) (hc00 : c00 ≤ 100) (c : ℕ) (m' : ℕ → ℕ)
    (hfp : m' (E.det dVB + 2) = E.det dFree + (tplAt E.det 0).RS)
    (hrc : readCfg m' (E.det dVB + 128) = tplCfg (tplAt E.det 0) (E.det dFree) (tplAt E.det 0).fuelDec)
    (hcase : (∃ kk ≤ (tplAt E.det 0).fuelDec,
        Halted (progs.getD kCdec []) ((step (progs.getD kCdec []) D.Ecr)^[kk] (decoderStart D.Wcr y [])) ∧
        (∀ j < kk, ¬ Halted (progs.getD kCdec [])
          ((step (progs.getD kCdec []) D.Ecr)^[j] (decoderStart D.Wcr y []))) ∧
        m' (E.det dVB + 128 + 32) = 1 ∧
        (∀ i : Fin 16, m' (E.det dVB + 128 + 16 + i.val) =
          ((step (progs.getD kCdec []) D.Ecr)^[kk] (decoderStart D.Wcr y [])).regs i) ∧
        (∀ a < (tplAt E.det 0).vsize,
          VV E.W m' (tplCfg (tplAt E.det 0) (E.det dFree) (tplAt E.det 0).fuelDec) a =
          ((step (progs.getD kCdec []) D.Ecr)^[kk] (decoderStart D.Wcr y [])).mem a) ∧
        (∀ a, (tplAt E.det 0).vsize ≤ a →
          ((step (progs.getD kCdec []) D.Ecr)^[kk] (decoderStart D.Wcr y [])).mem a = 0) ∧
        (∀ a < (tplAt E.det 0).pw,
          m' ((tplCfg (tplAt E.det 0) (E.det dFree) (tplAt E.det 0).fuelDec).flag a) ≤ 1) ∧
        c ≤ callK * (kk + ([] : List ℕ).length + 1)) ∨
      ((∀ kk ≤ (tplAt E.det 0).fuelDec, ¬ Halted (progs.getD kCdec [])
          ((step (progs.getD kCdec []) D.Ecr)^[kk] (decoderStart D.Wcr y []))) ∧
        m' (E.det dVB + 128 + 32) = 0 ∧
        c ≤ callK * ((tplAt E.det 0).fuelDec + ([] : List ℕ).length + 1))) :
    WP G progs E dec1Tail m' (fun c2 m2 => Post1 progs E D y (c00 + (c + c2)) m2) := by
  have hG' : LenOK G := hG.1
  have hW := hR.W_ge
  have hpool := hR.pool
  have hwork := hR.work
  have hpay := hR.payload
  have hWcr := hR.Wcr_le
  have htl := hR.tpl_lt
  have hpwle := hR.pw_le
  obtain ⟨hWc, hpw, hbo, hMb, hvsz, -, hEcW⟩ := hM.tpl
  rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num] at hpool
  have hWlt : E.W < 2 ^ E.W := Nat.lt_two_pow_self
  have h4 : 2 ^ D.Wcr * 4 ≤ 2 ^ E.W := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpwW : wordsOf D.Wcr D.R * D.Wcr ≤ D.R + D.Wcr - 1 := by
    unfold wordsOf; exact Nat.div_mul_le_self _ _
  have hRW : D.R ≤ wordsOf E.W D.R * E.W := le_mul_wordsOf E.W D.R (by omega)
  have hpwdiv : wordsOf D.Wcr D.R * D.Wcr / E.W ≤ wordsOf E.W D.R := by
    unfold wordsOf
    exact le_trans (Nat.div_le_div_right (show wordsOf D.Wcr D.R * D.Wcr ≤ D.R + E.W - 1 by omega))
      le_rfl
  set tp := tplAt E.det 0 with htp
  set VB := E.det dVB with hVBdef
  set F := E.det dFree with hFdef
  set P := 2 ^ E.W with hP
  set Pr := progs.getD kCdec [] with hPr
  set c0 := decoderStart D.Wcr y [] with hc0
  have hV : VB + 4096 < P := lt_of_le_of_lt hwork (lt_of_le_of_lt (Nat.le_add_right _ _) hpool)
  have hVmod : VB % P = VB := Nat.mod_eq_of_lt (by omega)
  have hV' : E.det dVB + 4096 < 2 ^ E.W := hV
  have ev : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (eRd k).eval E m = m (VB + k) % P :=
    fun m k hk => d01_ev_rd (m := m) hW hV' hk
  have cell : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (eCell k).eval E m = VB + k :=
    fun m k hk => d01_ev_cell (m := m) hW hV' hk
  have hcfgOf : cfgOf E = VB + 128 := by
    unfold cfgOf; rw [hM.hcfg]; exact Nat.mod_eq_of_lt (by omega)
  have hTW : E.det dTW % 2 ^ E.W = E.W := by rw [hM.hTW]; exact Nat.mod_eq_of_lt hWlt
  have evT : eT.eval E m' = D.t := by
    unfold eT; rw [ev_detc (small_lt hW (by decide)) (by rw [hM.ht]; omega), hM.ht]
  refine wp_seq (wp_st (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
    (A := VB) (V := F + tp.RS) (by rw [cell _ 0 (by omega), Nat.add_zero])
    (by rw [ev _ 2 (by omega), hfp]; exact Nat.mod_eq_of_lt (by omega)) ?_)
  refine wp_seq (wp_st (by simp [Ex.depth, eRd, eCell, eVB]) (by simp [Ex.depth, eRd, eCell, eVB])
    (A := VB + 1) (V := 0) (cell _ 1 (by omega)) (ev_c (by omega)) ?_)
  set m3 := Function.update (Function.update m' VB (F + tp.RS)) (VB + 1) 0 with hm3
  have hm3x : ∀ x, x ≠ VB → x ≠ VB + 1 → m3 x = m' x := by
    intro x h1 h2; rw [hm3, Function.update_apply, if_neg h2, Function.update_apply, if_neg h1]
  have hm3_0 : m3 VB = F + tp.RS := by
    rw [hm3, Function.update_apply, if_neg (by omega), Function.update_apply, if_pos rfl]
  have hm3_1 : m3 (VB + 1) = 0 := by rw [hm3, Function.update_apply, if_pos rfl]
  have hcost0 : ∀ c2, c2 ≤ (callK + 200) * D.t + 300 → c ≤ callK * (tp.fuelDec + 1) →
      c00 + (c + c2) ≤ (callK + 1000) * (tp.fuelDec + D.t + 1) := fun c2 h1 h2 => by
    have := cost_comb (A := callK) (f := tp.fuelDec) (t := D.t) (c := c) (c2 := c00 + c2) (by omega) h2
    omega
  have hcK : ∀ kk ≤ tp.fuelDec, c ≤ callK * (kk + ([] : List ℕ).length + 1) →
      c ≤ callK * (tp.fuelDec + 1) := by
    intro kk hkk h
    exact le_trans h (Nat.mul_le_mul_left _ (by simp; omega))
  have hstat : (eRd 160).eval E m3 = m' (VB + 128 + 32) % P := by
    rw [ev _ 160 (by omega), hm3x _ (by omega) (by omega)]
  have hsz : (eRd 160).size = 5 := rfl
  rcases hcase with ⟨kk, hkk, hhalt, hfirst, hst1, hregs, hVV, hzero, hflag, hc⟩ | ⟨hnh, hst0, hc⟩
  · 
    set cs := (step Pr D.Ecr)^[kk] c0 with hcs
    have hc' := hcK kk hkk hc
    have hregs_le : ∀ i, cs.regs i ≤ 2 ^ D.Wcr := by
      refine iter_regs_le (by rw [hEcW]) ?_ kk
      intro i
      simp only [hc0, decoderStart, initState]
      split_ifs <;> first | exact Nat.zero_le _ | exact hpwle
    have hr0 : m3 (VB + 144) = cs.regs 0 := by
      rw [hm3x _ (by omega) (by omega)]
      have := hregs 0; simp only [Fin.val_zero] at this
      rw [show VB + 128 + 16 + 0 = VB + 144 by omega] at this; exact this
    have hr1 : m3 (VB + 145) = cs.regs 1 := by
      rw [hm3x _ (by omega) (by omega)]
      have := hregs 1; simp only [Fin.val_one] at this
      rw [show VB + 128 + 16 + 1 = VB + 145 by omega] at this; exact this
    have hr0P : cs.regs 0 < P := by have := hregs_le 0; omega
    have hr1P : cs.regs 1 < P := by have := hregs_le 1; omega
    have hsame : ∀ (k : ℕ) (s' : RAMState), (step Pr D.Ecr)^[k] c0 = s' → Halted Pr s' → s' = cs := by
      intro k s' hks hh
      have hkk' : kk ≤ k := by
        by_contra hlt
        exact hfirst k (by omega) (hks ▸ hh)
      rw [← hks, show k = (k - kk) + kk by omega, Function.iterate_add_apply]
      exact halted_iter hhalt _
    refine wp_ite (by simp [Ex.depth, eRd, eCell, eVB]) (fun _ => ?_) (fun hb => ?_)
    swap
    · rw [hstat, hst1] at hb; exact absurd hb (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
    have hceval : (Ex.lt (eRd 145) (.add eT (.c 1))).eval E m3 =
        if cs.regs 1 < D.t + 1 then 1 else 0 := by
      show (if (eRd 145).eval E m3 < (Ex.add eT (.c 1)).eval E m3 then 1 else 0) % P = _
      have : eT.eval E m3 = D.t := by
        unfold eT; rw [ev_detc (small_lt hW (by decide)) (by rw [hM.ht]; omega), hM.ht]
      rw [ev _ 145 (by omega), hr1, Nat.mod_eq_of_lt hr1P, ev_add_eq this (ev_c (by omega)) (by omega)]
      split_ifs <;> simp [Nat.mod_eq_of_lt (by omega : 1 < P)]
    refine wp_ite (by simp [Ex.depth, eRd, eCell, eVB, eT]) (fun hb => ?_) (fun hb => ?_)
    · rw [hceval] at hb
      have hr1t : cs.regs 1 ≤ D.t := by by_contra h'; rw [if_neg (by omega)] at hb; exact hb rfl
      have hrc3 : readCfg m3 (VB + 128) = tplCfg tp F tp.fuelDec := by
        rw [← hrc]; unfold readCfg
        congr 1 <;> exact hm3x _ (by omega) (by omega)
      have hcop := copy_ok (G := G) (progs := progs) hG E VB (F + tp.RS) m3
        (tplCfg tp F tp.fuelDec) hW rfl hV hcfgOf hTW hrc3
        (by simp only [tplCfg]; omega)
        (by simp only [tplCfg]; rw [hbo, hpw, hWc]; omega)
        (by simp only [tplCfg, Cfg.top]; omega)
        (by simp only [tplCfg]; rw [hbo, hpw, hWc, Nat.zero_add]; omega)
        (by simp only [tplCfg]; omega)
        (by simp only [tplCfg]; rw [hbo, hMb, Nat.zero_add];
            exact le_trans hRW (Nat.mul_le_mul_right _ (by omega)))
        (by simp only [tplCfg, Cfg.top]; omega) hm3_0
        (by simp only [tplCfg]; rw [hMb]; omega)
        (fun a ha => by
          rw [hm3x _ (by simp only [tplCfg, Cfg.flag]; omega) (by simp only [tplCfg, Cfg.flag]; omega)]
          exact hflag a ha)
        (by rw [hr1, Nat.mod_eq_of_lt hr1P]; omega)
      refine wp_mono hcop ?_
      rintro c2 m2 ⟨hc2, h0, h1, hv⟩
      rw [hr1, Nat.mod_eq_of_lt hr1P] at hc2 h1 hv
      refine ⟨?_, ?_⟩
      · have : (callK + 200) * cs.regs 1 ≤ (callK + 200) * D.t := Nat.mul_le_mul_left _ hr1t
        refine hcost0 _ ?_ hc'
        simp only [Ex.size, eRd, eCell, eVB, eT] at hc2 ⊢; omega
      intro x hx ⟨s', ⟨k, hk, hks, hh⟩, hOS⟩
      have hs' := hsame k s' hks hh
      subst hs'
      rw [show E.det dVB % 2 ^ E.W = VB from hVmod]
      have hvs : m3 (VB + 139) % P = tp.vsize := by
        rw [hm3x _ (by omega) (by omega)]
        have : (readCfg m' (VB + 128)).vsize = tp.vsize := by rw [hrc]; rfl
        rw [show VB + 139 = VB + 128 + 11 by omega]
        rw [show m' (VB + 128 + 11) = tp.vsize from this]
        exact Nat.mod_eq_of_lt (by omega)
      have hlist : outList (outState m2 VB) = outList cs := by
        rw [outList_outState, h0, h1]
        unfold outList
        refine List.map_congr_left (fun j hj => ?_)
        rw [List.mem_range] at hj
        rw [hv j hj, hvs, hr0, Nat.mod_eq_of_lt hr0P,
          Nat.mod_eq_of_lt (by have := hregs_le 0; have := hregs_le 1; omega)]
        have hmem : cs.mem (cs.regs 0 + j) ∈ outList cs :=
          List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
        obtain ⟨i, hi, -⟩ := (hOS.2 _).1 hmem
        have hlt : cs.mem (cs.regs 0 + j) < P := by rw [← hi]; have := i.isLt; omega
        split_ifs with hA
        · rw [VV_congr2 E.W (by omega) m3 m' _ VB
              (by simp only [tplCfg]; rw [hbo, hMb, Nat.zero_add];
                  exact le_trans hRW (Nat.mul_le_mul_right _ (by omega)))
              (fun x hx => hm3x x (by simp only [tplCfg, Cfg.top] at hx; omega)
                (by simp only [tplCfg, Cfg.top] at hx; omega)) _ (by simp only [tplCfg]; omega),
            hVV _ hA, Nat.mod_eq_of_lt hlt]
        · rw [hzero _ (by omega)]
      unfold OutputsSupport
      rw [hlist]; exact hOS
    · 
      refine wp_skip ⟨?_, ?_⟩
      · refine hcost0 _ ?_ hc'
        simp only [Ex.size, eRd, eCell, eVB, eT]; omega
      intro x hx ⟨s', ⟨k, hk, hks, hh⟩, hOS⟩
      have hs' := hsame k s' hks hh
      subst hs'
      have := outList_length_le _ x hOS
      rw [hceval, if_pos (by omega)] at hb
      exact absurd hb one_ne_zero
  · 
    refine wp_ite (by simp [Ex.depth, eRd, eCell, eVB]) (fun hb => ?_) (fun _ => ?_)
    · rw [hstat, hst0, Nat.zero_mod] at hb; exact absurd rfl hb
    refine wp_skip ⟨?_, ?_⟩
    · refine hcost0 _ ?_ (by simpa using hc)
      simp only [Ex.size, eRd, eCell, eVB]; omega
    intro x _ ⟨s', ⟨k, hk, hks, hh⟩, _⟩
    exact absurd (hks ▸ hh) (hnh k (by exact_mod_cast hk))
theorem packMem_blockOf (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (bo Mb : ℕ) (hbo : bo = 0)
    (hMb : Mb = M) (a : ℕ) : packMem W (blockOf y bo Mb) a = packMem W y a := by
  subst hbo hMb
  congr 1
  funext q
  simp [blockOf]
theorem dec1_main (hG : EmuOK G) (E : RAMEnv) (D : M1) (hM : M1OK progs E D) (hR : Room1 E D)
    (y : Fin D.R → ZMod 2) : WP G progs E dec1St (decStart E y) (Post1 progs E D y) := by
  have hG' : LenOK G := hG.1
  have hW := hR.W_ge
  have hpool := hR.pool
  have hwork := hR.work
  have hpay := hR.payload
  have hWcr := hR.Wcr_le
  have htl := hR.tpl_lt
  have hpwle := hR.pw_le
  have htb := hR.tplBase
  obtain ⟨hWc, hpw, hbo, hMb, hvsz, hagr, hEcW⟩ := hM.tpl
  rw [show (2 : ℕ) ^ 20 = 1048576 by norm_num] at hpool
  have hWlt : E.W < 2 ^ E.W := Nat.lt_two_pow_self
  have h4 : 2 ^ D.Wcr * 4 ≤ 2 ^ E.W := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpwT : (tplAt E.det 0).pw = E.det (E.det dTpl + 3) := by simp [tplAt, tPw]
  set tp := tplAt E.det 0 with htp
  set VB := E.det dVB with hVBdef
  set F := E.det dFree with hFdef
  set P := 2 ^ E.W with hP
  have hV : VB + 4096 < P := lt_of_le_of_lt hwork (lt_of_le_of_lt (Nat.le_add_right _ _) hpool)
  have hVmod : VB % P = VB := Nat.mod_eq_of_lt (by omega)
  have hV' : E.det dVB + 4096 < 2 ^ E.W := hV
  have cell : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (eCell k).eval E m = VB + k :=
    fun m k hk => d01_ev_cell (m := m) hW hV' hk
  have hcfgOf : cfgOf E = VB + 128 := by
    unfold cfgOf; rw [hM.hcfg]; exact Nat.mod_eq_of_lt (by omega)
  have hTW : E.det dTW % 2 ^ E.W = E.W := by rw [hM.hTW]; exact Nat.mod_eq_of_lt hWlt
  have hfpc : fpCell E = VB + 2 := by unfold fpCell vbOf; rw [hVmod]
  have hvb : vbOf E = VB := hVmod
  refine wp_seq (wp_st (by simp [Ex.depth, eCell, eVB]) (by simp [Ex.depth, eFree])
    (A := VB + 2) (V := F) (cell _ 2 (by omega))
    (by unfold eFree; exact ev_detc (small_lt hW (by decide)) (by omega)) ?_)
  set m1 := Function.update (decStart E y) (VB + 2) F with hm1
  have hk0 : (Ex.c 0).eval E m1 = 0 := ev_c (by omega)
  have hpwv : eTplPw.eval E m1 = tp.pw := by
    have hin : (Ex.add (.det (.c dTpl)) (.c tPw)).eval E m1 = E.det dTpl + 3 :=
      ev_add_eq (ev_detc (small_lt hW (by decide)) (by omega))
        (ev_c (by have : tPw = 3 := rfl; omega)) (by have : tPw = 3 := rfl; omega)
    show E.det ((Ex.add (.det (.c dTpl)) (.c tPw)).eval E m1) % P = _
    rw [hin, ← hpwT, hpw]
    exact Nat.mod_eq_of_lt (by omega)
  have hfpF : m1 (fpCell E) = F := by rw [hfpc, hm1, Function.update_apply, if_pos rfl]
  refine wp_seq (wp_decCall hG (κ := .c 0) (k := kCdec) (lst := .c 0) (len := .c 0) (v1 := eTplPw)
    (v2 := .c 0) (by simp [Ex.depth]) (by simp [Ex.depth]) (by simp [Ex.depth])
    (by simp [Ex.depth, eTplPw]) (by simp [Ex.depth]) (M := D.R) (m := m1) ?_ y ?_ ?_ D.Ecr ?_ ?_
    [] ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · 
    refine { W_ge := hW, cfg_eq := by rw [hcfgOf, hvb], payload := by rw [hvb]; exact hpay.1,
             fp_ge := by rw [hfpF, hvb]; exact hwork, fresh := ?_, M_lt := hpay.2, hTW := hTW }
    rw [hfpF]
    intro x hx
    rw [hm1, Function.update_apply, if_neg (by omega)]
    exact hintMem_nil_ge y (by omega)
  · intro a ha
    rw [hm1, Function.update_apply, if_neg (by omega)]
    exact hintMem_nil_lt y ha
  · rw [hk0, ← htp]
    exact { Wc_pos := by rw [hWc]; exact hWcr.2.1, Wc_le := by rw [hWc]; exact hWcr.1,
            vsize_ge := by rw [hWc, hvsz], RS_ge := htl.2.2.2.2.2.1,
            room := by rw [hfpF]; omega, fuel_lt := ⟨htl.1, htl.2.1⟩, det_lt := htl.2.2.1,
            perm_le := htl.2.2.2.1, coeff_le := htl.2.2.2.2.1, pw_le := htl.2.2.2.2.2.2,
            pw_eq := by rw [hpw, hWc, hMb], block := by rw [hbo, hMb, Nat.zero_add] }
  · rw [hk0]; exact hagr
  · rw [hk0, hEcW, hWc]
  · rw [hk0]; rfl
  · intro i hi; simp at hi
  · rw [hk0]; simpa using htl.2.2.2.2.2.2
  · rw [hpwv, hk0, hpw, hWc]; exact hpwle
  · rw [hk0]; exact Nat.zero_le _
  · intro m'' _; rfl
  · intro m'' _; rfl
  · intro m'' _; rfl
  · intro m'' _; rfl
  · simp [Ex.size, eTplPw]
  · rw [hk0]; omega
  · intro i hi; simp at hi
  · intro i hi; simp at hi
  intro c m' t g c0 Pr hfr hfp hfresh hrc hcase
  have ht : t = tp := by show tplAt E.det ((Ex.c 0).eval E m1) = tp; rw [hk0]
  have hg : g = tplCfg tp F tp.fuelDec := by
    show tplCfg t (m1 (fpCell E)) t.fuelDec = _; rw [ht, hfpF]
  have hc0 : c0 = decoderStart D.Wcr y [] := by
    show (⟨0, fun r => if r.val = 1 then eTplPw.eval E m1 else
          if r.val = 2 then (Ex.c 0).eval E m1 else 0,
        fun a => if a < t.pw then packMem t.Wc (blockOf y t.bo t.Mb) a
          else ([] : List ℕ).getD (a - t.pw) 0⟩ : RAMState) = _
    rw [hpwv, hk0, ht]
    unfold decoderStart initState
    congr 1
    · funext r
      by_cases h1 : r = 1
      · subst h1; simp [hpw]
      · have h1v : r.val ≠ 1 := fun e => h1 (Fin.ext (by simpa using e))
        by_cases h2 : r = 2
        · subst h2; simp
        · have h2v : r.val ≠ 2 := fun e => h2 (Fin.ext (by simpa using e))
          simp only [h1v, h2v, h1, h2, if_false]
          split_ifs <;> rfl
    · funext a
      unfold hintMem
      rw [hpw, hWc]
      split_ifs with ha
      · exact packMem_blockOf _ y _ _ hbo hMb a
      · rfl
  have hPr : Pr = progs.getD kCdec [] := rfl
  clear_value Pr c0 g t
  subst ht hg hc0 hPr
  rw [hcfgOf] at hcase hrc
  rw [hfpF, hfpc] at hfp
  exact dec1_tail hG E D hM hR y _ (by simp [Ex.size, eCell, eVB, eFree]) c m' hfp hrc hcase
theorem dec1time_ok : ∀ (G : EmuGen) (progs : List Program), Dec1TimeSpec G progs dec1St :=
  fun _ _ => ⟨callK + 1000, fun E D hG hM hR y =>
    wp_mono (dec1_main hG E D hM hR y) (fun _ _ h => h.1)⟩
theorem dec1corr_ok : ∀ (G : EmuGen) (progs : List Program), Dec1CorrectSpec G progs dec1St :=
  fun _ _ E D hG hM hR x hx hh =>
    wp_mono (dec1_main hG E D hM hR (D.Hcr x)) (fun _ _ h => h.2 x hx hh)
end Mode1
end LinearSetReconciliation327.Main.Z
end


