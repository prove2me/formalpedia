-- Prove2me | Definitions.hex_5d.hex_96.Def_LinearSetReconciliation327_Main_ZR_PhC1
-- name    : LinearSetReconciliation327_Main_ZR_PhC1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:40:04.893061+00:00
-- url     : https://prove2.me/theorems/5d9649db-c5a2-5ef9-8369-2fd757f22d08
-- title:
--   Theorem 6.5 library chunk PhC1
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_97.hex_e8.Def_LinearSetReconciliation327_Main_ZR_D2Base

set_option maxHeartbeats 4000000

section

namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
theorem pc_bits_sum_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega
theorem pc_bits_sum_bit (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w k : ℕ) (hk : k < w) :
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
        Nat.div_eq_of_lt (pc_bits_sum_lt f hf k), Nat.zero_add]
      have := hf k; omega
theorem pc_zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem pc_zmod2_val_le (u : ZMod 2) : u.val ≤ 1 := by
  rcases pc_zmod2_cases u with h | h <;> subst h <;> decide
def pcBit (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) : ℕ :=
  if h : a * W + k < M then (y ⟨a * W + k, h⟩).val else 0
theorem pcBit_le (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) : pcBit W y a k ≤ 1 := by
  unfold pcBit; split_ifs
  · exact pc_zmod2_val_le _
  · omega
theorem pc_packMem_eq (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a = ∑ k ∈ range W, pcBit W y a k * 2 ^ k := by
  have hg : ∀ k ∈ range W, pcBit W y a k * 2 ^ k =
      (if h : a * W + k < M then (if y ⟨a * W + k, h⟩ = 1 then 2 ^ k else 0) else 0) := by
    intro k _
    unfold pcBit
    split_ifs with h1 h2
    · rw [h2, show ZMod.val (1 : ZMod 2) = 1 from rfl, one_mul]
    · rcases pc_zmod2_cases (y ⟨a * W + k, h1⟩) with h3 | h3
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
theorem pc_packMem_bit (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) (hk : k < W) :
    packMem W y a / 2 ^ k % 2 = pcBit W y a k := by
  rw [pc_packMem_eq W hW]; exact pc_bits_sum_bit _ (pcBit_le W y a) W k hk
theorem pc_div_lt_wordsOf {W n p : ℕ} (hW : 0 < W) (hp : p < n) : p / W < wordsOf W n := by
  unfold wordsOf
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hW, Nat.add_mul, one_mul]
  have := Nat.div_mul_le_self p W
  omega
theorem pc_packMem_inj (W : ℕ) (hW : 0 < W) {M : ℕ} (y1 y2 : Fin M → ZMod 2)
    (h : ∀ a < wordsOf W M, packMem W y1 a = packMem W y2 a) : y1 = y2 := by
  funext p
  have ha := pc_div_lt_wordsOf hW p.isLt
  have e := congrArg (fun v => v / 2 ^ (p.val % W) % 2) (h _ ha)
  rw [pc_packMem_bit W hW _ _ _ (Nat.mod_lt _ hW), pc_packMem_bit W hW _ _ _ (Nat.mod_lt _ hW)] at e
  unfold pcBit at e
  have hlt : p.val / W * W + p.val % W < M := by rw [Nat.div_add_mod']; exact p.isLt
  rw [dif_pos hlt, dif_pos hlt] at e
  have hpe : (⟨p.val / W * W + p.val % W, hlt⟩ : Fin M) = p := Fin.ext (Nat.div_add_mod' _ _)
  rw [hpe] at e
  exact ZMod.val_injective 2 e
theorem pc_payOK_inj {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] {E : RAMEnv}
    {D : M2 F} {m : ℕ → ℕ} (hW : 0 < E.W) {y1 y2 : Fin D.Mtot → ZMod 2} (h1 : PayOK E D m y1)
    (h2 : PayOK E D m y2) : y1 = y2 :=
  pc_packMem_inj E.W hW y1 y2 (fun a ha => by rw [← h1 a ha, ← h2 a ha])
section Eval
variable {E : RAMEnv} {m : ℕ → ℕ}
def pcD (k : ℕ) : Ex := .det (.c k)
def pcRd (k : ℕ) : Ex := .m (scalE k)
theorem pc_ev_c {v : ℕ} (h : v < 2 ^ E.W) : (Ex.c v).eval E m = v := Nat.mod_eq_of_lt h
theorem pc_ev_D {k : ℕ} (hk : k < 2 ^ E.W) (hd : E.det k < 2 ^ E.W) :
    (pcD k).eval E m = E.det k := by
  show E.det (k % 2 ^ E.W) % 2 ^ E.W = _
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hd]
theorem pc_ev_add {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x + y < 2 ^ E.W) : (Ex.add a b).eval E m = x + y := by
  show (a.eval E m + b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
theorem pc_ev_mul {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x * y < 2 ^ E.W) : (Ex.mul a b).eval E m = x * y := by
  show (a.eval E m * b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
theorem pc_ev_m {a : Ex} {x : ℕ} (ha : a.eval E m = x) (h : m x < 2 ^ E.W) :
    (Ex.m a).eval E m = m x := by
  show m (a.eval E m) % 2 ^ E.W = _
  rw [ha, Nat.mod_eq_of_lt h]
theorem pc_ev_m' {a : Ex} {x : ℕ} (ha : a.eval E m = x) :
    (Ex.m a).eval E m = m x % 2 ^ E.W := by
  show m (a.eval E m) % 2 ^ E.W = _
  rw [ha]
theorem pc_ev_det {a : Ex} {x : ℕ} (ha : a.eval E m = x) (h : E.det x < 2 ^ E.W) :
    (Ex.det a).eval E m = E.det x := by
  show E.det (a.eval E m) % 2 ^ E.W = _
  rw [ha, Nat.mod_eq_of_lt h]
theorem pc_ev_lt {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (hW : 1 < 2 ^ E.W) : (Ex.lt a b).eval E m = if x < y then 1 else 0 := by
  show (if a.eval E m < b.eval E m then 1 else 0) % 2 ^ E.W = _
  rw [ha, hb]; split_ifs <;> simp [Nat.mod_eq_of_lt hW]
theorem pc_ev_bxor {a b : Ex} {x y : ℕ} (ha : a.eval E m = x) (hb : b.eval E m = y)
    (h : x ^^^ y < 2 ^ E.W) : (Ex.bxor a b).eval E m = x ^^^ y := by
  show (a.eval E m ^^^ b.eval E m) % 2 ^ E.W = _
  rw [ha, hb, Nat.mod_eq_of_lt h]
end Eval
section Facts
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
structure PcF (E : RAMEnv) (D : M2 F) : Prop where
  W8 : 8 ≤ E.W
  vb : vbOf E = E.det dVB
  cfg : cfgOf E = E.det dVB + 128
  work : E.det dVB + 4096 ≤ E.det dFree
  pay : wordsOf E.W D.Mtot + 2 ≤ E.det dVB
  Mt : D.Mtot + E.W ≤ 2 ^ E.W
  cap : fpCap E D + 64 < 2 ^ E.W
  free : E.det dFree ≤ fpCap E D
  big : D.P.n + D.P.d * D.P.B + D.P.resid + E.det dRSmax + D.P.d * D.P.ell + 8 * D.P.d +
    D.P.ell + D.P.B + 2 ≤ fpCap E D - E.det dFree
theorem pc_facts {progs : List Program} {E : RAMEnv} {D : M2 F} (hM : M2OK progs E D)
    (hR : Room2 E D) : PcF E D := by
  have hpool := hR.pool
  have hwk := hR.work
  have hpay := hR.payload
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (D.P.d + 2) * (D.P.ell + D.P.B + 2) *
      (D.P.n + D.P.resid + E.det dRSmax + 2) := ⟨_, rfl⟩
  have e20 : 2 ^ 20 * (D.P.d + 2) * (D.P.ell + D.P.B + 2) * (D.P.n + D.P.resid + E.det dRSmax + 2)
      = 2 ^ 20 * Y := by rw [hY]; ring
  have hcap : fpCap E D = E.det dFree + 2 ^ 19 * Y := by unfold fpCap; rw [hY]; ring
  rw [e20] at hpool
  have h1 : D.P.n + D.P.resid + E.det dRSmax + 2 ≤ Y := by
    rw [hY]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have h2 : (D.P.d + 2) * (D.P.ell + D.P.B + 2) ≤ Y := by
    rw [hY]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h3 : D.P.d * D.P.B + D.P.d * D.P.ell + 8 * D.P.d + D.P.ell + D.P.B + 2 ≤
      4 * ((D.P.d + 2) * (D.P.ell + D.P.B + 2)) := by nlinarith
  have hvb : vbOf E = E.det dVB := Nat.mod_eq_of_lt (by omega)
  refine ⟨hR.W_ge, hvb, ?_, hwk, hpay.1, hpay.2, ?_, ?_, ?_⟩
  · unfold cfgOf; rw [hM.hcfg, Nat.mod_eq_of_lt (by omega)]
  · rw [hcap]; omega
  · rw [hcap]; omega
  · rw [hcap]; omega
end Facts
theorem pc_loop {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : LenOK G) {c : Ex} {s : St}
    (hc : c.depth ≤ 16) (N : ℕ) (I : ℕ → (ℕ → ℕ) → ℕ → Prop) (Q : ℕ → (ℕ → ℕ) → Prop)
    (hexit : ∀ n m acc, I n m acc → c.eval E m = 0 → Q (acc + (c.size + 1)) m)
    (hcond : ∀ n m acc, I n m acc → c.eval E m ≠ 0 → n < N)
    (hbody : ∀ n m acc, I n m acc → c.eval E m ≠ 0 →
      WP G progs E s m (fun c1 m1 => I (n + 1) m1 (acc + (c.size + 1 + c1 + 1)))) :
    ∀ n m acc, I n m acc → WP G progs E (.loop c s) m (fun c' m' => Q (acc + c') m') := by
  suffices H : ∀ r n, N - n ≤ r → ∀ m acc, I n m acc →
      WP G progs E (.loop c s) m (fun c' m' => Q (acc + c') m') from fun n => H _ n le_rfl
  intro r
  induction r with
  | zero =>
    intro n hr m acc hI
    refine wp_loop hc (fun h0 => hexit n m acc hI h0) (fun h0 => ?_)
    have := hcond n m acc hI h0; omega
  | succ r ih =>
    intro n hr m acc hI
    refine wp_loop hc (fun h0 => hexit n m acc hI h0) (fun h0 => ?_)
    have hn := hcond n m acc hI h0
    refine wp_mono (hbody n m acc hI h0) ?_
    intro c1 m1 hI1
    refine wp_mono (ih (n + 1) (by omega) m1 _ hI1) ?_
    intro c2 m2 hQ
    have e : acc + (c.size + 1 + c1 + 1) + c2 = acc + (c.size + 1 + c1 + 1 + c2) := by ring
    rw [e] at hQ; exact hQ
theorem pc_lay_XL (E : RAMEnv) : (lay E).XL = E.det dFree + E.det dD * E.det dEll +
    7 * E.det dD + E.det dEll + 1 := by
  simp only [lay]; ring
theorem pc_lay_EL (E : RAMEnv) : (lay E).EL = (lay E).XL + E.det dD * E.det dB := by
  simp only [lay]
theorem pc_lay_top (E : RAMEnv) : (lay E).top = (lay E).EL + E.det dT := by
  simp only [lay]
section PhResidDefs
def pcKapE : Ex := .add (pcD dEll) (.add (pcD dB) (.c 1))
def pcXLE : Ex :=
  .add (.add (.add (pcD dFree) (.mul (pcD dD) (pcD dEll))) (.mul (.c 7) (pcD dD))) (.add (pcD dEll) (.c 1))
def pcPwE : Ex := .det (.add (pcD dTpl) (.add (.mul (.c 16) pcKapE) (.c tPw)))
def pcInc (k : ℕ) : St := .store (scalE k) (.add (pcRd k) (.c 1))
def pcTogBody : St := .seq (togCall pcKapE (.m (.add (pcRd 6) (pcRd 7))) kCup) (pcInc 7)
def pcTogLoop : St := .loop (.lt (pcRd 7) (pcRd sNX)) pcTogBody
def pcCopyBody : St :=
  .seq (.ite (.lt (.add (pcRd 144) (pcRd 7)) (pcRd 139))
          (vreadSt (.add (pcRd 8) (pcRd 7)) (.add (pcRd 144) (pcRd 7)))
          (.store (.add (pcRd 8) (pcRd 7)) (.c 0)))
   (.seq (.ite (.lt (.m (.add (pcRd 8) (pcRd 7))) (pcD dN)) .skip (.store (scalE 9) (.c 0)))
     (pcInc 7))
def pcCopyLoop : St := .loop (.lt (pcRd 7) (pcRd 145)) pcCopyBody
def pcCopy : St :=
  .seq (.store (scalE 8) (.add (pcRd 6) (.mul (pcD dD) (pcD dB))))
  (.seq (.store (scalE 9) (.c 1))
  (.seq (.store (scalE 7) (.c 0))
  (.seq pcCopyLoop
   (.ite (pcRd 9) (.store (scalE sNE) (pcRd 145)) .skip))))
def pcTail : St :=
  .ite (pcRd 160) (.ite (.lt (pcRd 145) (.add (pcD dT) (.c 1))) pcCopy .skip) .skip
def phResidImpl : St :=
  .seq (.store (scalE 6) pcXLE)
  (.seq (.store (scalE 7) (.c 0))
  (.seq pcTogLoop
  (.seq (decCall pcKapE kCdec (.c 0) (.c 0) pcPwE (.c 0))
  (.seq (.store (scalE sNE) (.c 0)) pcTail))))
end PhResidDefs
def pcC0 (t : Tpl) (v1 v2 : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (L : List ℕ) : RAMState :=
  ⟨0, fun r => if r.val = 1 then v1 else if r.val = 2 then v2 else 0,
    fun a => if a < t.pw then packMem t.Wc (blockOf y t.bo t.Mb) a else L.getD (a - t.pw) 0⟩
section Wrap
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem pc_decCall (hG : EmuOK G)
    {κ lst len v1 v2 : Ex} {k : ℕ} (hκ : κ.depth ≤ 8) (hl : lst.depth ≤ 8) (hlen : len.depth ≤ 8)
    (h1 : v1.depth ≤ 8) (h2 : v2.depth ≤ 8)
    {M : ℕ} {m : ℕ → ℕ} (hctx : CallCtx E M m) (y : Fin M → ZMod 2)
    (hy : ∀ a < wordsOf E.W M, m a = packMem E.W y a)
    (t : Tpl) (ht : tplAt E.det (κ.eval E m) = t)
    (htpl : TplOK E M m t) (Ec : RAMEnv) (hag : TplAgree E Ec t) (hEcW : Ec.W = t.Wc)
    (L : List ℕ) (hL : L.length = len.eval E m)
    (hLm : ∀ i < L.length, m (lst.eval E m + i) = L.getD i 0)
    (hLroom : t.pw + L.length ≤ t.vsize)
    (hv1 : v1.eval E m ≤ 2 ^ t.Wc) (hv2 : v2.eval E m ≤ 2 ^ t.Wc)
    (hκI : CfgIndep E κ m) (hlI : CfgIndep E lst m) (hnI : CfgIndep E len m) (h1I : CfgIndep E v1 m)
    (hsz : κ.size + lst.size + len.size + v1.size + v2.size ≤ 500)
    (hκa : E.det dTpl + 16 * κ.eval E m + 16 ≤ 2 ^ E.W)
    (hLloc : ∀ i < L.length, (lst.eval E m + i < cfgOf E ∨ cfgOf E + 64 ≤ lst.eval E m + i) ∧
      lst.eval E m + i < m (fpCell E))
    (hLlt : ∀ i < L.length, L.getD i 0 < 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m',
      (∀ x, x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) → x ≠ fpCell E → m' x = m x) →
      m' (fpCell E) = m (fpCell E) + t.RS → Fresh m' (m (fpCell E) + t.RS) →
      readCfg m' (cfgOf E) = tplCfg t (m (fpCell E)) t.fuelDec →
      ((∃ kk ≤ t.fuelDec,
          Halted (progs.getD k []) ((step (progs.getD k []) Ec)^[kk] (pcC0 t (v1.eval E m) (v2.eval E m) y L)) ∧
          (∀ j < kk, ¬ Halted (progs.getD k [])
            ((step (progs.getD k []) Ec)^[j] (pcC0 t (v1.eval E m) (v2.eval E m) y L))) ∧
          m' (cfgOf E + 32) = 1 ∧
          (∀ i : Fin 16, m' (cfgOf E + 16 + i.val) =
            ((step (progs.getD k []) Ec)^[kk] (pcC0 t (v1.eval E m) (v2.eval E m) y L)).regs i) ∧
          (∀ a < t.vsize, VV E.W m' (tplCfg t (m (fpCell E)) t.fuelDec) a =
            ((step (progs.getD k []) Ec)^[kk] (pcC0 t (v1.eval E m) (v2.eval E m) y L)).mem a) ∧
          (∀ a, t.vsize ≤ a →
            ((step (progs.getD k []) Ec)^[kk] (pcC0 t (v1.eval E m) (v2.eval E m) y L)).mem a = 0) ∧
          (∀ a < t.pw, m' ((tplCfg t (m (fpCell E)) t.fuelDec).flag a) ≤ 1) ∧
          c ≤ callK * (kk + L.length + 1)) ∨
       ((∀ kk ≤ t.fuelDec, ¬ Halted (progs.getD k [])
          ((step (progs.getD k []) Ec)^[kk] (pcC0 t (v1.eval E m) (v2.eval E m) y L))) ∧
          m' (cfgOf E + 32) = 0 ∧ c ≤ callK * (t.fuelDec + L.length + 1))) → Q c m') :
    WP G progs E (decCall κ k lst len v1 v2) m Q := by
  subst ht
  exact wp_decCall hG hκ hl hlen h1 h2 hctx y hy htpl Ec hag hEcW L hL hLm hLroom hv1 hv2
    hκI hlI hnI h1I hsz hκa hLloc hLlt hQ
theorem pc_togCall (hG : EmuOK G)
    {κ row : Ex} {k : ℕ} (hκ : κ.depth ≤ 8) (hrow : row.depth ≤ 8)
    {M : ℕ} {m : ℕ → ℕ} (hctx : CallCtx E M m) (y : Fin M → ZMod 2)
    (hy : ∀ a < wordsOf E.W M, m a = packMem E.W y a)
    (t : Tpl) (ht : tplAt E.det (κ.eval E m) = t)
    (htpl : TplOK E M m t) (Ec : RAMEnv) (hag : TplAgree E Ec t) (hEcW : Ec.W = t.Wc)
    {N Mb : ℕ} (hMb : Mb = t.Mb) (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin Mb → ZMod 2))
    (htog : TogglesWithin (progs.getD k []) Ec H (t.fuelUp : ℝ))
    (j : Fin N) (hj : row.eval E m = j.val) (hjW : j.val ≤ 2 ^ t.Wc)
    (hκI : CfgIndep E κ m) (hsz : κ.size + row.size ≤ 500)
    (hκa : E.det dTpl + 16 * κ.eval E m + 16 ≤ 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', (∀ a < wordsOf E.W M,
        m' a = packMem E.W (y + embedBlock t.bo (H (Pi.single j 1))) a) →
      m' (fpCell E) = m (fpCell E) + t.RS →
      Fresh m' (m (fpCell E) + t.RS) →
      (∀ x, wordsOf E.W M ≤ x → x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) →
        x ≠ fpCell E → m' x = m x) →
      c ≤ callK * (t.fuelUp + 1) → Q c m') :
    WP G progs E (togCall κ row k) m Q := by
  subst ht
  obtain ⟨H', hT, hEm⟩ := togglesWithin_cast hMb H
  refine wp_togCall hG hκ hrow hctx y hy htpl Ec hag hEcW H' (hT _ _ _ htog) j hj hjW hκI hsz hκa ?_
  intro c m' h1 h2 h3 h4 h5
  refine hQ c m' ?_ h2 h3 h4 h5
  intro a ha; rw [h1 a ha, hEm]
end Wrap
noncomputable def pcSum (N : ℕ) (L : List ℕ) : Fin N → ZMod 2 := (L.map fun v => vecOf N {v}).sum
theorem pc_listAt_succ (m : ℕ → ℕ) (b i : ℕ) : listAt m b (i + 1) = listAt m b i ++ [m (b + i)] := by
  simp [listAt, List.range_succ]
theorem pc_listAt_length (m : ℕ → ℕ) (b i : ℕ) : (listAt m b i).length = i := by simp [listAt]
theorem pc_listAt_congr {m m' : ℕ → ℕ} {b i : ℕ} (h : ∀ k < i, m' (b + k) = m (b + k)) :
    listAt m' b i = listAt m b i := by
  unfold listAt
  exact List.map_congr_left (fun k hk => h k (List.mem_range.1 hk))
theorem pc_sum_append (N : ℕ) (L : List ℕ) (v : ℕ) :
    pcSum N (L ++ [v]) = pcSum N L + vecOf N {v} := by
  simp [pcSum, List.map_append, List.sum_append]
theorem pc_sum_nodup (N : ℕ) (L : List ℕ) (hL : L.Nodup) : pcSum N L = vecOf N L.toFinset := by
  induction L with
  | nil => funext i; simp [pcSum, vecOf]
  | cons v L ih =>
    rw [List.nodup_cons] at hL
    unfold pcSum at ih ⊢
    rw [List.map_cons, List.sum_cons, ih hL.2]
    funext i
    simp only [Pi.add_apply, vecOf, List.toFinset_cons, Finset.mem_insert, Finset.mem_singleton,
      List.mem_toFinset]
    by_cases h1 : i.val = v
    · subst h1; simp [hL.1]
    · simp [h1]
theorem pc_single_eq (N : ℕ) (j : Fin N) : (Pi.single j 1 : Fin N → ZMod 2) = vecOf N {j.val} := by
  funext i
  simp only [vecOf, Finset.mem_singleton]
  by_cases h : i = j
  · subst h; simp
  · rw [Pi.single_eq_of_ne h, if_neg (fun e => h (Fin.ext e))]
theorem pc_step_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) : ∀ i, (step P Ec s).regs i ≤ B := by
  intro i
  have hw : ∀ (d : Fin 16) (v : ℕ), Function.update s.regs d (v % 2 ^ Ec.W) i ≤ B := by
    intro d v; rw [Function.update_apply]; split_ifs
    · exact le_trans (Nat.mod_lt _ (by positivity)).le hB
    · exact h i
  unfold step
  split <;> first | exact h i | exact hw _ _
theorem pc_iter_regs_le {P : Program} {Ec : RAMEnv} {s : RAMState} {B : ℕ} (hB : 2 ^ Ec.W ≤ B)
    (h : ∀ i, s.regs i ≤ B) (k : ℕ) : ∀ i, ((step P Ec)^[k] s).regs i ≤ B := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact pc_step_regs_le hB ih
theorem pc_VV_congr (W : ℕ) (hW : 0 < W) (m m₁ : ℕ → ℕ) (g : Cfg) (B1 : ℕ)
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
theorem pc_le_mul_wordsOf (W M : ℕ) (hW : 0 < W) : M ≤ wordsOf W M * W := by
  unfold wordsOf
  have := Nat.lt_div_mul_add (a := M + W - 1) hW
  omega
section Copy
variable {G : EmuGen} {progs : List Program}
theorem pc_copyLoop_ok (hG : EmuOK G) (E : RAMEnv) (VB EL n : ℕ)
    (mA : ℕ → ℕ) (g : Cfg) (hW : 8 ≤ E.W) (hVB : E.det dVB = VB) (hV : VB + 4096 < 2 ^ E.W)
    (hcfg : cfgOf E = VB + 128) (hTW : E.det dTW % 2 ^ E.W = E.W)
    (hN : ∀ m : ℕ → ℕ, (pcD dN).eval E m = n) (hnP : n < 2 ^ E.W)
    (hrc : readCfg mA (VB + 128) = g)
    (hs1 : g.Wc + 2 ≤ E.W) (hs2 : g.bo + g.pw * g.Wc < 2 ^ E.W) (hs3 : g.top < 2 ^ E.W)
    (hs4 : (g.bo + g.pw * g.Wc) / E.W + 2 ≤ VB + 128) (hs5 : VB + 192 ≤ g.S)
    (hcong : g.bo + g.Mb ≤ VB * E.W) (hEL1 : VB + 192 ≤ EL)
    (hEL2 : EL + mA (VB + 145) % 2 ^ E.W ≤ g.S)
    (h8 : mA (VB + 8) = EL) (h7 : mA (VB + 7) = 0) (h9 : mA (VB + 9) = 1)
    (hgMb : g.Mb < 2 ^ E.W) (hgfl : ∀ a < g.pw, mA (g.flag a) < 2 ^ E.W) :
    WP G progs E pcCopyLoop mA (fun c m' =>
      c ≤ (callK + 200) * (mA (VB + 145) % 2 ^ E.W) + 100 ∧
      (∀ x, x ≠ VB + 7 → x ≠ VB + 9 → (x < EL ∨ EL + mA (VB + 145) % 2 ^ E.W ≤ x) →
        (x < VB + 162 ∨ VB + 192 ≤ x) → m' x = mA x) ∧
      (∀ j < mA (VB + 145) % 2 ^ E.W, m' (EL + j) =
        if (mA (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W < mA (VB + 139) % 2 ^ E.W then
          VV E.W mA g ((mA (VB + 144) % 2 ^ E.W + j) % 2 ^ E.W) % 2 ^ E.W else 0) ∧
      m' (VB + 9) = if (∀ j < mA (VB + 145) % 2 ^ E.W, m' (EL + j) < n) then 1 else 0) := by
  have hG' : LenOK G := hG.1
  have hS_top : g.S ≤ g.top := by unfold Cfg.top; omega
  set P := 2 ^ E.W with hP
  set ρ1 := mA (VB + 145) % P with hρ1
  set ρ0 := mA (VB + 144) % P with hρ0
  set vs := mA (VB + 139) % P with hvs
  have hV' : E.det dVB + 4096 < P := by rw [hVB]; exact hV
  have hP0 : 0 < P := by positivity
  have hW0 : 0 < E.W := by omega
  have h1P : 1 < P := by
    have : (2 : ℕ) ^ 1 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp at this; omega
  have cell : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (scalE k).eval E m = VB + k := by
    intro m k hk
    refine pc_ev_add (pc_ev_D (by
      have : (2 : ℕ) ^ 8 ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hW
      simp only [dVB]; omega) (by omega)) (pc_ev_c (by omega)) (by omega) |>.trans (by rw [hVB])
  have ev : ∀ (m : ℕ → ℕ) (k : ℕ), k ≤ 4096 → (pcRd k).eval E m = m (VB + k) % P :=
    fun m k hk => pc_ev_m' (cell m k hk)
  have hvsg : vs ≤ g.vsize := by
    have : g.vsize = mA (VB + 139) := by
      rw [← hrc]; show mA (VB + 128 + 11) = _; rw [show VB + 128 + 11 = VB + 139 by omega]
    rw [this]; exact Nat.mod_le _ _
  let val : ℕ → ℕ := fun j =>
    if (ρ0 + j) % P < vs then VV E.W mA g ((ρ0 + j) % P) % P else 0
  let FR : (ℕ → ℕ) → Prop := fun m => ∀ x, x ≠ VB + 7 → x ≠ VB + 9 → (x < EL ∨ EL + ρ1 ≤ x) →
    (x < VB + 162 ∨ VB + 192 ≤ x) → m x = mA x
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun i m acc => i ≤ ρ1 ∧ m (VB + 7) = i ∧ FR m ∧
    (∀ j < i, m (EL + j) = val j) ∧ m (VB + 9) = (if (∀ j < i, val j < n) then 1 else 0) ∧
    acc ≤ (callK + 200) * i
  have hrcI : ∀ m : ℕ → ℕ, FR m → readCfg m (VB + 128) = g := by
    intro m hfr
    rw [← hrc]; unfold readCfg
    congr 1 <;> exact hfr _ (by omega) (by omega) (by omega) (by omega)
  have hloop := pc_loop (G := G) (progs := progs) (E := E) hG' (c := .lt (pcRd 7) (pcRd 145))
    (s := pcCopyBody) (by simp [Ex.depth, pcRd, scalE]) ρ1 I
    (fun c m' => c ≤ (callK + 200) * ρ1 + 100 ∧ FR m' ∧ (∀ j < ρ1, m' (EL + j) = val j) ∧
      m' (VB + 9) = if (∀ j < ρ1, m' (EL + j) < n) then 1 else 0) ?exit ?cond ?body
  case exit =>
    rintro i m acc ⟨hi, h3, hfr, hv, hfl, hacc⟩ hc
    have hiP : i < P := by omega
    have : ¬ i < ρ1 := by
      intro hlt
      rw [pc_ev_lt (ev m 7 (by omega)) (ev m 145 (by omega)) h1P, h3,
        hfr _ (by omega) (by omega) (by omega) (by omega), Nat.mod_eq_of_lt hiP, if_pos hlt] at hc
      exact one_ne_zero hc
    have hiρ : i = ρ1 := by omega
    subst hiρ
    refine ⟨?_, hfr, hv, ?_⟩
    · have : (Ex.lt (pcRd 7) (pcRd 145)).size + 1 ≤ 100 := by decide
      omega
    · rw [hfl]
      congr 1
      exact propext ⟨fun h j hj => hv j hj ▸ h j hj, fun h j hj => hv j hj ▸ h j hj⟩
  case cond =>
    rintro i m acc ⟨hi, h3, hfr, -⟩ hc
    have hiP : i < P := by omega
    by_contra hlt
    apply hc
    rw [pc_ev_lt (ev m 7 (by omega)) (ev m 145 (by omega)) h1P, h3,
      hfr _ (by omega) (by omega) (by omega) (by omega), Nat.mod_eq_of_lt hiP, if_neg hlt]
  case body =>
    rintro i m acc ⟨hi, h3, hfr, hv, hfl, hacc⟩ hc
    have hiP : i < P := by omega
    have hiρ : i < ρ1 := by
      by_contra hlt
      apply hc
      rw [pc_ev_lt (ev m 7 (by omega)) (ev m 145 (by omega)) h1P, h3,
        hfr _ (by omega) (by omega) (by omega) (by omega), Nat.mod_eq_of_lt hiP, if_neg hlt]
    have hrcm := hrcI m hfr
    have hm8 : m (VB + 8) = EL := by rw [hfr _ (by omega) (by omega) (by omega) (by omega)]; exact h8
    have hELP : EL + ρ1 < P := by omega
    have hdeval : (Ex.add (pcRd 8) (pcRd 7)).eval E m = EL + i := by
      refine pc_ev_add (by rw [ev m 8 (by omega), hm8, Nat.mod_eq_of_lt (by omega)])
        (by rw [ev m 7 (by omega), h3, Nat.mod_eq_of_lt hiP]) (by omega)
    have haeval : (Ex.add (pcRd 144) (pcRd 7)).eval E m = (ρ0 + i) % P := by
      show ((pcRd 144).eval E m + (pcRd 7).eval E m) % P = _
      rw [ev m 144 (by omega), ev m 7 (by omega), h3, hfr _ (by omega) (by omega) (by omega) (by omega),
        Nat.mod_eq_of_lt hiP]
    have hceval : (Ex.lt (.add (pcRd 144) (pcRd 7)) (pcRd 139)).eval E m =
        if (ρ0 + i) % P < vs then 1 else 0 := by
      rw [pc_ev_lt haeval (ev m 139 (by omega)) h1P, hfr _ (by omega) (by omega) (by omega) (by omega)]
    have hrest : ∀ c1 m1, (∀ x, (x < VB + 162 ∨ VB + 192 ≤ x) → x ≠ EL + i → m1 x = m x) →
        m1 (EL + i) = val i → c1 ≤ callK + 50 →
        WP G progs E (.seq (.ite (.lt (.m (.add (pcRd 8) (pcRd 7))) (pcD dN)) .skip
            (.store (scalE 9) (.c 0))) (pcInc 7)) m1
          (fun c2 m2 => I (i + 1) m2 (acc + ((Ex.lt (pcRd 7) (pcRd 145)).size + 1 + (c1 + c2) + 1))) := by
      intro c1 m1 hfr1 hval hc1
      have hm1_8 : m1 (VB + 8) = EL := by rw [hfr1 _ (by omega) (by omega), hm8]
      have hm1_7 : m1 (VB + 7) = i := by rw [hfr1 _ (by omega) (by omega), h3]
      have hm1_9 : m1 (VB + 9) = m (VB + 9) := hfr1 _ (by omega) (by omega)
      have hde1 : (Ex.add (pcRd 8) (pcRd 7)).eval E m1 = EL + i := by
        refine pc_ev_add (by rw [ev m1 8 (by omega), hm1_8, Nat.mod_eq_of_lt (by omega)])
          (by rw [ev m1 7 (by omega), hm1_7, Nat.mod_eq_of_lt hiP]) (by omega)
      have hvalP : val i < P := by
        simp only [val]; split_ifs
        · exact Nat.mod_lt _ hP0
        · exact hP0
      have hlt_eval : (Ex.lt (.m (.add (pcRd 8) (pcRd 7))) (pcD dN)).eval E m1 =
          if val i < n then 1 else 0 := by
        rw [pc_ev_lt (pc_ev_m hde1 (by rw [hval]; exact hvalP)) (hN m1) h1P, hval]
      have hfin : ∀ c3 m3, (∀ x, x ≠ VB + 9 → m3 x = m1 x) →
          m3 (VB + 9) = (if (∀ j < i + 1, val j < n) then 1 else 0) → c3 ≤ 50 →
          WP G progs E (pcInc 7) m3
            (fun c2 m2 => I (i + 1) m2 (acc + ((Ex.lt (pcRd 7) (pcRd 145)).size + 1 + (c1 + (c3 + c2)) + 1))) := by
        intro c3 m3 hfr3 hfl3 hc3
        have hm3_7 : m3 (VB + 7) = i := by rw [hfr3 _ (by omega), hm1_7]
        refine wp_store (by simp [Ex.depth, pcRd, scalE]) (by simp [Ex.depth, pcRd, scalE]) ?_
        rw [cell m3 7 (by omega), pc_ev_add (by rw [ev m3 7 (by omega), hm3_7, Nat.mod_eq_of_lt hiP])
          (pc_ev_c (by omega)) (by omega)]
        refine ⟨by omega, by simp, ?_, ?_, ?_, ?_⟩
        · intro x hx7 hx9 hx1 hx2
          rw [Function.update_of_ne hx7, hfr3 _ hx9, hfr1 _ (by omega) (by omega)]
          exact hfr _ hx7 hx9 hx1 hx2
        · intro j hj
          rw [Function.update_of_ne (by omega)]
          by_cases hji : j < i
          · rw [hfr3 _ (by omega), hfr1 _ (by omega) (by omega)]; exact hv j hji
          · have : j = i := by omega
            subst this; rw [hfr3 _ (by omega)]; exact hval
        · rw [Function.update_of_ne (by omega)]; exact hfl3
        · have hsz : (scalE 7).size + (Ex.add (pcRd 7) (.c 1)).size + 1 +
              (Ex.lt (pcRd 7) (pcRd 145)).size ≤ 60 := by decide
          have e : (callK + 200) * (i + 1) = (callK + 200) * i + (callK + 200) := by ring
          omega
      have hcs : (Ex.lt (.m (.add (pcRd 8) (pcRd 7))) (pcD dN)).size + 1 +
          ((scalE 9).size + (Ex.c 0).size + 1) ≤ 50 := by decide
      refine wp_seq ?_
      refine wp_ite (by simp [Ex.depth, pcRd, scalE, pcD]) (fun hb => ?_) (fun hb => ?_)
      · rw [hlt_eval] at hb
        have hvn : val i < n := by by_contra h'; rw [if_neg h'] at hb; exact hb rfl
        refine wp_skip ?_
        refine hfin _ m1 (fun x _ => rfl) ?_ (by omega)
        rw [hm1_9, hfl]
        congr 1
        refine propext ⟨fun h j hj => ?_, fun h j hj => h j (by omega)⟩
        by_cases hji : j < i
        · exact h j hji
        · have : j = i := by omega
          subst this; exact hvn
      · rw [hlt_eval] at hb
        have hvn : ¬ val i < n := by intro h'; rw [if_pos h'] at hb; exact one_ne_zero hb
        refine wp_store (by simp [Ex.depth, pcRd, scalE]) (by simp [Ex.depth]) ?_
        rw [cell m1 9 (by omega), pc_ev_c (by omega)]
        refine hfin _ _ (fun x hx => Function.update_of_ne hx _ _) ?_ (by omega)
        rw [Function.update_self, if_neg (fun h => hvn (h i (by omega)))]
    have hcs2 : (Ex.lt (.add (pcRd 144) (pcRd 7)) (pcRd 139)).size + 1 +
        ((Ex.add (pcRd 8) (pcRd 7)).size + (Ex.c 0).size + 1) ≤ 50 := by decide
    refine wp_seq ?_
    refine wp_ite (by simp [Ex.depth, pcRd, scalE]) (fun hb => ?_) (fun hb => ?_)
    · rw [hceval] at hb
      have hA : (ρ0 + i) % P < vs := by by_contra h'; rw [if_neg h'] at hb; exact hb rfl
      refine wp_vread hG (by decide) (by decide)
        hW (by rw [hcfg]; omega) hTW ?_ ?_ ?_ ?_ (by decide) ?_ ?_ ?_
      · dsimp only; rw [hcfg, hrcm]; exact ⟨hs1, hs2, hs3, hs4, by omega⟩
      · rw [hcfg, hdeval]; omega
      · rw [hcfg, hrcm, haeval]; omega
      · intro m'' hm''
        show ((pcRd 8).eval E m'' + (pcRd 7).eval E m'') % 2 ^ E.W =
          ((pcRd 8).eval E m + (pcRd 7).eval E m) % 2 ^ E.W
        rw [ev m'' 8 (by omega), ev m'' 7 (by omega), ev m 8 (by omega), ev m 7 (by omega),
          hm'' (VB + 8) (by rw [hcfg]; omega), hm'' (VB + 7) (by rw [hcfg]; omega)]
      · rw [hcfg, hrcm]; exact hgMb
      · rw [hcfg, hrcm]
        intro hap
        rw [hfr _ (by unfold Cfg.flag; omega) (by unfold Cfg.flag; omega) (by unfold Cfg.flag; omega)
          (by unfold Cfg.flag; omega)]
        exact hgfl _ hap
      intro c m' hfr' hrc' h34 hval hc'
      rw [hcfg] at hfr' hrc' h34
      rw [hdeval, haeval, hcfg, hrcm] at hval
      rw [hdeval] at hfr'
      have hVVe : VV E.W m g ((ρ0 + i) % P) = VV E.W mA g ((ρ0 + i) % P) :=
        pc_VV_congr E.W hW0 m mA g VB hcong (fun x hx => by
          rcases hx with hx | ⟨hx1, hx2⟩
          · exact hfr _ (by omega) (by omega) (by omega) (by omega)
          · exact hfr _ (by omega) (by omega) (by omega) (by omega)) _ (by omega)
      rw [hVVe] at hval
      have hcs3 : (Ex.lt (.add (pcRd 144) (pcRd 7)) (pcRd 139)).size + 2 ≤ 48 := by decide
      refine hrest _ m' ?_ ?_ (by simp only [callK] at hc' ⊢; omega)
      · intro x hx1 hx2
        by_cases hxc : x < VB + 128 ∨ VB + 128 + 64 ≤ x
        · exact hfr' x hxc hx2
        · have := h34 (x - (VB + 128)) (by omega)
          rw [show VB + 128 + (x - (VB + 128)) = x by omega] at this
          exact this
      · rw [hval]; simp only [val, if_pos hA]; rfl
    · rw [hceval] at hb
      have hA : ¬ (ρ0 + i) % P < vs := by intro h'; rw [if_pos h'] at hb; exact one_ne_zero hb
      refine wp_store (by simp [Ex.depth, pcRd, scalE]) (by simp [Ex.depth]) ?_
      rw [hdeval, pc_ev_c (by omega)]
      refine hrest _ _ (fun x _ hx => Function.update_of_ne hx _ _) ?_ (by simp only [callK]; omega)
      rw [Function.update_self]; simp only [val, if_neg hA]
  refine wp_mono (hloop 0 mA 0 ⟨by omega, h7, fun x _ _ _ _ => rfl,
    fun j hj => absurd hj (by omega), by simp [h9], by omega⟩) ?_
  rintro c m' ⟨hc, hfr, hv, hfl⟩
  exact ⟨by omega, hfr, hv, hfl⟩
end Copy
section RFacts
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
structure PcRF (E : RAMEnv) (D : M2 F) : Prop where
  F : PcF E D
  eScal : ∀ (m : ℕ → ℕ) (k : ℕ), k < 4096 → (scalE k).eval E m = E.det dVB + k
  eKap : ∀ m : ℕ → ℕ, pcKapE.eval E m = kapCR D.P.ell D.P.B
  eXL : ∀ m : ℕ → ℕ, pcXLE.eval E m = (lay E).XL
  ePw : ∀ m : ℕ → ℕ, pcPwE.eval E m = (tplAt E.det (kapCR D.P.ell D.P.B)).pw
  eN : ∀ m : ℕ → ℕ, (pcD dN).eval E m = D.P.n
  eT : ∀ m : ℕ → ℕ, (Ex.add (pcD dT) (.c 1)).eval E m = D.P.resid + 1
  edB : ∀ m : ℕ → ℕ, (Ex.mul (pcD dD) (pcD dB)).eval E m = D.P.d * D.P.B
  hXL : (lay E).XL = E.det dFree + D.P.d * D.P.ell + 7 * D.P.d + D.P.ell + 1
  hEL : (lay E).EL = (lay E).XL + D.P.d * D.P.B
  htop : (lay E).top = (lay E).EL + D.P.resid
  topcap : (lay E).top ≤ fpCap E D
  t4 : 4 * (D.P.resid + 2) ≤ 2 ^ E.W
  wcr4 : 4 * 2 ^ D.Wcr ≤ 2 ^ E.W
  nW : D.P.n ≤ 2 ^ D.Wcr
  hTW : E.det dTW % 2 ^ E.W = E.W
theorem pc_rfacts {progs : List Program} {E : RAMEnv} {D : M2 F} (hM : M2OK progs E D)
    (hR : Room2 E D) : PcRF E D := by
  have hF := pc_facts hM hR
  have hW8 := hF.W8
  have hcap := hF.cap
  have hbig := hF.big
  have hfree := hF.free
  have hwk := hF.work
  have h256 : (256 : ℕ) ≤ 2 ^ E.W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW8)
  have hWlt : E.W < 2 ^ E.W := Nat.lt_two_pow_self
  have hP : ∀ k, k < 256 → k < 2 ^ E.W := fun k hk => by omega
  have hXL : (lay E).XL = E.det dFree + D.P.d * D.P.ell + 7 * D.P.d + D.P.ell + 1 := by
    rw [pc_lay_XL, hM.hd, hM.hell]
  have hEL : (lay E).EL = (lay E).XL + D.P.d * D.P.B := by rw [pc_lay_EL, hM.hd, hM.hB]
  have htop : (lay E).top = (lay E).EL + D.P.resid := by rw [pc_lay_top, hM.ht]
  have htopcap : (lay E).top ≤ fpCap E D := by rw [htop, hEL, hXL]; omega
  have hdD : ∀ m : ℕ → ℕ, (pcD dD).eval E m = D.P.d := fun m => by
    rw [pc_ev_D (hP _ (by decide)) (by rw [hM.hd]; omega), hM.hd]
  have hdB : ∀ m : ℕ → ℕ, (pcD dB).eval E m = D.P.B := fun m => by
    rw [pc_ev_D (hP _ (by decide)) (by rw [hM.hB]; omega), hM.hB]
  have hdEll : ∀ m : ℕ → ℕ, (pcD dEll).eval E m = D.P.ell := fun m => by
    rw [pc_ev_D (hP _ (by decide)) (by rw [hM.hell]; omega), hM.hell]
  have hdFree : ∀ m : ℕ → ℕ, (pcD dFree).eval E m = E.det dFree := fun m => by
    rw [pc_ev_D (hP _ (by decide)) (by omega)]
  have hkap : ∀ m : ℕ → ℕ, pcKapE.eval E m = kapCR D.P.ell D.P.B := fun m => by
    unfold pcKapE kapCR
    rw [pc_ev_add (hdEll m) (pc_ev_add (hdB m) (pc_ev_c (hP 1 (by decide))) (by omega)) (by omega)]
    omega
  have hpool := hR.pool
  obtain ⟨Y, hY⟩ : ∃ Y, Y = (D.P.d + 2) * (D.P.ell + D.P.B + 2) *
      (D.P.n + D.P.resid + E.det dRSmax + 2) := ⟨_, rfl⟩
  have e20 : 2 ^ 20 * (D.P.d + 2) * (D.P.ell + D.P.B + 2) * (D.P.n + D.P.resid + E.det dRSmax + 2)
      = 2 ^ 20 * Y := by rw [hY]; ring
  rw [e20] at hpool
  have h1 : D.P.n + D.P.resid + E.det dRSmax + 2 ≤ Y := by
    rw [hY]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hwc := hR.Wcr_le
  have hwcr4 : 4 * 2 ^ D.Wcr ≤ 2 ^ E.W := by
    have : 2 ^ (D.Wcr + 2) ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hwc.1
    rw [pow_add] at this; omega
  have hRS := (hR.tpl_lt _ le_rfl)
  have hpwle : (tplAt E.det (kapCR D.P.ell D.P.B)).pw < 2 ^ E.W := by
    rw [hM.tplR.2.1]; have := hR.pwR_le; omega
  have htb := hR.tplBase
  refine ⟨hF, fun m k hk => ?_, hkap, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_,
    fun m => ?_, hXL, hEL, htop, htopcap, by omega, hwcr4, hwc.2.2, ?_⟩
  · exact pc_ev_add (a := pcD dVB) (pc_ev_D (hP _ (by decide)) (by omega)) (pc_ev_c (by omega))
      (by omega)
  · unfold pcXLE
    rw [hXL]
    have a1 : (Ex.mul (pcD dD) (pcD dEll)).eval E m = D.P.d * D.P.ell :=
      pc_ev_mul (hdD m) (hdEll m) (by omega)
    have a2 : (Ex.add (pcD dFree) (.mul (pcD dD) (pcD dEll))).eval E m =
        E.det dFree + D.P.d * D.P.ell := pc_ev_add (hdFree m) a1 (by omega)
    have a3 : (Ex.mul (.c 7) (pcD dD)).eval E m = 7 * D.P.d :=
      pc_ev_mul (pc_ev_c (hP 7 (by decide))) (hdD m) (by omega)
    have a4 := pc_ev_add a2 a3 (by omega)
    have a5 : (Ex.add (pcD dEll) (.c 1)).eval E m = D.P.ell + 1 :=
      pc_ev_add (hdEll m) (pc_ev_c (hP 1 (by decide))) (by omega)
    rw [pc_ev_add a4 a5 (by omega)]
    ring
  · unfold pcPwE
    have e1 : (Ex.add (pcD dTpl) (.add (.mul (.c 16) pcKapE) (.c tPw))).eval E m =
        E.det dTpl + 16 * kapCR D.P.ell D.P.B + tPw := by
      have b0 : (pcD dTpl).eval E m = E.det dTpl :=
        pc_ev_D (hP _ (by decide)) (by simp only [kapCR] at htb; omega)
      have b1 : (Ex.mul (.c 16) pcKapE).eval E m = 16 * kapCR D.P.ell D.P.B :=
        pc_ev_mul (pc_ev_c (hP 16 (by decide))) (hkap m) (by simp only [kapCR] at htb ⊢; omega)
      have b2 : (Ex.add (.mul (.c 16) pcKapE) (.c tPw)).eval E m = 16 * kapCR D.P.ell D.P.B + tPw :=
        pc_ev_add b1 (pc_ev_c (hP tPw (by decide))) (by simp only [kapCR, tPw] at htb ⊢; omega)
      rw [pc_ev_add b0 b2 (by simp only [kapCR, tPw] at htb ⊢; omega)]
      ring
    rw [pc_ev_det e1 (by exact hpwle)]
    rfl
  · rw [pc_ev_D (hP _ (by decide)) (by rw [hM.hn]; omega), hM.hn]
  · rw [pc_ev_add (pc_ev_D (hP _ (by decide)) (by rw [hM.ht]; omega)) (pc_ev_c (hP 1 (by decide)))
      (by rw [hM.ht]; omega), hM.ht]
  · exact pc_ev_mul (hdD m) (hdB m) (by
      have : D.P.d * D.P.B ≤ fpCap E D := by omega
      omega)
  · rw [hM.hTW]; exact Nat.mod_eq_of_lt hWlt
end RFacts
section TogLoop
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
end TogLoop
end LinearSetReconciliation327.Main.Z
end


