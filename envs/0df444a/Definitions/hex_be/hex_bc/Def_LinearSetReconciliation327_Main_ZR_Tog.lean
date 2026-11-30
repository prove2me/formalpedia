-- Prove2me | Definitions.hex_be.hex_bc.Def_LinearSetReconciliation327_Main_ZR_Tog
-- name    : LinearSetReconciliation327_Main_ZR_Tog
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:32:25.684076+00:00
-- url     : https://prove2.me/theorems/bebc3c8a-2505-5a69-b15f-0db76d4f5d69
-- title:
--   Theorem 6.5 library chunk Tog
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_8b.hex_2f.Def_LinearSetReconciliation327_Main_ZR_Calls2

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
theorem tg_bits_sum_lt (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w : ℕ) :
    ∑ k ∈ range w, f k * 2 ^ k < 2 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [sum_range_succ, pow_succ]
    have := hf w
    have : f w * 2 ^ w ≤ 2 ^ w := by nlinarith [Nat.one_le_two_pow (n := w)]
    omega
theorem tg_bits_sum_bit (f : ℕ → ℕ) (hf : ∀ k, f k ≤ 1) (w k : ℕ) (hk : k < w) :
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
        Nat.div_eq_of_lt (tg_bits_sum_lt f hf k), Nat.zero_add]
      have := hf k; omega
theorem tg_zmod2_cases (u : ZMod 2) : u = 0 ∨ u = 1 := by
  fin_cases u
  · exact Or.inl rfl
  · exact Or.inr rfl
theorem tg_zmod2_val_le (u : ZMod 2) : u.val ≤ 1 := by
  rcases tg_zmod2_cases u with h | h <;> subst h <;> decide
def tgBit (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) : ℕ :=
  if h : a * W + k < M then (y ⟨a * W + k, h⟩).val else 0
theorem tgBit_le (W : ℕ) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) : tgBit W y a k ≤ 1 := by
  unfold tgBit; split_ifs
  · exact tg_zmod2_val_le _
  · omega
theorem tg_packMem_eq (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a = ∑ k ∈ range W, tgBit W y a k * 2 ^ k := by
  have hg : ∀ k ∈ range W, tgBit W y a k * 2 ^ k =
      (if h : a * W + k < M then (if y ⟨a * W + k, h⟩ = 1 then 2 ^ k else 0) else 0) := by
    intro k _
    unfold tgBit
    split_ifs with h1 h2
    · rw [h2, show ZMod.val (1 : ZMod 2) = 1 from rfl, one_mul]
    · rcases tg_zmod2_cases (y ⟨a * W + k, h1⟩) with h3 | h3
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
theorem tg_packMem_lt (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ) :
    packMem W y a < 2 ^ W := by
  rw [tg_packMem_eq W hW]; exact tg_bits_sum_lt _ (tgBit_le W y a) W
theorem tg_packMem_bit (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a k : ℕ) (hk : k < W) :
    packMem W y a / 2 ^ k % 2 = tgBit W y a k := by
  rw [tg_packMem_eq W hW]; exact tg_bits_sum_bit _ (tgBit_le W y a) W k hk
theorem tg_packMem_zero (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (a : ℕ)
    (ha : wordsOf W M ≤ a) : packMem W y a = 0 := by
  unfold packMem
  apply Finset.sum_eq_zero
  intro p _
  have : p.val / W < wordsOf W M := by
    unfold wordsOf
    have h1 : p.val / W + 1 ≤ (M + W - 1) / W := by
      rw [Nat.le_div_iff_mul_le hW, Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self p.val W
      have := p.isLt
      omega
    omega
  rw [if_neg]; omega
theorem tg_packMem_flip (W : ℕ) (hW : 0 < W) {M : ℕ} (y : Fin M → ZMod 2) (i : Fin M) (a : ℕ) :
    packMem W (y + Pi.single i 1) a =
      if a = i.val / W then packMem W y a ^^^ 2 ^ (i.val % W) else packMem W y a := by
  split_ifs with ha
  · apply Nat.eq_of_testBit_eq
    intro k
    by_cases hk : k < W
    · rw [Nat.testBit_xor, Nat.testBit_eq_decide_div_mod_eq,
        Nat.testBit_eq_decide_div_mod_eq (x := packMem W y a), tg_packMem_bit W hW _ _ _ hk,
        tg_packMem_bit W hW _ _ _ hk, Nat.testBit_two_pow]
      have e1 := Nat.div_add_mod i.val W
      have hiW := Nat.mod_lt i.val hW
      unfold tgBit
      by_cases hik : i.val % W = k
      · have hlt : a * W + k < M := by have := i.isLt; rw [ha, mul_comm]; omega
        have hpe : (⟨a * W + k, hlt⟩ : Fin M) = i := Fin.ext (by simp only; rw [ha, mul_comm]; omega)
        rw [dif_pos hlt, dif_pos hlt, hpe]
        simp only [Pi.add_apply, Pi.single_eq_same, hik, decide_true]
        rcases tg_zmod2_cases (y i) with h | h <;> rw [h] <;> decide
      · by_cases hlt : a * W + k < M
        · have hpe : (⟨a * W + k, hlt⟩ : Fin M) ≠ i := by
            intro he; apply hik; rw [← he]; simp only
            rw [show a * W + k = k + a * W by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
          rw [dif_pos hlt, dif_pos hlt]
          simp [hpe, hik]
        · rw [dif_neg hlt, dif_neg hlt]; simp [hik]
    · push Not at hk
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tg_packMem_lt W hW _ a)
          (Nat.pow_le_pow_right (by norm_num) hk)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le
          (Nat.xor_lt_two_pow (tg_packMem_lt W hW _ a) (Nat.pow_lt_pow_right (by norm_num)
            (Nat.mod_lt _ hW))) (Nat.pow_le_pow_right (by norm_num) hk))]
  · unfold packMem
    apply Finset.sum_congr rfl
    intro p _
    by_cases hp : p = i
    · subst hp
      have : ¬ (p.val / W = a) := fun h => ha h.symm
      simp [this]
    · simp [hp]
def tgDt (a : ℕ) : Ex := .det (.c a)
def tgCell (o : ℕ) : Ex := .add (tgDt dVB) (.c o)
def tgRd (o : ℕ) : Ex := .m (tgCell o)
theorem tg_pow_big {E : RAMEnv} (h : 8 ≤ E.W) : 256 ≤ 2 ^ E.W :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)
theorem ev_dt {E : RAMEnv} {m : ℕ → ℕ} {a : ℕ} (ha : a < 2 ^ E.W) :
    (tgDt a).eval E m = E.det a % 2 ^ E.W := by
  simp only [tgDt, Ex.eval, Nat.mod_eq_of_lt ha]
theorem ev_cell {E : RAMEnv} {m : ℕ → ℕ} {o : ℕ} (h8 : 8 ≤ E.W) (ho : vbOf E + o < 2 ^ E.W) :
    (tgCell o).eval E m = vbOf E + o := by
  have := tg_pow_big h8
  show ((tgDt dVB).eval E m + o % 2 ^ E.W) % 2 ^ E.W = _
  rw [ev_dt (by simp only [dVB]; omega), Nat.mod_eq_of_lt (show o < 2 ^ E.W by omega)]
  exact Nat.mod_eq_of_lt ho
theorem ev_rd {E : RAMEnv} {m : ℕ → ℕ} {o : ℕ} (h8 : 8 ≤ E.W) (ho : vbOf E + o < 2 ^ E.W) :
    (tgRd o).eval E m = m (vbOf E + o) % 2 ^ E.W := by
  show m ((tgCell o).eval E m) % 2 ^ E.W = _
  rw [ev_cell h8 ho]
def tog0St : St :=
  .store (.div (tgRd 0) (tgDt dTW))
    (.bxor (.m (.div (tgRd 0) (tgDt dTW))) (.shl (.c 1) (.mod (tgRd 0) (tgDt dTW))))
theorem tog0_ok (G : EmuGen) (progs : List Program) : Tog0Spec G progs tog0St := by
  refine ⟨100, ?_⟩
  intro E n h y i
  have hW8 := h.W_ge
  have hbig := tg_pow_big hW8
  have hWpos : 0 < E.W := by omega
  have hWlt : E.W < 2 ^ E.W := Nat.lt_two_pow_self
  have hn := h.payload
  have hwk := h.work
  have hpl := h.pool
  have hvb : vbOf E = E.det dVB := Nat.mod_eq_of_lt (by omega)
  have hvb' : E.det dVB % 2 ^ E.W = E.det dVB := hvb
  have hi : i.val < 2 ^ E.W := by have := i.isLt; omega
  have hm0 : togStart E y i.val (vbOf E) = i.val := by
    simp [togStart, vbOf]
  have hrd : (tgRd 0).eval E (togStart E y i.val) = i.val := by
    rw [ev_rd hW8 (by omega), add_zero, hm0, Nat.mod_eq_of_lt hi]
  have hdt : (tgDt dTW).eval E (togStart E y i.val) = E.W := by
    rw [ev_dt (by simp only [dTW]; omega), h.hTW, Nat.mod_eq_of_lt hWlt]
  have hiW : i.val / E.W < 2 ^ E.W := lt_of_le_of_lt (Nat.div_le_self _ _) hi
  have hA : (Ex.div (tgRd 0) (tgDt dTW)).eval E (togStart E y i.val) = i.val / E.W := by
    show ((tgRd 0).eval E _ / (tgDt dTW).eval E _) % 2 ^ E.W = _
    rw [hrd, hdt, Nat.mod_eq_of_lt hiW]
  have hwd : i.val / E.W < wordsOf E.W n := by
    unfold wordsOf
    have h1 : i.val / E.W + 1 ≤ (n + E.W - 1) / E.W := by
      rw [Nat.le_div_iff_mul_le hWpos, Nat.add_mul, Nat.one_mul]
      have := Nat.div_mul_le_self i.val E.W
      have := i.isLt
      omega
    omega
  have hpk : ∀ a < wordsOf E.W n, togStart E y i.val a = packMem E.W y a := by
    intro a ha
    simp only [togStart]
    rw [Function.update_of_ne (by omega)]
  have hmod : i.val % E.W < E.W := Nat.mod_lt _ hWpos
  have hpow : 2 ^ (i.val % E.W) < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) hmod
  have hV : (Ex.bxor (.m (.div (tgRd 0) (tgDt dTW))) (.shl (.c 1) (.mod (tgRd 0) (tgDt dTW)))).eval
      E (togStart E y i.val) = packMem E.W y (i.val / E.W) ^^^ 2 ^ (i.val % E.W) := by
    show ((togStart E y i.val ((Ex.div (tgRd 0) (tgDt dTW)).eval E _) % 2 ^ E.W) ^^^
      ((1 % 2 ^ E.W * 2 ^ (((tgRd 0).eval E _ % (tgDt dTW).eval E _) % 2 ^ E.W)) % 2 ^ E.W))
      % 2 ^ E.W = _
    rw [hA, hrd, hdt, hpk _ hwd, Nat.mod_eq_of_lt (tg_packMem_lt E.W hWpos y _),
      Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show i.val % E.W < 2 ^ E.W by omega),
      one_mul, Nat.mod_eq_of_lt hpow,
      Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (tg_packMem_lt E.W hWpos y _) hpow)]
  apply wp_store (by decide) (by decide)
  refine ⟨by decide, ?_⟩
  intro addr haddr
  rw [hA, hV, tg_packMem_flip E.W hWpos y i addr, Function.update_apply]
  by_cases h1 : addr = i.val / E.W
  · rw [if_pos h1, if_pos h1, h1]
  · rw [if_neg h1, if_neg h1]; exact hpk addr haddr
theorem tg_cast {N Mb' Mb : ℕ} (h : Mb' = Mb) (Hc : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin Mb → ZMod 2)) :
    ∃ H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin Mb' → ZMod 2),
      (∀ (P : Program) (Ec : RAMEnv) (T : ℝ), TogglesWithin P Ec Hc T → TogglesWithin P Ec H T) ∧
      (∀ (x : Fin N → ZMod 2) (bo M : ℕ),
        (embedBlock bo (H x) : Fin M → ZMod 2) = embedBlock bo (Hc x)) := by
  subst h; exact ⟨Hc, fun _ _ _ h => h, fun _ _ _ => rfl⟩
theorem wp_togCall' {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : EmuOK G)
    {κ row : Ex} {k : ℕ} (hκ : κ.depth ≤ 8) (hrow : row.depth ≤ 8)
    {M : ℕ} {m : ℕ → ℕ} (hctx : CallCtx E M m) (y : Fin M → ZMod 2)
    (hy : ∀ a < wordsOf E.W M, m a = packMem E.W y a)
    {κv : ℕ} (hκv : κ.eval E m = κv)
    (hsz : κ.size + row.size ≤ 500) (hκa : E.det dTpl + 16 * κv + 16 ≤ 2 ^ E.W)
    (hκI : CfgIndep E κ m)
    (htpl : TplOK E M m (tplAt E.det κv))
    (Ec : RAMEnv) (hag : TplAgree E Ec (tplAt E.det κv))
    (hEcW : Ec.W = (tplAt E.det κv).Wc)
    {N Mb : ℕ} (hMb : (tplAt E.det κv).Mb = Mb)
    (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin Mb → ZMod 2))
    (htog : TogglesWithin (progs.getD k []) Ec H ((tplAt E.det κv).fuelUp : ℝ))
    (j : Fin N) (hj : row.eval E m = j.val) (hjW : j.val ≤ 2 ^ (tplAt E.det κv).Wc)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', (∀ a < wordsOf E.W M,
        m' a = packMem E.W (y + embedBlock (tplAt E.det κv).bo (H (Pi.single j 1))) a) →
      m' (fpCell E) = m (fpCell E) + (tplAt E.det κv).RS →
      Fresh m' (m (fpCell E) + (tplAt E.det κv).RS) →
      (∀ x, wordsOf E.W M ≤ x → x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) →
        x ≠ fpCell E → m' x = m x) →
      c ≤ callK * ((tplAt E.det κv).fuelUp + 1) → Q c m') :
    WP G progs E (togCall κ row k) m Q := by
  subst hκv
  obtain ⟨H', hT, hEm⟩ := tg_cast hMb H
  refine wp_togCall hG hκ hrow hctx y hy htpl Ec hag hEcW H' (hT _ _ _ htog) j hj hjW hκI hsz hκa ?_
  intro c m' h1 h2 h3 h4 h5
  refine hQ c m' ?_ h2 h3 h4 h5
  intro a ha; rw [h1 a ha, hEm]
theorem tg_embed_zero {R : ℕ} (v : Fin R → ZMod 2) : (embedBlock 0 v : Fin R → ZMod 2) = v := by
  funext p
  unfold embedBlock
  rw [dif_pos ⟨Nat.zero_le _, by have := p.isLt; omega⟩]
  congr 1
noncomputable def tog1St : St :=
  .seq (.store (tgCell 2) (tgDt dFree)) (togCall (.c 0) (tgRd 0) kCup)
theorem tog1_ok (G : EmuGen) (progs : List Program) : Tog1Spec G progs tog1St := by
  refine ⟨callK + 100, ?_⟩
  intro E D hG hok hroom y i
  have hL : LenOK G := hG.1
  have hW8 := hroom.W_ge
  have hbig := tg_pow_big hW8
  have hWpos : 0 < E.W := by omega
  have hn := hroom.payload
  have hwk := hroom.work
  have hpl := hroom.pool
  have htl := hroom.tpl_lt
  have hwc := hroom.Wcr_le
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := hok.tpl
  have hvb : vbOf E = E.det dVB := Nat.mod_eq_of_lt (by omega)
  have hvb' : E.det dVB % 2 ^ E.W = E.det dVB := hvb
  have hfree : E.det dFree % 2 ^ E.W = E.det dFree := Nat.mod_eq_of_lt (by omega)
  have hi : i.val < 2 ^ E.W := by
    have := i.isLt
    have : D.n ≤ 2 ^ D.Wcr := hwc.2.2
    have : 2 ^ D.Wcr < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
  have hcfg : cfgOf E = vbOf E + 128 := by
    unfold cfgOf; rw [hok.hcfg, hvb, Nat.mod_eq_of_lt (by omega)]
  refine wp_seq ?_
  apply wp_store (by decide) (by decide)
  rw [ev_cell hW8 (by omega), ev_dt (by simp only [dFree]; omega), hfree]
  obtain ⟨m1, hm1⟩ : ∃ m1, m1 = Function.update (togStart E y i.val) (vbOf E + 2) (E.det dFree) :=
    ⟨_, rfl⟩
  rw [← hm1]
  have hm1fp : m1 (fpCell E) = E.det dFree := by rw [hm1, fpCell, Function.update_self]
  have hpk : ∀ a < wordsOf E.W D.R, m1 a = packMem E.W y a := by
    intro a ha
    simp only [hm1, togStart]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hfresh : Fresh m1 (E.det dFree) := by
    intro x hx
    simp only [hm1, togStart]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact tg_packMem_zero E.W hWpos y x (by omega)
  have hctx : CallCtx E D.R m1 :=
    ⟨hW8, hcfg, by omega, by rw [hm1fp]; omega, by rw [hm1fp]; exact hfresh, hn.2,
      by rw [hok.hTW]; exact Nat.mod_eq_of_lt Nat.lt_two_pow_self⟩
  have hrow : (tgRd 0).eval E m1 = i.val := by
    rw [ev_rd hW8 (by omega), add_zero]
    simp only [hm1, togStart]
    rw [Function.update_of_ne (by omega), hvb, hvb', Function.update_self, Nat.mod_eq_of_lt hi]
  have hκ : (Ex.c 0).eval E m1 = 0 := by simp [Ex.eval]
  have htpl : TplOK E D.R m1 (tplAt E.det 0) := by
    exact ⟨by rw [t1]; exact hwc.2.1, by rw [t1]; exact hwc.1, by rw [t5, t1], htl.2.2.2.2.2.1,
      by rw [hm1fp]; omega, ⟨htl.1, htl.2.1⟩, htl.2.2.1, htl.2.2.2.1, htl.2.2.2.2.1,
      htl.2.2.2.2.2.2, by rw [t2, t1, t4], by rw [t3, t4]; omega⟩
  refine wp_togCall' hG (by decide) (by decide) hctx y hpk hκ (by decide)
    (by have := hroom.tplBase; omega) (fun _ _ => rfl) htpl D.Ecr t6 (by rw [t7, t1]) t4
    D.Hcr hok.tog i hrow (by rw [t1]; have := i.isLt; have := hwc.2.2; omega) ?_
  intro c m' h1 _ _ _ h5
  refine ⟨?_, ?_⟩
  · have : (tgCell 2).size + (tgDt dFree).size + 1 ≤ 100 := by decide
    simp only [callK] at h5 ⊢
    omega
  · intro a ha
    rw [h1 a ha, t3, tg_embed_zero]
theorem tg_loop {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : LenOK G) {c : Ex} {s : St}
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
theorem tg_boOf_succ {L : ℕ} (Ms : Fin L → ℕ) (s : ℕ) (h : s < L) :
    boOf Ms (s + 1) = boOf Ms s + Ms ⟨s, h⟩ := by
  unfold boOf
  rw [show Ms ⟨s, h⟩ = ∑ t : Fin L, if (⟨s, h⟩ : Fin L) = t then Ms t else 0 by
    rw [Finset.sum_ite_eq]; simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  have e : (⟨s, h⟩ : Fin L) = t ↔ t.val = s := by rw [Fin.ext_iff]; exact eq_comm
  by_cases h1 : t.val < s
  · have : t.val ≠ s := by omega
    simp [h1, Nat.lt_succ_of_lt h1, e, this]
  · by_cases h2 : t.val = s
    · simp [h2, e]
    · have : ¬ t.val < s + 1 := by omega
      simp [h1, this, e, h2]
theorem tg_boOf_mono {L : ℕ} (Ms : Fin L → ℕ) {s s' : ℕ} (h : s ≤ s') : boOf Ms s ≤ boOf Ms s' :=
  Finset.sum_le_sum (fun t _ => by split_ifs <;> omega)
theorem tg_encF_lt {F : Type} [Field F] [Algebra (ZMod 2) F] {w : ℕ}
    (b : Module.Basis (Fin w) (ZMod 2) F) (z : F) : encF b z < 2 ^ w := by
  unfold encF
  have e : ∑ k : Fin w, (b.repr z k).val * 2 ^ (k : ℕ) =
      ∑ k ∈ range w, (if h : k < w then (b.repr z ⟨k, h⟩).val else 0) * 2 ^ k := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro k _
    rw [dif_pos k.isLt]
  rw [e]
  refine tg_bits_sum_lt _ (fun k => ?_) w
  split_ifs
  · exact tg_zmod2_val_le _
  · omega
theorem tg_div_lt_N (P : TopParams) (p : ℕ) (hp : p < P.n) (hd : 1 ≤ P.d) : p / P.d < P.N := by
  unfold TopParams.N
  rw [Nat.lt_ceil, lt_div_iff₀ (Nat.cast_pos.mpr (by omega))]
  have h1 := Nat.div_mul_le_self p P.d
  exact_mod_cast (show p / P.d * P.d < P.n by omega)
theorem tg_pool_aux (F0 d e B n t R W : ℕ)
    (h : F0 + 2 ^ 20 * (d + 2) * (e + B + 2) * (n + t + R + 2) < W) :
    F0 + (d + 2) * (e + B + 2) < W ∧ F0 + (e + 1) * R + 64 < W := by
  obtain ⟨X, hX⟩ : ∃ X, X = (d + 2) * (e + B + 2) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = X * (n + t + R + 2) := ⟨_, rfl⟩
  have e1 : 2 ^ 20 * (d + 2) * (e + B + 2) * (n + t + R + 2) = 2 ^ 20 * Z := by
    rw [hZ, hX]; ring
  rw [e1] at h
  have h2 : X ≤ Z := by rw [hZ]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h3 : (e + 2) * (R + 2) ≤ Z := by
    rw [hZ]
    refine Nat.mul_le_mul ?_ (by omega)
    rw [hX]
    calc e + 2 ≤ e + B + 2 := by omega
      _ ≤ (d + 2) * (e + B + 2) := Nat.le_mul_of_pos_left _ (by omega)
  have h4 : (e + 1) * R + 2 ≤ (e + 2) * (R + 2) := by nlinarith
  constructor <;> omega
section M2math
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
noncomputable def tgJ (D : M2 F) (i : Fin D.P.n) : ℕ := (D.lr.1 i).val % D.P.d
noncomputable def tgV (D : M2 F) (i : Fin D.P.n) : ℕ := (D.lr.1 i).val / D.P.d
noncomputable def tgVec (D : M2 F) (i : Fin D.P.n) (s : ℕ) : Fin D.P.d → ZMod 2 :=
  if hj : tgJ D i < D.P.d then
    (if D.unitBit (tgJ D i) (tgV D i) (s / D.P.w) (s % D.P.w) = 1 then Pi.single ⟨tgJ D i, hj⟩ 1
      else 0)
  else 0
noncomputable def tgTerm (D : M2 F) (i : Fin D.P.n) (s : ℕ) : Fin D.Mtot → ZMod 2 :=
  if h : s < D.P.ell then embedBlock (boOf D.Ms s) (D.Hs ⟨s, h⟩ (tgVec D i s)) else 0
noncomputable def tgAcc (D : M2 F) (i : Fin D.P.n) (S : ℕ) : Fin D.Mtot → ZMod 2 :=
  ∑ s ∈ range S, tgTerm D i s
theorem tg_togDelta (D : M2 F) (i : Fin D.P.n) :
    D.togDelta i = tgAcc D i D.P.ell + embedBlock D.boCR (D.Hcr (Pi.single i 1)) := by
  funext p
  simp only [M2.togDelta, tgAcc, Pi.add_apply, Finset.sum_apply, tgTerm]
  congr 1
  · rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro s _
    rw [dif_pos s.isLt]
    rfl
  · unfold embedBlock
    by_cases h : D.boCR ≤ p.val
    · rw [dif_pos h, dif_pos ⟨h, by have := p.isLt; have h2 : D.Mtot = D.boCR + D.R := rfl; omega⟩]
    · rw [dif_neg h, dif_neg (fun h' => h h'.1)]
noncomputable def tgU (D : M2 F) (i : Fin D.P.n) (a : ℕ) : ℕ :=
  if h : tgJ D i < D.P.d ∧ a < D.P.B then
    encF D.b (((D.lr.2 ⟨tgJ D i, h.1⟩ ⟨a, h.2⟩ : Fˣ) : F) * D.ι (tgV D i) ^ (2 * a + 1))
  else 0
theorem tg_unitBit (D : M2 F) (i : Fin D.P.n) (a k : ℕ) :
    D.unitBit (tgJ D i) (tgV D i) a k = ((tgU D i a / 2 ^ k % 2 : ℕ) : ZMod 2) := by
  unfold M2.unitBit tgU
  split_ifs <;> simp
theorem tgU_lt (D : M2 F) (i : Fin D.P.n) (a : ℕ) : tgU D i a < 2 ^ D.P.w := by
  unfold tgU; split_ifs
  · exact tg_encF_lt _ _
  · exact Nat.two_pow_pos _
theorem tg_acc_succ (D : M2 F) (i : Fin D.P.n) (S : ℕ) :
    tgAcc D i (S + 1) = tgAcc D i S + tgTerm D i S := by
  unfold tgAcc; rw [Finset.sum_range_succ]
theorem tg_term_on (D : M2 F) (i : Fin D.P.n) (a k : ℕ) (hd : tgJ D i < D.P.d)
    (hk : k < D.P.w) (hs : a * D.P.w + k < D.P.ell) (hb : tgU D i a / 2 ^ k % 2 ≠ 0) :
    tgTerm D i (a * D.P.w + k) =
      embedBlock (boOf D.Ms (a * D.P.w + k)) (D.Hs ⟨a * D.P.w + k, hs⟩ (Pi.single ⟨tgJ D i, hd⟩ 1)) := by
  have hw : 0 < D.P.w := by omega
  have h1 : (a * D.P.w + k) / D.P.w = a := by
    rw [show a * D.P.w + k = k + a * D.P.w by ring, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (a * D.P.w + k) % D.P.w = k := by
    rw [show a * D.P.w + k = k + a * D.P.w by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  have hb1 : tgU D i a / 2 ^ k % 2 = 1 := by omega
  unfold tgTerm tgVec
  rw [dif_pos hs, dif_pos hd, h1, h2, tg_unitBit, hb1]
  simp
theorem tg_term_off (D : M2 F) (i : Fin D.P.n) (a k : ℕ) (hk : k < D.P.w)
    (hb : tgU D i a / 2 ^ k % 2 = 0) : tgTerm D i (a * D.P.w + k) = 0 := by
  have hw : 0 < D.P.w := by omega
  have h1 : (a * D.P.w + k) / D.P.w = a := by
    rw [show a * D.P.w + k = k + a * D.P.w by ring, Nat.add_mul_div_right _ _ hw,
      Nat.div_eq_of_lt hk, Nat.zero_add]
  have h2 : (a * D.P.w + k) % D.P.w = k := by
    rw [show a * D.P.w + k = k + a * D.P.w by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  unfold tgTerm tgVec
  split_ifs with hs hd hu
  · rw [h1, h2, tg_unitBit, hb] at hu; simp at hu
  · funext p; simp [embedBlock]
  · funext p; simp [embedBlock]
  · rfl
end M2math
def tgKap : Ex := .add (.mul (tgRd 5) (tgDt dW)) (tgRd 7)
def tgBitEx : Ex := .band (.shr (tgRd 6) (tgRd 7)) (.c 1)
noncomputable def tgBodyK : St :=
  .seq (.ite tgBitEx (togCall tgKap (tgRd 3) kHup) .skip) (.store (tgCell 7) (.add (tgRd 7) (.c 1)))
def tgMulAddr : Ex :=
  .add (tgDt dMul) (.shl (.add (.coeff (.c 0) (.add (.mul (tgRd 3) (tgDt dB)) (tgRd 5))) (.c 1))
    (tgDt dW))
def tgPowAddr : Ex := .add (.add (tgDt dPow) (.mul (tgRd 4) (tgDt dB))) (tgRd 5)
def tgUEx : Ex := .det (.add tgMulAddr (.det tgPowAddr))
noncomputable def tgBodyA : St :=
  .seq (.store (tgCell 6) tgUEx) (.seq (.store (tgCell 7) (.c 0))
    (.seq (.loop (.lt (tgRd 7) (tgDt dW)) tgBodyK) (.store (tgCell 5) (.add (tgRd 5) (.c 1)))))
def tgPermEx : Ex := .perm (.c 0) (tgRd 0)
def tgKapCR : Ex := .add (tgDt dEll) (.add (tgDt dB) (.c 1))
noncomputable def tog2St : St :=
  .seq (.store (tgCell 2) (tgDt dFree))
  (.seq (.store (tgCell 3) (.mod tgPermEx (tgDt dD)))
  (.seq (.store (tgCell 4) (.div tgPermEx (tgDt dD)))
  (.seq (.store (tgCell 5) (.c 0))
  (.seq (.loop (.lt (tgRd 5) (tgDt dB)) tgBodyA)
    (togCall tgKapCR (tgRd 0) kCup)))))
section M2prog
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
structure TgFacts (E : RAMEnv) (D : M2 F) : Prop where
  W8 : 8 ≤ E.W
  vb : vbOf E = E.det dVB
  vbW : wordsOf E.W D.Mtot + 2 ≤ vbOf E
  work : vbOf E + 4096 ≤ E.det dFree
  room : E.det dFree + (D.P.ell + 1) * E.det dRSmax + 64 < 2 ^ E.W
  big : E.det dFree + (D.P.d + 2) * (D.P.ell + D.P.B + 2) < 2 ^ E.W
  cfg : cfgOf E = vbOf E + 128
  n_lt : D.P.n < 2 ^ E.W
  Mtot : D.Mtot + E.W ≤ 2 ^ E.W
theorem tg_facts {progs : List Program} {E : RAMEnv} {D : M2 F} (hok : M2OK progs E D)
    (hroom : Room2 E D) : TgFacts E D := by
  obtain ⟨hb1, hb2⟩ := tg_pool_aux _ _ _ _ _ _ _ _ hroom.pool
  have hwk := hroom.work
  have hpay := hroom.payload
  have h3 : D.P.ell + D.P.B + 2 ≤ (D.P.d + 2) * (D.P.ell + D.P.B + 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hvb : vbOf E = E.det dVB := Nat.mod_eq_of_lt (by omega)
  have hwc := hroom.Wcr_le
  refine ⟨hroom.W_ge, hvb, by omega, by omega, hb2, hb1, ?_, ?_, hpay.2⟩
  · unfold cfgOf; rw [hok.hcfg, hvb, Nat.mod_eq_of_lt (by omega)]
  · have : 2 ^ D.Wcr < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) (by omega)
    omega
def TgInv (E : RAMEnv) (D : M2 F) (y : Fin D.Mtot → ZMod 2) (i : Fin D.P.n) (m : ℕ → ℕ)
    (S : ℕ) : Prop :=
  (∀ x < wordsOf E.W D.Mtot, m x = packMem E.W (y + tgAcc D i S) x) ∧ m (vbOf E) = i.val ∧
    m (vbOf E + 3) = tgJ D i ∧ m (vbOf E + 4) = tgV D i ∧ E.det dFree ≤ m (fpCell E) ∧
    m (fpCell E) ≤ E.det dFree + S * E.det dRSmax ∧ Fresh m (m (fpCell E))
theorem tg_inv_upd {E : RAMEnv} {D : M2 F} {y : Fin D.Mtot → ZMod 2} {i : Fin D.P.n}
    {m : ℕ → ℕ} {S o v : ℕ} (hf : TgFacts E D) (hI : TgInv E D y i m S) (ho : 5 ≤ o)
    (ho' : o < 128) : TgInv E D y i (Function.update m (vbOf E + o) v) S := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hI
  have hw := hf.vbW
  have hk := hf.work
  have hfp : fpCell E = vbOf E + 2 := rfl
  have hne : fpCell E ≠ vbOf E + o := by omega
  refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h1 x hx
  · rw [Function.update_of_ne (by omega)]; exact h2
  · rw [Function.update_of_ne (by omega)]; exact h3
  · rw [Function.update_of_ne (by omega)]; exact h4
  · rw [Function.update_of_ne hne]; exact h5
  · rw [Function.update_of_ne hne]; exact h6
  · rw [Function.update_of_ne hne]
    intro x hx
    rw [Function.update_of_ne (by omega)]; exact h7 x hx
structure TgFacts2 (E : RAMEnv) (D : M2 F) : Prop where
  eB : ∀ m, (tgDt dB).eval E m = D.P.B
  eW : ∀ m, (tgDt dW).eval E m = D.P.w
  eD : ∀ m, (tgDt dD).eval E m = D.P.d
  eEll : ∀ m, (tgDt dEll).eval E m = D.P.ell
  eFree : ∀ m, (tgDt dFree).eval E m = E.det dFree
  eMul : ∀ m, (tgDt dMul).eval E m = E.det dMul
  ePow : ∀ m, (tgDt dPow).eval E m = E.det dPow
  mulB : E.det dMul + 2 ^ D.P.w * 2 ^ D.P.w ≤ 2 ^ E.W
  NB : E.det dPow + D.P.N * D.P.B ≤ 2 ^ E.W
  dB : D.P.d * D.P.B < 2 ^ E.W
  ellB : D.P.ell + D.P.B + 2 < 2 ^ E.W
  wW : D.P.w < E.W
  d_lt : D.P.d < 2 ^ E.W
theorem tg_facts2 {progs : List Program} {E : RAMEnv} {D : M2 F} (hok : M2OK progs E D)
    (hroom : Room2 E D) : TgFacts2 E D := by
  have hf := tg_facts hok hroom
  have hbig := tg_pow_big hf.W8
  have hB := hf.big
  have hwk := hf.work
  have h3 : D.P.ell + D.P.B + 2 ≤ (D.P.d + 2) * (D.P.ell + D.P.B + 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have h4 : D.P.d * D.P.B ≤ (D.P.d + 2) * (D.P.ell + D.P.B + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h5 : D.P.d + 2 ≤ (D.P.d + 2) * (D.P.ell + D.P.B + 2) :=
    Nat.le_mul_of_pos_right _ (by omega)
  obtain ⟨t1, t2⟩ := hroom.tbl
  have hww : 2 ^ D.P.w * 2 ^ D.P.w = 2 ^ (2 * D.P.w) := by rw [← pow_add]; ring_nf
  have hwW : D.P.w < E.W := by
    have hw1 := hok.w_pos
    have : 2 ^ D.P.w < 2 ^ (2 * D.P.w) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    by_contra hc; push Not at hc
    have : 2 ^ E.W ≤ 2 ^ D.P.w := Nat.pow_le_pow_right (by norm_num) hc
    omega
  have hWlt : D.P.w < 2 ^ E.W := lt_trans hwW Nat.lt_two_pow_self
  refine ⟨fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_, fun m => ?_,
    by rw [hww]; exact t1, t2, by omega, by omega, hwW, by omega⟩
  · rw [ev_dt (by simp only [dB]; omega), hok.hB, Nat.mod_eq_of_lt (by omega)]
  · rw [ev_dt (by simp only [dW]; omega), hok.hw, Nat.mod_eq_of_lt hWlt]
  · rw [ev_dt (by simp only [dD]; omega), hok.hd, Nat.mod_eq_of_lt (by omega)]
  · rw [ev_dt (by simp only [dEll]; omega), hok.hell, Nat.mod_eq_of_lt (by omega)]
  · rw [ev_dt (by simp only [dFree]; omega), Nat.mod_eq_of_lt (by omega)]
  · rw [ev_dt (by simp only [dMul]; omega), Nat.mod_eq_of_lt (by have := Nat.two_pow_pos (2 * D.P.w); omega)]
  · rw [ev_dt (by simp only [dPow]; omega), Nat.mod_eq_of_lt (by
      have : 1 ≤ D.P.N * D.P.B := Nat.one_le_iff_ne_zero.mpr (by
        have := hok.B_pos
        have : 1 ≤ D.P.N := by
          have := tg_div_lt_N D.P 0 (by have := hok.d_lt; omega) hok.d_pos
          rw [Nat.zero_div] at this; omega
        exact Nat.mul_ne_zero (by omega) (by omega))
      omega)]
theorem tg_rd {E : RAMEnv} {D : M2 F} (hf : TgFacts E D) {m : ℕ → ℕ} {o v : ℕ} (ho : o < 128)
    (hm : m (vbOf E + o) = v) (hv : v < 2 ^ E.W) : (tgRd o).eval E m = v := by
  rw [ev_rd hf.W8 (by have := hf.work; have := hf.big; omega), hm, Nat.mod_eq_of_lt hv]
theorem tg_eval_u {progs : List Program} {E : RAMEnv} {D : M2 F} (hok : M2OK progs E D)
    (hroom : Room2 E D) (i : Fin D.P.n) {m : ℕ → ℕ} {a : ℕ} (ha : a < D.P.B)
    (h3 : m (vbOf E + 3) = tgJ D i) (h4 : m (vbOf E + 4) = tgV D i) (h5 : m (vbOf E + 5) = a) :
    tgUEx.eval E m = tgU D i a := by
  have hf := tg_facts hok hroom
  have hf2 := tg_facts2 hok hroom
  have hW := hf.W8
  have hbig := tg_pow_big hW
  have hd1 := hok.d_pos
  have hJ : tgJ D i < D.P.d := Nat.mod_lt _ (by omega)
  have hpi : (D.lr.1 i).val < D.P.n := (D.lr.1 i).isLt
  have hV : tgV D i < D.P.N := tg_div_lt_N D.P _ hpi hd1
  have hdB := hf2.dB
  have hd2 := hf2.d_lt
  have hNB := hf2.NB
  have hmB := hf2.mulB
  have hwW := hf2.wW
  have hpw : 2 ^ D.P.w ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hwW.le
  have hpw1 := Nat.two_pow_pos D.P.w
  have hJB : tgJ D i * D.P.B + a < D.P.d * D.P.B := by
    have : (tgJ D i + 1) * D.P.B ≤ D.P.d * D.P.B := Nat.mul_le_mul_right _ hJ
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hVB : tgV D i * D.P.B + a < D.P.N * D.P.B := by
    have : (tgV D i + 1) * D.P.B ≤ D.P.N * D.P.B := Nat.mul_le_mul_right _ hV
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  obtain ⟨-, -, hco⟩ := hok.seed
  have hα := hco ⟨tgJ D i, hJ⟩ ⟨a, ha⟩
  simp only at hα
  obtain ⟨α, hαdef⟩ : ∃ α : F, α = ((D.lr.2 ⟨tgJ D i, hJ⟩ ⟨a, ha⟩ : Fˣ) : F) := ⟨_, rfl⟩
  replace hα : E.coeff 0 (tgJ D i * D.P.B + a) + 1 = encF D.b α := by rw [hαdef]; exact hα
  have hαlt := tg_encF_lt D.b α
  obtain ⟨hmul, -, hpow⟩ := hok.field
  have hpv := hpow (tgV D i) hV a ha
  have hβlt := tg_encF_lt D.b (D.ι (tgV D i) ^ (2 * a + 1))
  have hprod : encF D.b α * 2 ^ D.P.w + encF D.b (D.ι (tgV D i) ^ (2 * a + 1)) <
      2 ^ D.P.w * 2 ^ D.P.w := by
    have : (encF D.b α + 1) * 2 ^ D.P.w ≤ 2 ^ D.P.w * 2 ^ D.P.w := Nat.mul_le_mul_right _ hαlt
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have r3 : (tgRd 3).eval E m = tgJ D i := tg_rd hf (by norm_num) h3 (by omega)
  have r4 : (tgRd 4).eval E m = tgV D i := tg_rd hf (by norm_num) h4 (by
    have : D.P.N ≤ D.P.N * D.P.B := Nat.le_mul_of_pos_right _ (by omega)
    omega)
  have r5 : (tgRd 5).eval E m = a := tg_rd hf (by norm_num) h5 (by
    have : D.P.B ≤ D.P.d * D.P.B := Nat.le_mul_of_pos_left _ (by omega)
    omega)
  have eA : (Ex.add (.mul (tgRd 3) (tgDt dB)) (tgRd 5)).eval E m = tgJ D i * D.P.B + a := by
    show (((tgRd 3).eval E m * (tgDt dB).eval E m) % 2 ^ E.W + (tgRd 5).eval E m) % 2 ^ E.W = _
    rw [r3, r5, hf2.eB, Nat.mod_eq_of_lt (show tgJ D i * D.P.B < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show tgJ D i * D.P.B + a < 2 ^ E.W by omega)]
  have eC : (Ex.add (.coeff (.c 0) (.add (.mul (tgRd 3) (tgDt dB)) (tgRd 5))) (.c 1)).eval E m =
      encF D.b α := by
    show ((E.coeff ((0 : ℕ) % 2 ^ E.W) ((Ex.add (.mul (tgRd 3) (tgDt dB)) (tgRd 5)).eval E m)
      % 2 ^ E.W) + 1 % 2 ^ E.W) % 2 ^ E.W = _
    rw [eA, Nat.zero_mod, Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show E.coeff 0 (tgJ D i * D.P.B + a) < 2 ^ E.W by omega), hα,
      Nat.mod_eq_of_lt (show encF D.b α < 2 ^ E.W by omega)]
  have eM : tgMulAddr.eval E m = E.det dMul + encF D.b α * 2 ^ D.P.w := by
    show ((tgDt dMul).eval E m + ((Ex.add (.coeff (.c 0) (.add (.mul (tgRd 3) (tgDt dB))
      (tgRd 5))) (.c 1)).eval E m * 2 ^ (tgDt dW).eval E m) % 2 ^ E.W) % 2 ^ E.W = _
    rw [eC, hf2.eMul, hf2.eW,
      Nat.mod_eq_of_lt (show encF D.b α * 2 ^ D.P.w < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show E.det dMul + encF D.b α * 2 ^ D.P.w < 2 ^ E.W by omega)]
  have eP : tgPowAddr.eval E m = E.det dPow + tgV D i * D.P.B + a := by
    show (((tgDt dPow).eval E m + ((tgRd 4).eval E m * (tgDt dB).eval E m) % 2 ^ E.W) % 2 ^ E.W
      + (tgRd 5).eval E m) % 2 ^ E.W = _
    rw [hf2.ePow, r4, r5, hf2.eB, Nat.mod_eq_of_lt (show tgV D i * D.P.B < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show E.det dPow + tgV D i * D.P.B < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show E.det dPow + tgV D i * D.P.B + a < 2 ^ E.W by omega)]
  show E.det ((tgMulAddr.eval E m + E.det (tgPowAddr.eval E m) % 2 ^ E.W) % 2 ^ E.W) % 2 ^ E.W = _
  rw [eM, eP, hpv,
    Nat.mod_eq_of_lt (show encF D.b (D.ι (tgV D i) ^ (2 * a + 1)) < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show E.det dMul + encF D.b α * 2 ^ D.P.w +
      encF D.b (D.ι (tgV D i) ^ (2 * a + 1)) < 2 ^ E.W by omega), hmul,
    Nat.mod_eq_of_lt (lt_of_lt_of_le (tg_encF_lt _ _) hpw), hαdef]
  unfold tgU
  rw [dif_pos ⟨hJ, ha⟩]
theorem tg_call_child {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F} (hG : EmuOK G)
    (hok : M2OK progs E D) (hroom : Room2 E D) (y : Fin D.Mtot → ZMod 2) (i : Fin D.P.n)
    {m : ℕ → ℕ} {s : ℕ} (hs : s < D.P.ell) (hJ : tgJ D i < D.P.d) {κ : Ex} (hκd : κ.depth ≤ 8)
    (hκs : κ.size ≤ 400) (hκ : κ.eval E m = s) (hκI : CfgIndep E κ m) (hI : TgInv E D y i m s) :
    WP G progs E (togCall κ (tgRd 3) kHup) m (fun c m' =>
      (∀ x < wordsOf E.W D.Mtot, m' x = packMem E.W (y + tgAcc D i s +
          embedBlock (boOf D.Ms s) (D.Hs ⟨s, hs⟩ (Pi.single ⟨tgJ D i, hJ⟩ 1))) x) ∧
      E.det dFree ≤ m' (fpCell E) ∧ m' (fpCell E) ≤ E.det dFree + (s + 1) * E.det dRSmax ∧
      Fresh m' (m' (fpCell E)) ∧ (∀ o, o < 128 → o ≠ 2 → m' (vbOf E + o) = m (vbOf E + o)) ∧
      c ≤ callK * ((tplAt E.det s).fuelUp + 1)) := by
  have hf := tg_facts hok hroom
  have hf2 := tg_facts2 hok hroom
  obtain ⟨hpay, hc0, hc3, hc4, hfp1, hfp2, hfr⟩ := hI
  have hwk := hf.work
  have hrm := hf.room
  have hcfg := hf.cfg
  have hvbW := hf.vbW
  have tc := hok.tplC ⟨s, hs⟩
  simp only [kapChild] at tc
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := tc
  have tl := hroom.tpl_lt s (by unfold kapCR; omega)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := tl
  have hws := hroom.Ws_le ⟨s, hs⟩
  have hsR : s * E.det dRSmax + E.det dRSmax ≤ (D.P.ell + 1) * E.det dRSmax := by
    have : (s + 1) * E.det dRSmax ≤ (D.P.ell + 1) * E.det dRSmax := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at this; exact this
  have hctx : CallCtx E D.Mtot m :=
    ⟨hf.W8, hcfg, hvbW, by omega, hfr, hf.Mtot,
      by rw [hok.hTW]; exact Nat.mod_eq_of_lt Nat.lt_two_pow_self⟩
  have hblock : boOf D.Ms s + D.Ms ⟨s, hs⟩ ≤ D.Mtot := by
    rw [← tg_boOf_succ D.Ms s hs]
    have := tg_boOf_mono D.Ms (show s + 1 ≤ D.P.ell by omega)
    have h2 : D.Mtot = D.boCR + D.R := rfl
    have h3 : D.boCR = boOf D.Ms D.P.ell := rfl
    omega
  have htpl : TplOK E D.Mtot m (tplAt E.det s) :=
    ⟨by rw [c1]; exact hws.2.1, by rw [c1]; exact hws.1, by rw [c5, c1]; omega, l6,
      by omega, ⟨l1, l2⟩, l3, l4, l5, l7, by rw [c2, c1, c4], by rw [c3, c4]; exact hblock⟩
  have hrow : (tgRd 3).eval E m = (⟨tgJ D i, hJ⟩ : Fin D.P.d).val :=
    tg_rd hf (by norm_num) hc3 (by have := hf2.d_lt; omega)
  refine wp_togCall' hG hκd (by decide) hctx (y + tgAcc D i s) hpay hκ
    (by have : (tgRd 3).size = 5 := rfl; omega)
    (by have := hroom.tplBase; unfold kapCR at this; omega) hκI htpl (D.Ecs ⟨s, hs⟩) c6
    (by rw [c7, c1]) c4 (D.Hs ⟨s, hs⟩) (hok.togC ⟨s, hs⟩) ⟨tgJ D i, hJ⟩ hrow
    (by rw [c1]; have := hws.2.2; simp only; omega) ?_
  intro c m' h1 h2 h3 h4 h5
  have hfpc : fpCell E = vbOf E + 2 := rfl
  refine ⟨fun x hx => by rw [h1 x hx, c3], by omega, by rw [h2, Nat.add_mul, Nat.one_mul]; omega,
    by rw [h2]; exact h3,
    fun o ho ho2 => h4 _ (by omega) (by omega) (by omega) (by omega), h5⟩
theorem tg_store_cell {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
    {y : Fin D.Mtot → ZMod 2} {i : Fin D.P.n} (hf : TgFacts E D) {m : ℕ → ℕ} {S o : ℕ} {v : Ex}
    (hv : v.depth ≤ 15) (ho : 5 ≤ o) (ho' : o < 128) (hI : TgInv E D y i m S) :
    WP G progs E (.store (tgCell o) v) m (fun c m' => TgInv E D y i m' S ∧
      m' (vbOf E + o) = v.eval E m ∧ (∀ o', o' ≠ o → m' (vbOf E + o') = m (vbOf E + o')) ∧
      c = (tgCell o).size + v.size + 1) := by
  refine wp_store (by simp [tgCell, tgDt, Ex.depth]) hv ?_
  have hwk := hf.work
  have hbg := hf.big
  rw [ev_cell hf.W8 (by omega)]
  exact ⟨tg_inv_upd hf hI ho ho', Function.update_self .., fun o' h => Function.update_of_ne
    (by omega) _ _, rfl⟩
theorem tg_ev_inc {E : RAMEnv} {D : M2 F} (hf : TgFacts E D) {m : ℕ → ℕ} {o k : ℕ} (ho : o < 128)
    (h : m (vbOf E + o) = k) (hk : k + 1 < 2 ^ E.W) : (Ex.add (tgRd o) (.c 1)).eval E m = k + 1 := by
  show ((tgRd o).eval E m + 1 % 2 ^ E.W) % 2 ^ E.W = _
  rw [tg_rd hf ho h (by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), Nat.mod_eq_of_lt hk]
theorem tg_bodyK {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F} (hG : EmuOK G)
    (hok : M2OK progs E D) (hroom : Room2 E D) (y : Fin D.Mtot → ZMod 2) (i : Fin D.P.n)
    {m : ℕ → ℕ} {a k : ℕ} (ha : a < D.P.B) (hk : k < D.P.w)
    (hI : TgInv E D y i m (a * D.P.w + k)) (h5 : m (vbOf E + 5) = a)
    (h6 : m (vbOf E + 6) = tgU D i a) (h7 : m (vbOf E + 7) = k) :
    WP G progs E tgBodyK m (fun c m' => TgInv E D y i m' (a * D.P.w + k + 1) ∧
      m' (vbOf E + 5) = a ∧ m' (vbOf E + 6) = tgU D i a ∧ m' (vbOf E + 7) = k + 1 ∧
      c ≤ callK * ((tplAt E.det (a * D.P.w + k)).fuelUp + 1) + 100) := by
  have hL : LenOK G := hG.1
  have hf := tg_facts hok hroom
  have hf2 := tg_facts2 hok hroom
  have hbig := tg_pow_big hf.W8
  have hEll := hf2.ellB
  have hwW := hf2.wW
  have hs : a * D.P.w + k < D.P.ell := by
    have : (a + 1) * D.P.w ≤ D.P.B * D.P.w := Nat.mul_le_mul_right _ (by omega)
    have e : D.P.ell = D.P.B * D.P.w := rfl
    rw [Nat.add_mul, Nat.one_mul] at this; omega
  have hJ : tgJ D i < D.P.d := Nat.mod_lt _ (by have := hok.d_pos; omega)
  have hpw : 2 ^ D.P.w ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) hwW.le
  have hu : tgU D i a < 2 ^ E.W := lt_of_lt_of_le (tgU_lt D i a) hpw
  have hkW : k + 1 < 2 ^ E.W := by
    have := Nat.lt_two_pow_self (n := E.W); omega
  have r5 : (tgRd 5).eval E m = a := tg_rd hf (by norm_num) h5 (by omega)
  have r6 : (tgRd 6).eval E m = tgU D i a := tg_rd hf (by norm_num) h6 hu
  have r7 : (tgRd 7).eval E m = k := tg_rd hf (by norm_num) h7 (by omega)
  have hbit : tgBitEx.eval E m = tgU D i a / 2 ^ k % 2 := by
    show (((tgRd 6).eval E m / 2 ^ (tgRd 7).eval E m) % 2 ^ E.W &&& 1 % 2 ^ E.W) % 2 ^ E.W = _
    rw [r6, r7, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hu),
      Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), Nat.and_one_is_mod,
      Nat.mod_eq_of_lt (show tgU D i a / 2 ^ k % 2 < 2 ^ E.W by
        have := Nat.mod_lt (tgU D i a / 2 ^ k) (show 2 > 0 by norm_num); omega)]
  have hκ : tgKap.eval E m = a * D.P.w + k := by
    show (((tgRd 5).eval E m * (tgDt dW).eval E m) % 2 ^ E.W + (tgRd 7).eval E m) % 2 ^ E.W = _
    rw [r5, r7, hf2.eW, Nat.mod_eq_of_lt (show a * D.P.w < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show a * D.P.w + k < 2 ^ E.W by omega)]
  have hsz : tgBitEx.size + (tgCell 7).size + (Ex.add (tgRd 7) (.c 1)).size ≤ 90 := by decide
  obtain ⟨hpay, hc0, hc3, hc4, hfp1, hfp2, hfr⟩ := hI
  refine wp_seq ?_
  refine wp_ite (by decide) (fun hb => ?_) (fun hb => ?_)
  · rw [hbit] at hb
    have hκI : CfgIndep E tgKap m := by
      intro m' hm'
      have hcf := hf.cfg
      have hwk := hf.work
      have hbg := hf.big
      have e5 : (tgRd 5).eval E m' = (tgRd 5).eval E m := by
        rw [ev_rd hf.W8 (by omega), ev_rd hf.W8 (by omega), hm' _ (Or.inl (by omega))]
      have e7 : (tgRd 7).eval E m' = (tgRd 7).eval E m := by
        rw [ev_rd hf.W8 (by omega), ev_rd hf.W8 (by omega), hm' _ (Or.inl (by omega))]
      show (((tgRd 5).eval E m' * (tgDt dW).eval E m') % 2 ^ E.W + (tgRd 7).eval E m') % 2 ^ E.W =
        (((tgRd 5).eval E m * (tgDt dW).eval E m) % 2 ^ E.W + (tgRd 7).eval E m) % 2 ^ E.W
      rw [e5, e7]; rfl
    refine wp_mono (tg_call_child hG hok hroom y i hs hJ (by decide) (by decide) hκ hκI
      ⟨hpay, hc0, hc3, hc4, hfp1, hfp2, hfr⟩) ?_
    rintro c m' ⟨p1, p2, p3, p4, p5, p6⟩
    have p50 := p5 0 (by norm_num) (by norm_num)
    simp only [add_zero] at p50
    have hI' : TgInv E D y i m' (a * D.P.w + k + 1) :=
      ⟨fun x hx => by rw [p1 x hx, tg_acc_succ, tg_term_on D i a k hJ hk hs hb, add_assoc],
        by rw [p50, hc0], by rw [p5 3 (by norm_num) (by norm_num), hc3],
        by rw [p5 4 (by norm_num) (by norm_num), hc4], p2, p3, p4⟩
    refine wp_mono (tg_store_cell hf (by decide) (by norm_num) (by norm_num) hI') ?_
    rintro c2 m2 ⟨q1, q2, q3, q4⟩
    have m7 : m' (vbOf E + 7) = k := by rw [p5 7 (by norm_num) (by norm_num), h7]
    refine ⟨q1, by rw [q3 5 (by norm_num), p5 5 (by norm_num) (by norm_num), h5],
      by rw [q3 6 (by norm_num), p5 6 (by norm_num) (by norm_num), h6],
      by rw [q2, tg_ev_inc hf (by norm_num) m7 hkW], ?_⟩
    rw [q4]; omega
  · rw [hbit] at hb
    have hI' : TgInv E D y i m (a * D.P.w + k + 1) :=
      ⟨fun x hx => by rw [hpay x hx, tg_acc_succ, tg_term_off D i a k hk hb, add_zero],
        hc0, hc3, hc4, hfp1, by rw [Nat.add_mul, Nat.one_mul]; omega, hfr⟩
    refine wp_skip ?_
    refine wp_mono (tg_store_cell hf (by decide) (by norm_num) (by norm_num) hI') ?_
    rintro c2 m2 ⟨q1, q2, q3, q4⟩
    refine ⟨q1, by rw [q3 5 (by norm_num), h5], by rw [q3 6 (by norm_num), h6],
      by rw [q2, tg_ev_inc hf (by norm_num) h7 hkW], ?_⟩
    rw [q4]; omega
def tgCK (E : RAMEnv) (s : ℕ) : ℕ := callK * ((tplAt E.det s).fuelUp + 1) + 200
theorem tg_loopK {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F} (hG : EmuOK G)
    (hok : M2OK progs E D) (hroom : Room2 E D) (y : Fin D.Mtot → ZMod 2) (i : Fin D.P.n)
    {m : ℕ → ℕ} {a : ℕ} (ha : a < D.P.B)
    (hI : TgInv E D y i m (a * D.P.w)) (h5 : m (vbOf E + 5) = a)
    (h6 : m (vbOf E + 6) = tgU D i a) (h7 : m (vbOf E + 7) = 0) :
    WP G progs E (.loop (.lt (tgRd 7) (tgDt dW)) tgBodyK) m (fun c m' =>
      TgInv E D y i m' (a * D.P.w + D.P.w) ∧ m' (vbOf E + 5) = a ∧
      c ≤ ∑ k ∈ range D.P.w, tgCK E (a * D.P.w + k) + 20) := by
  have hL : LenOK G := hG.1
  have hf := tg_facts hok hroom
  have hf2 := tg_facts2 hok hroom
  have hbig := tg_pow_big hf.W8
  have hwW := hf2.wW
  have hWlt : E.W < 2 ^ E.W := Nat.lt_two_pow_self
  have hcs : (Ex.lt (tgRd 7) (tgDt dW)).size ≤ 10 := by decide
  have hcond : ∀ (n : ℕ) (m : ℕ → ℕ), n ≤ D.P.w → m (vbOf E + 7) = n →
      (Ex.lt (tgRd 7) (tgDt dW)).eval E m = if n < D.P.w then 1 else 0 := by
    intro n m hn hm
    show ((if (tgRd 7).eval E m < (tgDt dW).eval E m then 1 else 0) % 2 ^ E.W) = _
    rw [tg_rd hf (by norm_num) hm (by omega), hf2.eW]
    split_ifs <;> simp [Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)]
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun n m acc => n ≤ D.P.w ∧
    TgInv E D y i m (a * D.P.w + n) ∧ m (vbOf E + 5) = a ∧ m (vbOf E + 6) = tgU D i a ∧
    m (vbOf E + 7) = n ∧ acc ≤ ∑ k ∈ range n, tgCK E (a * D.P.w + k)
  have key := tg_loop (progs := progs) (E := E) hL (c := .lt (tgRd 7) (tgDt dW)) (s := tgBodyK)
    (by decide) D.P.w I
    (fun c m' => TgInv E D y i m' (a * D.P.w + D.P.w) ∧ m' (vbOf E + 5) = a ∧
      c ≤ ∑ k ∈ range D.P.w, tgCK E (a * D.P.w + k) + 20) ?_ ?_ ?_ 0 m 0
    ⟨Nat.zero_le _, by simpa using hI, h5, h6, h7, Nat.zero_le _⟩
  · refine wp_mono key ?_
    intro c m' h; simpa using h
  · rintro n m acc ⟨hn, hI, h5, -, h7, hacc⟩ h0
    rw [hcond n m hn h7] at h0
    have hnw : n = D.P.w := by by_contra hc; rw [if_pos (by omega)] at h0; exact absurd h0 one_ne_zero
    subst hnw
    exact ⟨hI, h5, by omega⟩
  · rintro n m acc ⟨hn, -, -, -, h7, -⟩ h0
    rw [hcond n m hn h7] at h0
    by_contra hc; rw [if_neg (by omega)] at h0; exact h0 rfl
  · rintro n m acc ⟨hn, hI, h5, h6, h7, hacc⟩ h0
    rw [hcond n m hn h7] at h0
    have hnw : n < D.P.w := by by_contra hc; rw [if_neg hc] at h0; exact h0 rfl
    refine wp_mono (tg_bodyK hG hok hroom y i ha hnw hI h5 h6 h7) ?_
    rintro c1 m1 ⟨q1, q2, q3, q4, q5⟩
    refine ⟨by omega, by rw [← add_assoc]; exact q1, q2, q3, q4, ?_⟩
    rw [Finset.sum_range_succ, show tgCK E (a * D.P.w + n) =
      callK * ((tplAt E.det (a * D.P.w + n)).fuelUp + 1) + 200 from rfl]
    omega
theorem tg_bodyA {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F} (hG : EmuOK G)
    (hok : M2OK progs E D) (hroom : Room2 E D) (y : Fin D.Mtot → ZMod 2) (i : Fin D.P.n)
    {m : ℕ → ℕ} {a : ℕ} (ha : a < D.P.B)
    (hI : TgInv E D y i m (a * D.P.w)) (h5 : m (vbOf E + 5) = a) :
    WP G progs E tgBodyA m (fun c m' =>
      TgInv E D y i m' ((a + 1) * D.P.w) ∧ m' (vbOf E + 5) = a + 1 ∧
      c ≤ ∑ k ∈ range D.P.w, tgCK E (a * D.P.w + k) + 250) := by
  have hL : LenOK G := hG.1
  have hf := tg_facts hok hroom
  have hf2 := tg_facts2 hok hroom
  have hbig := tg_pow_big hf.W8
  have hEll := hf2.ellB
  have hsz : (tgCell 6).size + tgUEx.size + (tgCell 7).size + (Ex.c 0).size + (tgCell 5).size +
      (Ex.add (tgRd 5) (.c 1)).size ≤ 200 := by decide
  refine wp_seq ?_
  refine wp_mono (tg_store_cell hf (v := tgUEx) (by decide) (by norm_num) (by norm_num) hI) ?_
  rintro c1 m1 ⟨p1, p2, p3, p4⟩
  rw [tg_eval_u hok hroom i ha hI.2.2.1 hI.2.2.2.1 h5] at p2
  refine wp_seq ?_
  refine wp_mono (tg_store_cell hf (v := .c 0) (by decide) (by norm_num) (by norm_num) p1) ?_
  rintro c2 m2 ⟨q1, q2, q3, q4⟩
  have hz : (Ex.c 0).eval E m1 = 0 := by simp [Ex.eval]
  rw [hz] at q2
  refine wp_seq ?_
  refine wp_mono (tg_loopK hG hok hroom y i ha q1 (by rw [q3 5 (by norm_num), p3 5 (by norm_num), h5])
    (by rw [q3 6 (by norm_num), p2]) q2) ?_
  rintro c3 m3 ⟨r1, r2, r3⟩
  refine wp_mono (tg_store_cell hf (v := .add (tgRd 5) (.c 1)) (by decide) (by norm_num)
    (by norm_num) r1) ?_
  rintro c4 m4 ⟨s1, s2, s3, s4⟩
  refine ⟨by rw [Nat.add_mul, Nat.one_mul]; exact s1, by
    rw [s2, tg_ev_inc hf (by norm_num) r2 (by omega)], ?_⟩
  rw [p4, q4, s4]
  omega
theorem tg_loopA {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F} (hG : EmuOK G)
    (hok : M2OK progs E D) (hroom : Room2 E D) (y : Fin D.Mtot → ZMod 2) (i : Fin D.P.n)
    {m : ℕ → ℕ} (hI : TgInv E D y i m 0) (h5 : m (vbOf E + 5) = 0) :
    WP G progs E (.loop (.lt (tgRd 5) (tgDt dB)) tgBodyA) m (fun c m' =>
      TgInv E D y i m' D.P.ell ∧ c ≤ ∑ s ∈ range D.P.ell, tgCK E s + 300 * D.P.B + 20) := by
  have hL : LenOK G := hG.1
  have hf := tg_facts hok hroom
  have hf2 := tg_facts2 hok hroom
  have hbig := tg_pow_big hf.W8
  have hEll := hf2.ellB
  have hcs : (Ex.lt (tgRd 5) (tgDt dB)).size ≤ 10 := by decide
  have hcond : ∀ (n : ℕ) (m : ℕ → ℕ), n ≤ D.P.B → m (vbOf E + 5) = n →
      (Ex.lt (tgRd 5) (tgDt dB)).eval E m = if n < D.P.B then 1 else 0 := by
    intro n m hn hm
    show ((if (tgRd 5).eval E m < (tgDt dB).eval E m then 1 else 0) % 2 ^ E.W) = _
    rw [tg_rd hf (by norm_num) hm (by omega), hf2.eB]
    split_ifs <;> simp [Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)]
  let I : ℕ → (ℕ → ℕ) → ℕ → Prop := fun n m acc => n ≤ D.P.B ∧
    TgInv E D y i m (n * D.P.w) ∧ m (vbOf E + 5) = n ∧
    acc ≤ ∑ s ∈ range (n * D.P.w), tgCK E s + 300 * n
  have key := tg_loop (progs := progs) (E := E) hL (c := .lt (tgRd 5) (tgDt dB)) (s := tgBodyA)
    (by decide) D.P.B I
    (fun c m' => TgInv E D y i m' D.P.ell ∧
      c ≤ ∑ s ∈ range D.P.ell, tgCK E s + 300 * D.P.B + 20) ?_ ?_ ?_ 0 m 0
    ⟨Nat.zero_le _, by simpa using hI, h5, Nat.zero_le _⟩
  · refine wp_mono key ?_
    intro c m' h; simpa using h
  · rintro n m acc ⟨hn, hI, h5, hacc⟩ h0
    rw [hcond n m hn h5] at h0
    have hnw : n = D.P.B := by by_contra hc; rw [if_pos (by omega)] at h0; exact absurd h0 one_ne_zero
    subst hnw
    exact ⟨hI, by have e : D.P.ell = D.P.B * D.P.w := rfl; rw [e]; omega⟩
  · rintro n m acc ⟨hn, -, h5, -⟩ h0
    rw [hcond n m hn h5] at h0
    by_contra hc; rw [if_neg (by omega)] at h0; exact h0 rfl
  · rintro n m acc ⟨hn, hI, h5, hacc⟩ h0
    rw [hcond n m hn h5] at h0
    have hnw : n < D.P.B := by by_contra hc; rw [if_neg hc] at h0; exact h0 rfl
    refine wp_mono (tg_bodyA hG hok hroom y i hnw hI h5) ?_
    rintro c1 m1 ⟨q1, q2, q3⟩
    refine ⟨by omega, q1, q2, ?_⟩
    rw [Nat.add_mul, Nat.one_mul, Finset.sum_range_add]
    omega
end M2prog
theorem tg_wp_store' {G : EmuGen} {progs : List Program} {E : RAMEnv} {a v : Ex} {m : ℕ → ℕ}
    {Q : ℕ → (ℕ → ℕ) → Prop} (ha : a.depth ≤ 16) (hv : v.depth ≤ 15) {A V : ℕ}
    (hA : a.eval E m = A) (hV : v.eval E m = V)
    (h : Q (a.size + v.size + 1) (Function.update m A V)) : WP G progs E (.store a v) m Q := by
  rw [← hA, ← hV] at h; exact wp_store ha hv h
theorem tog2_ok (G : EmuGen) (progs : List Program) : Tog2Spec G progs tog2St := by
  refine ⟨callK + 2000, ?_⟩
  intro F _ _ _ E D hG hok hroom y i
  have hL : LenOK G := hG.1
  have hf := tg_facts hok hroom
  have hf2 := tg_facts2 hok hroom
  have hbig := tg_pow_big hf.W8
  have hWpos : 0 < E.W := by have := hf.W8; omega
  have hEll := hf2.ellB
  have hwk := hf.work
  have hvbW := hf.vbW
  have hbg := hf.big
  have hn := hf.n_lt
  have hd1 := hok.d_pos
  have hvb' : E.det dVB % 2 ^ E.W = vbOf E := rfl
  have hJ : tgJ D i < D.P.d := Nat.mod_lt _ (by omega)
  have hpi : (D.lr.1 i).val < D.P.n := (D.lr.1 i).isLt
  have hV : tgV D i < D.P.n := lt_of_le_of_lt (Nat.div_le_self _ _) hpi
  obtain ⟨hperm, -, -⟩ := hok.seed
  have hpm := hperm i
  have hm0v : togStart E y i.val (vbOf E) = i.val := by
    simp only [togStart, hvb', Function.update_self]
  have hm0p : ∀ x, x ≠ vbOf E → togStart E y i.val x = packMem E.W y x := by
    intro x hx; simp only [togStart, hvb']; rw [Function.update_of_ne hx]
  have hperm_ev : ∀ m : ℕ → ℕ, m (vbOf E + 0) = i.val → tgPermEx.eval E m = (D.lr.1 i).val := by
    intro m hm
    show E.perm ((0 : ℕ) % 2 ^ E.W) ((tgRd 0).eval E m) % 2 ^ E.W = _
    rw [Nat.zero_mod, tg_rd hf (by norm_num) hm (by omega)]
    rw [hpm]
    exact Nat.mod_eq_of_lt (by have h := (D.lr.1 i).isLt; exact lt_trans h hn)
  have hdd : ∀ m : ℕ → ℕ, (tgDt dD).eval E m = D.P.d := hf2.eD
  refine wp_seq (tg_wp_store' (by decide) (by decide) (ev_cell hf.W8 (by omega)) (hf2.eFree _) ?_)
  refine wp_seq (tg_wp_store' (by decide) (by decide) (ev_cell hf.W8 (by omega))
    (V := tgJ D i) (by
      show ((tgPermEx.eval E _) % (tgDt dD).eval E _) % 2 ^ E.W = _
      rw [hperm_ev _ (by rw [add_zero, Function.update_of_ne (by omega), hm0v]), hdd]
      exact Nat.mod_eq_of_lt (lt_trans hJ hf2.d_lt)) ?_)
  refine wp_seq (tg_wp_store' (by decide) (by decide) (ev_cell hf.W8 (by omega))
    (V := tgV D i) (by
      show ((tgPermEx.eval E _) / (tgDt dD).eval E _) % 2 ^ E.W = _
      rw [hperm_ev _ (by rw [add_zero, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm0v]), hdd]
      exact Nat.mod_eq_of_lt (lt_trans hV hn)) ?_)
  have hfp : fpCell E = vbOf E + 2 := rfl
  have hI0 : TgInv E D y i (Function.update (Function.update (Function.update (togStart E y i.val)
      (vbOf E + 2) (E.det dFree)) (vbOf E + 3) (tgJ D i)) (vbOf E + 4) (tgV D i)) 0 := by
    refine ⟨fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm0p x (by omega)]
      simp [tgAcc]
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm0v]
    · rw [Function.update_of_ne (by omega), Function.update_self]
    · rw [Function.update_self]
    · rw [hfp, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
    · rw [hfp, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]; omega
    · rw [hfp, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_self]
      intro x hx
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm0p x (by omega)]
      exact tg_packMem_zero E.W hWpos y x (by omega)
  refine wp_seq (wp_mono (tg_store_cell hf (v := .c 0) (by decide) (by norm_num) (by norm_num) hI0) ?_)
  rintro c4 m4 ⟨p1, p2, -, p4⟩
  have hz : (Ex.c 0).eval E (Function.update (Function.update (Function.update (togStart E y i.val)
      (vbOf E + 2) (E.det dFree)) (vbOf E + 3) (tgJ D i)) (vbOf E + 4) (tgV D i)) = 0 := by
    simp [Ex.eval]
  rw [hz] at p2
  refine wp_seq (wp_mono (tg_loopA hG hok hroom y i p1 p2) ?_)
  rintro c5 m5 ⟨⟨q1, q2, q3, q4, q5, q6, q7⟩, qc⟩
  have tc := hok.tplR
  obtain ⟨c1, c2, c3, c4', c5', c6, c7⟩ := tc
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8⟩ := hroom.tpl_lt (kapCR D.P.ell D.P.B) le_rfl
  have hwc := hroom.Wcr_le
  have hsR : D.P.ell * E.det dRSmax + E.det dRSmax = (D.P.ell + 1) * E.det dRSmax := by ring
  have hrm := hf.room
  have hctx : CallCtx E D.Mtot m5 :=
    ⟨hf.W8, hf.cfg, hvbW, by omega, q7, hf.Mtot,
      by rw [hok.hTW]; exact Nat.mod_eq_of_lt Nat.lt_two_pow_self⟩
  have htpl : TplOK E D.Mtot m5 (tplAt E.det (kapCR D.P.ell D.P.B)) :=
    ⟨by rw [c1]; exact hwc.2.1, by rw [c1]; exact hwc.1, by rw [c5', c1], l6,
      by omega, ⟨l1, l2⟩, l3, l4, l5, l7, by rw [c2, c1, c4'],
      by rw [c3, c4']; exact le_of_eq rfl⟩
  have hκ : tgKapCR.eval E m5 = kapCR D.P.ell D.P.B := by
    show ((tgDt dEll).eval E m5 + ((tgDt dB).eval E m5 + 1 % 2 ^ E.W) % 2 ^ E.W) % 2 ^ E.W = _
    rw [hf2.eEll, hf2.eB, Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show D.P.B + 1 < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show D.P.ell + (D.P.B + 1) < 2 ^ E.W by omega)]
    unfold kapCR; ring
  have hrow : (tgRd 0).eval E m5 = i.val := tg_rd hf (by norm_num) (by rw [add_zero]; exact q2)
    (by omega)
  refine wp_togCall' hG (by decide) (by decide) hctx (y + tgAcc D i D.P.ell) q1 hκ (by decide)
    (by have := hroom.tplBase; omega) (fun _ _ => rfl) htpl D.Ecr c6
    (by rw [c7, c1]) c4' D.Hcr hok.togR i hrow (by rw [c1]; have := i.isLt; omega) ?_
  intro c m' h1 _ _ _ h5
  refine ⟨?_, fun x hx => by rw [h1 x hx, c3, tg_togDelta, add_assoc]⟩
  have hsum : ∑ s ∈ range D.P.ell, tgCK E s =
      callK * (∑ s ∈ range D.P.ell, ((tplAt E.det s).fuelUp + 1)) + 200 * D.P.ell := by
    unfold tgCK
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  have hSig : ∑ s : Fin D.P.ell, ((tplAt E.det (kapChild s.val)).fuelUp + 1) =
      ∑ s ∈ range D.P.ell, ((tplAt E.det s).fuelUp + 1) := by
    rw [Finset.sum_range]; rfl
  have hell : D.P.ell ≤ ∑ s ∈ range D.P.ell, ((tplAt E.det s).fuelUp + 1) := by
    calc D.P.ell = ∑ s ∈ range D.P.ell, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum (fun _ _ => by omega)
  have hBl : D.P.B ≤ D.P.ell := Nat.le_mul_of_pos_right _ hok.w_pos
  have hsz : (tgCell 2).size + (tgDt dFree).size + 1 + ((tgCell 3).size + (Ex.mod tgPermEx (tgDt dD)).size
      + 1) + ((tgCell 4).size + (Ex.div tgPermEx (tgDt dD)).size + 1) ≤ 100 := by decide
  rw [hSig, p4]
  rw [hsum] at qc
  have hs5 : (tgCell 5).size + (Ex.c 0).size + 1 ≤ 10 := by decide
  simp only [callK] at qc h5 ⊢
  omega
end LinearSetReconciliation327.Main.Z
end


