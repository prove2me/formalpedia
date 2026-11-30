-- Prove2me | Definitions.hex_8b.hex_2f.Def_LinearSetReconciliation327_Main_ZR_Calls2
-- name    : LinearSetReconciliation327_Main_ZR_Calls2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:21:51.109865+00:00
-- url     : https://prove2.me/theorems/8b2f463e-852a-461a-acc7-887342614513
-- title:
--   Theorem 6.5 library chunk Calls2
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_47.hex_d5.Def_LinearSetReconciliation327_Main_ZR_Calls1

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main
def updX (old v r n : Ex) : Ex :=
  .add (.add (.mod old (.shl (.c 1) r)) (.shl (.mod v (.shl (.c 1) n)) r))
    (.shl (.shr old (.add r n)) (.add r n))
theorem updX_eval {E : RAMEnv} {mm : ℕ → ℕ} {old v r n : Ex} {o vv rr nn : ℕ}
    (ho : old.eval E mm = o) (hv : v.eval E mm = vv) (hr : r.eval E mm = rr) (hn : n.eval E mm = nn)
    (hoW : o < 2 ^ E.W) (hvW : vv < 2 ^ E.W) (hrn : rr + nn ≤ E.W) (hrW : rr < E.W) (hnW : nn < E.W) :
    (updX old v r n).eval E mm = updV o vv rr nn := by
  have h2 : 2 ≤ 2 ^ E.W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWl : E.W < 2 ^ E.W := cl_W_lt
  have p1 : (1 : ℕ) % 2 ^ E.W = 1 := Nat.mod_eq_of_lt (by omega)
  have pr : 2 ^ rr < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) hrW
  have pn : 2 ^ nn < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) hnW
  have hU := updV_lt (v := vv) hoW hrn
  unfold updV at hU
  have a1 : o % 2 ^ rr ≤ o % 2 ^ rr + vv % 2 ^ nn * 2 ^ rr := Nat.le_add_right _ _
  have hdiv : o / 2 ^ (rr + nn) * 2 ^ (rr + nn) ≤ o := Nat.div_mul_le_self _ _
  simp only [updX, Ex.eval, ho, hv, hr, hn, p1, one_mul, Nat.mod_eq_of_lt pr, Nat.mod_eq_of_lt pn]
  rw [Nat.mod_eq_of_lt (show o % 2 ^ rr < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show vv % 2 ^ nn < 2 ^ E.W by
      have := Nat.mod_lt vv (show 0 < 2 ^ nn by positivity); omega),
    Nat.mod_eq_of_lt (show vv % 2 ^ nn * 2 ^ rr < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show o % 2 ^ rr + vv % 2 ^ nn * 2 ^ rr < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show rr + nn < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show o / 2 ^ (rr + nn) < 2 ^ E.W by
      exact lt_of_le_of_lt (Nat.div_le_self _ _) hoW),
    Nat.mod_eq_of_lt (show o / 2 ^ (rr + nn) * 2 ^ (rr + nn) < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt hU]
  unfold updV; ring_nf
def BitInv (W N : ℕ) (mA mi : ℕ → ℕ) (D : ℕ → Prop) (T : ℕ → ℕ) : Prop :=
  ∀ x < N, mi x < 2 ^ W ∧ ∀ b < W, (D (x * W + b) → mi x / 2 ^ b % 2 = T (x * W + b)) ∧
    (¬ D (x * W + b) → mi x / 2 ^ b % 2 = mA x / 2 ^ b % 2)
theorem BitInv.congr {W N : ℕ} {mA mi : ℕ → ℕ} {D D' : ℕ → Prop} {T : ℕ → ℕ}
    (h : BitInv W N mA mi D T) (hD : ∀ p, D p ↔ D' p) : BitInv W N mA mi D' T := by
  intro x hx
  obtain ⟨h1, h2⟩ := h x hx
  exact ⟨h1, fun b hb => ⟨fun hd => (h2 b hb).1 ((hD _).2 hd),
    fun hd => (h2 b hb).2 (fun h' => hd ((hD _).1 h'))⟩⟩
theorem BitInv.frame {W N : ℕ} {mA mi mi' : ℕ → ℕ} {D : ℕ → Prop} {T : ℕ → ℕ}
    (h : BitInv W N mA mi D T) (hf : ∀ x < N, mi' x = mi x) : BitInv W N mA mi' D T := by
  intro x hx; rw [hf x hx]; exact h x hx
theorem BitInv.write {W N : ℕ} {mA mi : ℕ → ℕ} {D : ℕ → Prop} {T : ℕ → ℕ}
    (h : BitInv W N mA mi D T) {x0 r n w : ℕ} (hx0 : x0 < N) (hrn : r + n ≤ W)
    (hw : ∀ b < n, w / 2 ^ b % 2 = T (x0 * W + r + b)) :
    BitInv W N mA (Function.update mi x0 (updV (mi x0) w r n))
      (fun p => D p ∨ (x0 * W + r ≤ p ∧ p < x0 * W + r + n)) T := by
  intro x hx
  by_cases hxx : x = x0
  · subst hxx
    obtain ⟨h1, h2⟩ := h x hx
    rw [Function.update_self]
    refine ⟨updV_lt h1 hrn, fun b hb => ?_⟩
    rw [updV_bit]
    by_cases hin : r ≤ b ∧ b < r + n
    · rw [if_pos hin]
      have e := hw (b - r) (by omega)
      rw [show x * W + r + (b - r) = x * W + b by omega] at e
      exact ⟨fun _ => e, fun hd => absurd (Or.inr ⟨by omega, by omega⟩) hd⟩
    · rw [if_neg hin]
      have hn : ¬ (x * W + r ≤ x * W + b ∧ x * W + b < x * W + r + n) := by omega
      exact ⟨fun hd => (h2 b hb).1 (hd.resolve_right hn), fun hd => (h2 b hb).2 (fun h' => hd (Or.inl h'))⟩
  · rw [Function.update_of_ne hxx]
    obtain ⟨h1, h2⟩ := h x hx
    refine ⟨h1, fun b hb => ?_⟩
    have hn : ¬ (x0 * W + r ≤ x * W + b ∧ x * W + b < x0 * W + r + n) := by
      rintro ⟨h3, h4⟩
      rcases Nat.lt_or_gt_of_ne hxx with h5 | h5
      · have : (x + 1) * W ≤ x0 * W := Nat.mul_le_mul_right _ h5
        rw [Nat.succ_mul] at this; omega
      · have : (x0 + 1) * W ≤ x * W := Nat.mul_le_mul_right _ h5
        rw [Nat.succ_mul] at this; omega
    exact ⟨fun hd => (h2 b hb).1 (hd.resolve_right hn), fun hd => (h2 b hb).2 (fun h' => hd (Or.inl h'))⟩
def wbN1 : St :=
  .ite (.lt (.sub wX (cR 38)) (cR 39)) (.store (cA 40) (.sub wX (cR 38))) (.store (cA 40) (cR 39))
def wbSpill : St :=
  .ite (.lt wX (.add (cR 38) (cR 39)))
    (.seq (.store (cA 41) (.sub (.add (cR 38) (cR 39)) wX))
      (.store (.add (cR 37) (.c 1))
        (updX (.m (.add (cR 37) (.c 1))) (.shr (cR 35) (cR 40)) (.c 0) (cR 41))))
    .skip
def wbBody : St :=
  .seq (.store (cA 34) (.m (.add (.add (.add (cR 2) (cR 11)) (cR 3)) (cR 14))))
  (.seq (.store (cA 35) (.m (.add (cR 2) (cR 34))))
  (.seq (.store (cA 36) (.add (cR 4) (.mul (cR 34) (cR 0))))
  (.seq (.store (cA 37) (.div (cR 36) wX))
  (.seq (.store (cA 38) (.mod (cR 36) wX))
  (.seq vNb
  (.seq wbN1
  (.seq (.store (cR 37) (updX (.m (cR 37)) (cR 35) (cR 38) (cR 40)))
  (.seq wbSpill
  (.store (cA 14) (.add (cR 14) (.c 1)))))))))))
def wbLoop : St := .loop (.lt (cR 14) (cR 33)) wbBody
def Dn (mA : ℕ → ℕ) (g : Cfg) (i p : ℕ) : Prop :=
  ∃ l < i, g.bo + mA (g.lst l) * g.Wc ≤ p ∧ p < g.bo + mA (g.lst l) * g.Wc + clNb g (mA (g.lst l))
theorem Dn_succ (mA : ℕ → ℕ) (g : Cfg) (i p : ℕ) :
    Dn mA g (i + 1) p ↔ Dn mA g i p ∨ (g.bo + mA (g.lst i) * g.Wc ≤ p ∧
      p < g.bo + mA (g.lst i) * g.Wc + clNb g (mA (g.lst i))) := by
  constructor
  · rintro ⟨l, hl, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
    · exact Or.inl ⟨l, hl, h⟩
    · exact Or.inr h
  · rintro (⟨l, hl, h⟩ | h)
    · exact ⟨l, by omega, h⟩
    · exact ⟨i, by omega, h⟩
def WbInv (C N : ℕ) (W : ℕ) (mA : ℕ → ℕ) (g : Cfg) (T : ℕ → ℕ) (i : ℕ) (mi : ℕ → ℕ) : Prop :=
  mi (C + 14) = i ∧ (∀ x, N ≤ x → x ≠ C + 14 → (x < C + 34 ∨ C + 42 ≤ x) → mi x = mA x) ∧
    BitInv W N mA mi (Dn mA g i) T
theorem cl_2W {W : ℕ} (hW : 8 ≤ W) : 2 * W < 2 ^ W := by
  induction W, hW using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    have : 2 ≤ 2 ^ n := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ n by omega))
    omega
section wbn
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem wp_wbN1 (hL : LenOK G) (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W)
    (hTW : E.det dTW % 2 ^ E.W = E.W) {mm : ℕ → ℕ} {r nb : ℕ}
    (h38 : mm (cfgOf E + 38) = r) (h39 : mm (cfgOf E + 39) = nb) (hr : r < E.W) (hnb : nb < E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c, c ≤ 60 → Q c (Function.update mm (cfgOf E + 40) (if E.W - r < nb then E.W - r else nb))) :
    WP G progs E wbN1 mm Q := by
  have hWl : E.W < 2 ^ E.W := cl_W_lt
  have e38 : (cR 38).eval E mm = r := by
    rw [cR_eval hW (by norm_num) hc, h38, Nat.mod_eq_of_lt (by omega)]
  have e39 : (cR 39).eval E mm = nb := by
    rw [cR_eval hW (by norm_num) hc, h39, Nat.mod_eq_of_lt (by omega)]
  have es : (Ex.sub wX (cR 38)).eval E mm = E.W - r := by
    simp only [Ex.eval, e38, wX_eval hW hTW]
    rw [show E.W + 2 ^ E.W - r = (E.W - r) + 2 ^ E.W by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  unfold wbN1
  refine wp_ite (by simp [Ex.depth, cR, cA, cX, wX]) ?_ ?_ hL
  · intro hcond
    have hlt : E.W - r < nb := by
      by_contra hn; apply hcond
      show (if (Ex.sub wX (cR 38)).eval E mm < (cR 39).eval E mm then 1 else 0) % 2 ^ E.W = 0
      simp only [es, e39, if_neg hn, Nat.zero_mod]
    refine wpS1 (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
      (cA_eval hW (by norm_num) hc mm) (V := E.W - r) es ?_
    have := hQ (((Ex.lt (Ex.sub wX (cR 38)) (cR 39))).size + 1 +
      ((cA 40).size + (Ex.sub wX (cR 38)).size + 1) + 1) (by simp [Ex.size, cR, cA, cX, wX])
    rwa [if_pos hlt] at this
  · intro hcond
    have hlt : ¬ E.W - r < nb := by
      intro hn
      change (if (Ex.sub wX (cR 38)).eval E mm < (cR 39).eval E mm then 1 else 0) % 2 ^ E.W = 0 at hcond
      simp only [es, e39, if_pos hn, Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)] at hcond
      omega
    refine wpS1 (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
      (cA_eval hW (by norm_num) hc mm) (V := nb) e39 ?_
    have := hQ (((Ex.lt (Ex.sub wX (cR 38)) (cR 39))).size + 1 +
      ((cA 40).size + (cR 39).size + 1)) (by simp [Ex.size, cR, cA, cX, wX])
    rwa [if_neg hlt] at this
theorem wp_wbSpill (hL : LenOK G) (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W)
    (hTW : E.det dTW % 2 ^ E.W = E.W) {mm : ℕ → ℕ} {v q r nb n1 o2 : ℕ}
    (h35 : mm (cfgOf E + 35) = v) (h37 : mm (cfgOf E + 37) = q) (h38 : mm (cfgOf E + 38) = r)
    (h39 : mm (cfgOf E + 39) = nb) (h40 : mm (cfgOf E + 40) = n1)
    (hn1 : n1 = if E.W - r < nb then E.W - r else nb)
    (hq1 : mm (q + 1) = o2) (ho2 : E.W < r + nb → o2 < 2 ^ E.W) (hv : v < 2 ^ E.W) (hr : r < E.W) (hnb : nb < E.W)
    (hqC : q + 1 < cfgOf E)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ1 : E.W < r + nb → ∀ c, c ≤ 200 → Q c (Function.update
      (Function.update mm (cfgOf E + 41) (r + nb - E.W)) (q + 1) (updV o2 (v / 2 ^ n1) 0 (r + nb - E.W))))
    (hQ2 : ¬ E.W < r + nb → ∀ c, c ≤ 200 → Q c mm) :
    WP G progs E wbSpill mm Q := by
  have hWl : E.W < 2 ^ E.W := cl_W_lt
  have h2W : 2 * E.W < 2 ^ E.W := cl_2W hW
  have hR : ∀ k, k < 64 → ∀ m', (cR k).eval E m' = m' (cfgOf E + k) % 2 ^ E.W :=
    fun k hk m' => cR_eval hW hk hc m'
  have e38 : (cR 38).eval E mm = r := by rw [hR 38 (by norm_num), h38, Nat.mod_eq_of_lt (by omega)]
  have e39 : (cR 39).eval E mm = nb := by rw [hR 39 (by norm_num), h39, Nat.mod_eq_of_lt (by omega)]
  have ead : (Ex.add (cR 38) (cR 39)).eval E mm = r + nb := by
    rw [show (Ex.add (cR 38) (cR 39)).eval E mm = ((cR 38).eval E mm + (cR 39).eval E mm) % 2 ^ E.W
      from rfl, e38, e39]; exact Nat.mod_eq_of_lt (by omega)
  unfold wbSpill
  refine wp_ite (by simp [Ex.depth, cR, cA, cX, wX]) ?_ ?_ hL
  · intro hcond
    have hlt : E.W < r + nb := by
      by_contra hn; apply hcond
      show (if wX.eval E mm < (Ex.add (cR 38) (cR 39)).eval E mm then 1 else 0) % 2 ^ E.W = 0
      simp only [ead, wX_eval hW hTW, if_neg hn, Nat.zero_mod]
    have hn1' : n1 = E.W - r := by rw [hn1, if_pos (by omega)]
    refine wpS hL (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
      (cA_eval hW (by norm_num) hc mm) (V := r + nb - E.W) ?_ ?_
    · show ((Ex.add (cR 38) (cR 39)).eval E mm + 2 ^ E.W - wX.eval E mm) % 2 ^ E.W = _
      rw [ead, wX_eval hW hTW, show r + nb + 2 ^ E.W - E.W = (r + nb - E.W) + 2 ^ E.W by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    set mm' := Function.update mm (cfgOf E + 41) (r + nb - E.W) with hmm'
    have r37 : mm' (cfgOf E + 37) = q := by rw [hmm', Function.update_of_ne (by omega), h37]
    have r35 : mm' (cfgOf E + 35) = v := by rw [hmm', Function.update_of_ne (by omega), h35]
    have r40 : mm' (cfgOf E + 40) = n1 := by rw [hmm', Function.update_of_ne (by omega), h40]
    have r41 : mm' (cfgOf E + 41) = r + nb - E.W := by rw [hmm', Function.update_self]
    have rq1 : mm' (q + 1) = o2 := by rw [hmm', Function.update_of_ne (by omega), hq1]
    have hqW : q + 1 < 2 ^ E.W := by omega
    refine wpS1 (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, updX, cR, cA, cX, wX])
      (A := q + 1) (V := updV o2 (v / 2 ^ n1) 0 (r + nb - E.W)) ?_ ?_ ?_
    · simp only [Ex.eval, hR 37 (by norm_num), r37]
      rw [Nat.mod_eq_of_lt (show q < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega),
        Nat.mod_eq_of_lt hqW]
    · refine updX_eval ?_ ?_ ?_ ?_ (ho2 hlt) (lt_of_le_of_lt (Nat.div_le_self _ _) hv) (by omega) (by omega)
        (by omega)
      · simp only [Ex.eval, hR 37 (by norm_num), r37]
        rw [Nat.mod_eq_of_lt (show q < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega),
          Nat.mod_eq_of_lt hqW, rq1, Nat.mod_eq_of_lt (ho2 hlt)]
      · simp only [Ex.eval, hR 35 (by norm_num), hR 40 (by norm_num), r35, r40]
        rw [Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt (show n1 < 2 ^ E.W by omega)]
        exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hv)
      · simp [Ex.eval]
      · rw [hR 41 (by norm_num), r41, Nat.mod_eq_of_lt (by omega)]
    · exact hQ1 hlt _ (by simp [Ex.size, updX, cR, cA, cX, wX])
  · intro hcond
    have hlt : ¬ E.W < r + nb := by
      intro hn
      change (if wX.eval E mm < (Ex.add (cR 38) (cR 39)).eval E mm then 1 else 0) % 2 ^ E.W = 0 at hcond
      simp only [ead, wX_eval hW hTW, if_pos hn, Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)] at hcond
      omega
    refine wp_skip ?_
    exact hQ2 hlt _ (by simp [Ex.size, cR, cA, cX, wX])
end wbn
section wbsec
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem wp_wbBody (hL : LenOK G) (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W)
    (hTW : E.det dTW % 2 ^ E.W = E.W) {g : Cfg} {mA : ℕ → ℕ} {N cnt i : ℕ} {T : ℕ → ℕ}
    {mi : ℕ → ℕ}
    (h0 : mA (cfgOf E + 0) = g.Wc) (h2 : mA (cfgOf E + 2) = g.S) (h3 : mA (cfgOf E + 3) = g.pw)
    (h4 : mA (cfgOf E + 4) = g.bo) (h5 : mA (cfgOf E + 5) = g.Mb) (h11 : mA (cfgOf E + 11) = g.vsize)
    (hWc1 : 1 ≤ g.Wc) (hWc : g.Wc + 2 ≤ E.W) (htop : g.S + g.vsize + 2 * g.pw < 2 ^ E.W)
    (hNC : N + 2 ≤ cfgOf E) (hCS : cfgOf E + 64 ≤ g.S)
    (hpw : g.pw * g.Wc ≤ g.Mb + g.Wc - 1) (hbo : g.bo + g.Mb + g.Wc < 2 ^ E.W)
    (hblkN : g.bo + g.Mb ≤ N * E.W)
    (hi : i < cnt) (hcnt : cnt ≤ g.pw)
    (hlst : mA (g.lst i) < g.pw)
    (hval : mA (g.S + mA (g.lst i)) < 2 ^ g.Wc)
    (hbits : ∀ b < clNb g (mA (g.lst i)),
      mA (g.S + mA (g.lst i)) / 2 ^ b % 2 = T (g.bo + mA (g.lst i) * g.Wc + b))
    (hinv : WbInv (cfgOf E) N E.W mA g T i mi)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ 800 → WbInv (cfgOf E) N E.W mA g T (i + 1) m' → Q c m') :
    WP G progs E wbBody mi Q := by
  obtain ⟨hi14, hfr, hbit⟩ := hinv
  set C := cfgOf E with hC
  have hR : ∀ k, k < 64 → ∀ m', (cR k).eval E m' = m' (C + k) % 2 ^ E.W :=
    fun k hk m' => cR_eval hW hk hc m'
  have hA : ∀ k, k < 64 → ∀ m', (cA k).eval E m' = C + k := fun k hk m' => cA_eval hW hk hc m'
  have hWX : ∀ m', wX.eval E m' = E.W := fun m' => wX_eval hW hTW m'
  have hWl : E.W < 2 ^ E.W := cl_W_lt
  have hW0 : 0 < E.W := by omega
  have hWcW : 2 ^ g.Wc < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  set a := mA (g.lst i) with ha
  set v := mA (g.S + a) with hv
  have hmul : (a + 1) * g.Wc ≤ g.pw * g.Wc := Nat.mul_le_mul_right _ hlst
  rw [Nat.succ_mul] at hmul
  have haMb : a * g.Wc < g.Mb := by omega
  set p0 := g.bo + a * g.Wc with hp0
  set nb := clNb g a with hnb
  have hnb1 : 1 ≤ nb ∧ nb ≤ g.Wc ∧ a * g.Wc + nb ≤ g.Mb := by
    simp only [hnb, clNb]; split_ifs <;> omega
  have hp0lt : p0 < 2 ^ E.W := by omega
  set q := p0 / E.W with hq
  set r := p0 % E.W with hr
  have hrW : r < E.W := Nat.mod_lt _ hW0
  have hqr : q * E.W + r = p0 := by rw [mul_comm]; exact Nat.div_add_mod p0 E.W
  have hqN : q < N := by
    have : q * E.W < N * E.W := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hqC : q + 1 < C := by omega
  have hglst : g.lst i = g.S + g.vsize + g.pw + i := rfl
  have rmi : ∀ x, N ≤ x → x ≠ C + 14 → (x < C + 34 ∨ C + 42 ≤ x) → mi x = mA x := hfr
  have r0 : mi (C + 0) = g.Wc := by rw [rmi _ (by omega) (by omega) (by omega), h0]
  have r2 : mi (C + 2) = g.S := by rw [rmi _ (by omega) (by omega) (by omega), h2]
  have r3 : mi (C + 3) = g.pw := by rw [rmi _ (by omega) (by omega) (by omega), h3]
  have r4 : mi (C + 4) = g.bo := by rw [rmi _ (by omega) (by omega) (by omega), h4]
  have r5 : mi (C + 5) = g.Mb := by rw [rmi _ (by omega) (by omega) (by omega), h5]
  have r11 : mi (C + 11) = g.vsize := by rw [rmi _ (by omega) (by omega) (by omega), h11]
  have rl : mi (g.lst i) = a := by rw [rmi _ (by omega) (by omega) (by omega)]
  have rv : mi (g.S + a) = v := by rw [rmi _ (by omega) (by omega) (by omega)]
  have hvW : v < 2 ^ E.W := by omega
  have hiW : i < 2 ^ E.W := by omega
  unfold wbBody
  refine wpS hL (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX]) (hA 34 (by norm_num) mi)
    (V := a) ?_ ?_
  · simp only [Ex.eval, hR 2 (by norm_num), hR 11 (by norm_num), hR 3 (by norm_num), hR 14 (by norm_num),
      r2, r11, r3, hi14]
    rw [Nat.mod_eq_of_lt (show g.S < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show g.vsize < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show g.S + g.vsize < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show g.pw < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show g.S + g.vsize + g.pw < 2 ^ E.W by omega), Nat.mod_eq_of_lt hiW,
      Nat.mod_eq_of_lt (show g.S + g.vsize + g.pw + i < 2 ^ E.W by omega), ← hglst, rl,
      Nat.mod_eq_of_lt (show a < 2 ^ E.W by omega)]
  refine wpS hL (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX]) (hA 35 (by norm_num) _)
    (V := v) ?_ ?_
  · simp only [Ex.eval, hR 2 (by norm_num), hR 34 (by norm_num)]
    simp (disch := omega) only [Function.update_of_ne, Function.update_self, r2]
    rw [Nat.mod_eq_of_lt (show g.S < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show a < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show g.S + a < 2 ^ E.W by omega)]
    simp (disch := omega) only [Function.update_of_ne, rv]
    exact Nat.mod_eq_of_lt hvW
  refine wpS hL (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX]) (hA 36 (by norm_num) _)
    (V := p0) ?_ ?_
  · simp only [Ex.eval, hR 4 (by norm_num), hR 34 (by norm_num), hR 0 (by norm_num)]
    simp (disch := omega) only [Function.update_of_ne, Function.update_self, r4, r0]
    rw [Nat.mod_eq_of_lt (show g.bo < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show a < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show g.Wc < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show a * g.Wc < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt hp0lt]
  refine wpS hL (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
    (hA 37 (by norm_num) _) (V := q) ?_ ?_
  · simp only [Ex.eval, hR 36 (by norm_num), hWX, Function.update_self, Nat.mod_eq_of_lt hp0lt]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hp0lt)
  refine wpS hL (by simp [Ex.depth, cR, cA, cX, wX]) (by simp [Ex.depth, cR, cA, cX, wX])
    (hA 38 (by norm_num) _) (V := r) ?_ ?_
  · simp only [Ex.eval, hR 36 (by norm_num), hWX]
    rw [Function.update_of_ne (by omega), Function.update_self, Nat.mod_eq_of_lt hp0lt]
    exact Nat.mod_eq_of_lt (by omega)
  refine wp_seq ?_ hL
  refine wp_vNb hL hW hc (Wc := g.Wc) (Mb := g.Mb) (av := a) ?_ ?_ ?_ (by omega) (by omega) (by omega) ?_
  · simp (disch := omega) only [Function.update_of_ne]; exact r0
  · simp (disch := omega) only [Function.update_of_ne]; exact r5
  · rw [← hC]; simp (disch := omega) only [Function.update_of_ne, Function.update_self]
  intro c1 nb' hc1 hnb'
  have hnbe : nb' = nb := by rw [hnb', hnb]; rfl
  subst hnbe
  rw [← hC]
  set M5 := Function.update (Function.update (Function.update (Function.update (Function.update mi
    (C + 34) a) (C + 35) v) (C + 36) p0) (C + 37) q) (C + 38) r with hM5
  have M5o : ∀ x, x ≠ C + 34 → x ≠ C + 35 → x ≠ C + 36 → x ≠ C + 37 → x ≠ C + 38 → M5 x = mi x := by
    intro x h1 h2 h3 h4 h5
    simp only [hM5, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
      Function.update_of_ne h4, Function.update_of_ne h5]
  have M5_35 : M5 (C + 35) = v := by simp (disch := omega) only [hM5, Function.update_of_ne, Function.update_self]
  have M5_37 : M5 (C + 37) = q := by simp (disch := omega) only [hM5, Function.update_of_ne, Function.update_self]
  have M5_38 : M5 (C + 38) = r := by simp (disch := omega) only [hM5, Function.update_of_ne, Function.update_self]
  refine wp_seq ?_ hL
  refine wp_wbN1 hL hW hc hTW (r := r) (nb := nb) ?_ ?_ hrW (by omega) ?_
  · rw [← hC, Function.update_of_ne (by omega), M5_38]
  · rw [← hC, Function.update_self]
  intro c2 hc2
  rw [← hC]
  set n1 := (if E.W - r < nb then E.W - r else nb) with hn1
  have hn1le : n1 ≤ nb ∧ r + n1 ≤ E.W := by simp only [hn1]; split_ifs <;> omega
  set M7 := Function.update (Function.update M5 (C + 39) nb) (C + 40) n1 with hM7
  have M7o : ∀ x, x ≠ C + 39 → x ≠ C + 40 → M7 x = M5 x := by
    intro x h1 h2; simp only [hM7, Function.update_of_ne h1, Function.update_of_ne h2]
  have M7q : M7 q = mi q := by rw [M7o q (by omega) (by omega), M5o q (by omega) (by omega) (by omega) (by omega) (by omega)]
  have hmiq : mi q < 2 ^ E.W := (hbit q hqN).1
  have eM : ∀ (e : Ex) (mm : ℕ → ℕ), (Ex.m e).eval E mm = mm (e.eval E mm) % 2 ^ E.W := fun _ _ => rfl
  have e37 : (cR 37).eval E M7 = q := by
    rw [hR 37 (by norm_num), M7o _ (by omega) (by omega), M5_37]; exact Nat.mod_eq_of_lt (by omega)
  refine wpS hL (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, updX, cR, cA, cX]) e37
    (V := updV (mi q) v r n1) ?_ ?_
  · refine updX_eval ?_ ?_ ?_ ?_ hmiq hvW hn1le.2 hrW (by omega)
    · rw [eM, e37, M7q, Nat.mod_eq_of_lt hmiq]
    · rw [hR 35 (by norm_num), M7o _ (by omega) (by omega), M5_35, Nat.mod_eq_of_lt hvW]
    · rw [hR 38 (by norm_num), M7o _ (by omega) (by omega), M5_38, Nat.mod_eq_of_lt (by omega)]
    · rw [hR 40 (by norm_num), hM7, Function.update_self, Nat.mod_eq_of_lt (by omega)]
  set M8 := Function.update M7 q (updV (mi q) v r n1) with hM8
  have M8o : ∀ x, x ≠ q → M8 x = M7 x := fun x h => by rw [hM8, Function.update_of_ne h]
  have fin : ∀ (M9 : ℕ → ℕ) (D : ℕ → Prop), M9 (C + 14) = i →
      (∀ x, N ≤ x → x ≠ C + 14 → (x < C + 34 ∨ C + 42 ≤ x) → M9 x = mA x) →
      BitInv E.W N mA M9 D T → (∀ p, D p ↔ Dn mA g (i + 1) p) →
      ∀ Q'' : ℕ → (ℕ → ℕ) → Prop, (∀ c m', c ≤ 20 → WbInv C N E.W mA g T (i + 1) m' → Q'' c m') →
      WP G progs E (.store (cA 14) (.add (cR 14) (.c 1))) M9 Q'' := by
    intro M9 D h14 hfr9 hb9 hD Q'' hQ''
    refine wpS1 (by simp [Ex.depth, cR, cA, cX]) (by simp [Ex.depth, cR, cA, cX]) (hA 14 (by norm_num) M9)
      (V := i + 1) ?_ ?_
    · rw [show (Ex.add (cR 14) (.c 1)).eval E M9 = ((cR 14).eval E M9 + (Ex.c 1).eval E M9) % 2 ^ E.W
        from rfl, hR 14 (by norm_num), h14]
      simp only [Ex.eval]
      rw [Nat.mod_eq_of_lt hiW, Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), Nat.mod_eq_of_lt (by omega)]
    · refine hQ'' _ _ (by simp [Ex.size, cR, cA, cX]) ⟨Function.update_self _ _ _, ?_, ?_⟩
      · intro x h1 h2 h3; rw [Function.update_of_ne h2]; exact hfr9 x h1 h2 h3
      · exact (hb9.frame (fun x hx => Function.update_of_ne (by omega) _ _)).congr hD
  have B1 : BitInv E.W N mA M7 (Dn mA g i) T := hbit.frame (fun x hx => by
    rw [M7o _ (by omega) (by omega), M5o _ (by omega) (by omega) (by omega) (by omega) (by omega)])
  have B2 := B1.write (x0 := q) (r := r) (n := n1) (w := v) hqN hn1le.2 (fun b hb => by
    rw [hqr]; exact hbits b (by omega))
  rw [M7q, ← hM8] at B2
  have M8o' : ∀ x, x ≠ q → x ≠ C + 39 → x ≠ C + 40 → x ≠ C + 34 → x ≠ C + 35 → x ≠ C + 36 →
      x ≠ C + 37 → x ≠ C + 38 → M8 x = mi x := by
    intro x h1 h2 h3 h4 h5 h6 h7 h8
    rw [M8o x h1, M7o x h2 h3, M5o x h4 h5 h6 h7 h8]
  have M8_14 : M8 (C + 14) = i := by
    rw [M8o' _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hi14]
  refine wp_seq ?_ hL
  refine wp_wbSpill hL hW hc hTW (v := v) (q := q) (r := r) (nb := nb) (n1 := n1) (o2 := mi (q + 1))
    ?_ ?_ ?_ ?_ ?_ hn1 ?_ ?_ hvW hrW (by omega) (by omega) ?_ ?_
  · rw [← hC, M8o _ (by omega), M7o _ (by omega) (by omega), M5_35]
  · rw [← hC, M8o _ (by omega), M7o _ (by omega) (by omega), M5_37]
  · rw [← hC, M8o _ (by omega), M7o _ (by omega) (by omega), M5_38]
  · rw [← hC, M8o _ (by omega), hM7, Function.update_of_ne (by omega), Function.update_self]
  · rw [← hC, M8o _ (by omega), hM7, Function.update_self]
  · rw [M8o _ (by omega), M7o _ (by omega) (by omega), M5o _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  · intro hsp
    have hq1N : q + 1 < N := by
      have : (q + 1) * E.W < N * E.W := by rw [Nat.succ_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    exact (hbit (q + 1) hq1N).1
  · intro hsp c3 hc3
    have hn1e : n1 = E.W - r := by rw [hn1, if_pos (by omega)]
    have hq1N : q + 1 < N := by
      have : (q + 1) * E.W < N * E.W := by rw [Nat.succ_mul]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hsm : (q + 1) * E.W = q * E.W + E.W := Nat.succ_mul _ _
    rw [← hC]
    have B3 : BitInv E.W N mA (Function.update M8 (C + 41) (r + nb - E.W))
        (fun p => Dn mA g i p ∨ (q * E.W + r ≤ p ∧ p < q * E.W + r + n1)) T :=
      B2.frame (fun x hx => Function.update_of_ne (by omega) _ _)
    have hM8q1 : Function.update M8 (C + 41) (r + nb - E.W) (q + 1) = mi (q + 1) := by
      rw [Function.update_of_ne (by omega),
        M8o' _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have B4 := B3.write (x0 := q + 1) (r := 0) (n := r + nb - E.W) (w := v / 2 ^ n1) hq1N (by omega)
      (fun b hb => by
        rw [Nat.div_div_eq_div_mul, ← pow_add, hbits (n1 + b) (by omega)]
        congr 1; omega)
    rw [hM8q1] at B4
    refine fin _ _ ?_ ?_ B4 ?_ _ (fun c m' hc' hinv' => hQ _ _ ?_ hinv')
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), M8_14]
    · intro x h1 h2 h3
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        M8o' x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hfr x h1 h2 h3
    · intro p
      rw [Dn_succ, ← ha]
      constructor
      · rintro ((h | h) | h)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, by omega⟩
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro (h | h)
        · exact Or.inl (Or.inl h)
        · by_cases hp : p < q * E.W + r + n1
          · exact Or.inl (Or.inr ⟨by omega, hp⟩)
          · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Ex.size, cR, cA, cX, wX, updX]; omega
  · intro hsp c3 hc3
    have hn1e : n1 = nb := by rw [hn1, if_neg (by omega)]
    refine fin _ _ M8_14 ?_ B2 ?_ _ (fun c m' hc' hinv' => hQ _ _ ?_ hinv')
    · intro x h1 h2 h3
      rw [M8o' x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hfr x h1 h2 h3
    · intro p
      rw [Dn_succ, ← ha]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, by omega⟩
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr ⟨by omega, by omega⟩
    · simp only [Ex.size, cR, cA, cX, wX, updX]; omega
end wbsec
section wbl
variable {G : EmuGen} {progs : List Program} {E : RAMEnv}
theorem wp_wbLoop (hL : LenOK G) (hW : 8 ≤ E.W) (hc : cfgOf E + 64 < 2 ^ E.W)
    (hTW : E.det dTW % 2 ^ E.W = E.W) {g : Cfg} {mA : ℕ → ℕ} {N cnt : ℕ} {T : ℕ → ℕ}
    (h0 : mA (cfgOf E + 0) = g.Wc) (h2 : mA (cfgOf E + 2) = g.S) (h3 : mA (cfgOf E + 3) = g.pw)
    (h4 : mA (cfgOf E + 4) = g.bo) (h5 : mA (cfgOf E + 5) = g.Mb) (h11 : mA (cfgOf E + 11) = g.vsize)
    (h33 : mA (cfgOf E + 33) = cnt)
    (hWc1 : 1 ≤ g.Wc) (hWc : g.Wc + 2 ≤ E.W) (htop : g.S + g.vsize + 2 * g.pw < 2 ^ E.W)
    (hNC : N + 2 ≤ cfgOf E) (hCS : cfgOf E + 64 ≤ g.S)
    (hpw : g.pw * g.Wc ≤ g.Mb + g.Wc - 1) (hbo : g.bo + g.Mb + g.Wc < 2 ^ E.W)
    (hblkN : g.bo + g.Mb ≤ N * E.W) (hcnt : cnt ≤ g.pw)
    (hlst : ∀ l < cnt, mA (g.lst l) < g.pw)
    (hval : ∀ l < cnt, mA (g.S + mA (g.lst l)) < 2 ^ g.Wc)
    (hbits : ∀ l < cnt, ∀ b < clNb g (mA (g.lst l)),
      mA (g.S + mA (g.lst l)) / 2 ^ b % 2 = T (g.bo + mA (g.lst l) * g.Wc + b)) :
    ∀ d i, cnt - i = d → i ≤ cnt → ∀ mi : ℕ → ℕ, WbInv (cfgOf E) N E.W mA g T i mi →
      ∀ {Q : ℕ → (ℕ → ℕ) → Prop}, (∀ c m', c ≤ 1000 * d + 50 → WbInv (cfgOf E) N E.W mA g T cnt m' → Q c m') →
      WP G progs E wbLoop mi Q := by
  have hR : ∀ k, k < 64 → ∀ m', (cR k).eval E m' = m' (cfgOf E + k) % 2 ^ E.W :=
    fun k hk m' => cR_eval hW hk hc m'
  have hcW : cnt < 2 ^ E.W := by omega
  intro d
  induction d with
  | zero =>
    intro i hd hi mi hinv Q hQ
    have hi' : i = cnt := by omega
    subst hi'
    refine wp_loop (by simp [Ex.depth, cR, cA, cX]) ?_ (fun h => absurd ?_ h) hL
    · intro _; refine hQ _ _ ?_ hinv; simp [Ex.size, cR, cA, cX]
    · have e14 : (cR 14).eval E mi = i := by rw [hR 14 (by norm_num), hinv.1, Nat.mod_eq_of_lt hcW]
      have e33 : (cR 33).eval E mi = i := by
        rw [hR 33 (by norm_num), hinv.2.1 _ (by omega) (by omega) (by omega), h33, Nat.mod_eq_of_lt hcW]
      show (if (cR 14).eval E mi < (cR 33).eval E mi then 1 else 0) % 2 ^ E.W = 0
      simp only [e14, e33, lt_irrefl, if_false, Nat.zero_mod]
  | succ d ih =>
    intro i hd hi mi hinv Q hQ
    have hil : i < cnt := by omega
    have e14 : (cR 14).eval E mi = i := by rw [hR 14 (by norm_num), hinv.1, Nat.mod_eq_of_lt (by omega)]
    have e33 : (cR 33).eval E mi = cnt := by
      rw [hR 33 (by norm_num), hinv.2.1 _ (by omega) (by omega) (by omega), h33, Nat.mod_eq_of_lt hcW]
    refine wp_loop (by simp [Ex.depth, cR, cA, cX]) (fun h => absurd h ?_) ?_ hL
    · show ¬ (if (cR 14).eval E mi < (cR 33).eval E mi then 1 else 0) % 2 ^ E.W = 0
      simp only [e14, e33, if_pos hil]
      rw [Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)]; omega
    intro _
    refine wp_wbBody hL hW hc hTW h0 h2 h3 h4 h5 h11 hWc1 hWc htop hNC hCS hpw hbo hblkN hil hcnt
      (hlst i hil) (hval i hil) (hbits i hil) hinv ?_
    intro c m' hc' hinv'
    exact ih (i + 1) (by omega) (by omega) m' hinv' (fun c2 m2 hc2 hinv2 =>
      hQ _ _ (by simp only [Ex.size, cR, cA, cX]; omega) hinv2)
end wbl
theorem blk_add_bit {M Mb bo : ℕ} (y : Fin M → ZMod 2) (Hv : Fin Mb → ZMod 2) (hblk : bo + Mb ≤ M)
    (q : ℕ) (hq : q < Mb) :
    (blockOf y bo Mb + Hv) ⟨q, hq⟩ = (y + embedBlock (M := M) bo Hv) ⟨bo + q, by omega⟩ := by
  simp only [Pi.add_apply, blockOf, embedBlock]
  rw [dif_pos (show bo + q < M by omega), dif_pos (show bo ≤ bo + q ∧ bo + q < bo + Mb by omega)]
  congr 2; ext; simp
def Tbit {M : ℕ} (y' : Fin M → ZMod 2) (p : ℕ) : ℕ := if h : p < M then (y' ⟨p, h⟩).val else 0
theorem touched_bits {M Mb bo Wc : ℕ} (hWc : 0 < Wc) (y : Fin M → ZMod 2) (Hv : Fin Mb → ZMod 2)
    (hblk : bo + Mb ≤ M) (a b : ℕ) (hb : b < Wc) (hab : a * Wc + b < Mb) :
    packMem Wc (blockOf y bo Mb + Hv) a / 2 ^ b % 2 = Tbit (y + embedBlock (M := M) bo Hv) (bo + a * Wc + b) := by
  rw [cl_packMem_bit Wc hWc _ _ _ hb]
  unfold clBit Tbit
  rw [dif_pos hab, dif_pos (show bo + a * Wc + b < M by omega), blk_add_bit y Hv hblk _ hab]
  first | (simp only [Nat.add_assoc]; done) | (congr 2; apply Fin.ext; simp only; omega) | (congr 1; apply Fin.ext; simp only; omega) | (congr 3; apply Fin.ext; simp only; omega)
theorem untouched_zero {Mb Wc : ℕ} (hWc : 0 < Wc) (blk Hv : Fin Mb → ZMod 2) (a : ℕ)
    (h : packMem Wc blk a = packMem Wc (blk + Hv) a) (b : ℕ) (hb : b < Wc) (hab : a * Wc + b < Mb) :
    Hv ⟨a * Wc + b, hab⟩ = 0 := by
  have h1 := cl_packMem_bit Wc hWc blk a b hb
  have h2 := cl_packMem_bit Wc hWc (blk + Hv) a b hb
  rw [h] at h1
  rw [h1] at h2
  unfold clBit at h2
  rw [dif_pos hab, dif_pos hab] at h2
  have h3 := ZMod.val_injective 2 h2
  simp only [Pi.add_apply] at h3
  have : blk ⟨a * Wc + b, hab⟩ + Hv ⟨a * Wc + b, hab⟩ - blk ⟨a * Wc + b, hab⟩ = 0 := by
    rw [← h3]; ring
  simpa using this
theorem clNb_lt {g : Cfg} {a b : ℕ} (h : b < clNb g a) : b < g.Wc ∧ a * g.Wc + b < g.Mb := by
  unfold clNb at h; split_ifs at h <;> omega
theorem lt_clNb {g : Cfg} {a b : ℕ} (h1 : b < g.Wc) (h2 : a * g.Wc + b < g.Mb) : b < clNb g a := by
  unfold clNb; split_ifs <;> omega
def L1t (κ : Ex) : List (ℕ × Ex) :=
  [(13, tbX κ), (17, .c 0), (18, .c 0), (19, .c 0), (20, .c 0), (21, .c 0),
    (22, .c 0), (23, .c 0), (24, .c 0), (25, .c 0), (26, .c 0), (27, .c 0), (28, .c 0), (29, .c 0),
    (30, .c 0), (31, .c 0)]
def f1t (tb : ℕ) (i : ℕ) : ℕ := if i = 13 then tb else 0
def wbSt : St := .seq (.store (cA 14) (.c 0)) wbLoop
def togCall (κ row : Ex) (k : ℕ) : St :=
  .seq (.store (cA 16) row) (stList (L1t κ) (stList (L2 tFuelUp)
    (.seq fpSt (.seq (.emu k dCfg) wbSt))))
theorem wp_togCall {G : EmuGen} {progs : List Program} {E : RAMEnv} (hG : EmuOK G)
    {κ row : Ex} {k : ℕ} (hκ : κ.depth ≤ 8) (hrow : row.depth ≤ 8)
    {M : ℕ} {m : ℕ → ℕ} (hctx : CallCtx E M m) (y : Fin M → ZMod 2)
    (hy : ∀ a < wordsOf E.W M, m a = packMem E.W y a)
    (htpl : TplOK E M m (tplAt E.det (κ.eval E m)))
    (Ec : RAMEnv) (hag : TplAgree E Ec (tplAt E.det (κ.eval E m)))
    (hEcW : Ec.W = (tplAt E.det (κ.eval E m)).Wc)
    {N : ℕ} (H : (Fin N → ZMod 2) →ₗ[ZMod 2] (Fin (tplAt E.det (κ.eval E m)).Mb → ZMod 2))
    (htog : TogglesWithin (progs.getD k []) Ec H ((tplAt E.det (κ.eval E m)).fuelUp : ℝ))
    (j : Fin N) (hj : row.eval E m = j.val) (hjW : j.val ≤ 2 ^ (tplAt E.det (κ.eval E m)).Wc)
    (hκI : CfgIndep E κ m) (hsz : κ.size + row.size ≤ 500)
    (hκa : E.det dTpl + 16 * κ.eval E m + 16 ≤ 2 ^ E.W)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', (∀ a < wordsOf E.W M,
        m' a = packMem E.W (y + embedBlock (tplAt E.det (κ.eval E m)).bo (H (Pi.single j 1))) a) →
      m' (fpCell E) = m (fpCell E) + (tplAt E.det (κ.eval E m)).RS →
      Fresh m' (m (fpCell E) + (tplAt E.det (κ.eval E m)).RS) →
      (∀ x, wordsOf E.W M ≤ x → x < m (fpCell E) → (x < cfgOf E ∨ cfgOf E + 64 ≤ x) →
        x ≠ fpCell E → m' x = m x) →
      c ≤ callK * ((tplAt E.det (κ.eval E m)).fuelUp + 1) → Q c m') :
    WP G progs E (togCall κ row k) m Q := by
  have hLen := hG.1
  have e0 : E.det (E.det dTpl + 16 * κ.eval E m + 0) = (tplAt E.det (κ.eval E m)).Wc := rfl
  have e1 : E.det (E.det dTpl + 16 * κ.eval E m + tFuelUp) = (tplAt E.det (κ.eval E m)).fuelUp := rfl
  have e3 : E.det (E.det dTpl + 16 * κ.eval E m + 3) = (tplAt E.det (κ.eval E m)).pw := rfl
  have e4 : E.det (E.det dTpl + 16 * κ.eval E m + 4) = (tplAt E.det (κ.eval E m)).bo := rfl
  have e5 : E.det (E.det dTpl + 16 * κ.eval E m + 5) = (tplAt E.det (κ.eval E m)).Mb := rfl
  have e6 : E.det (E.det dTpl + 16 * κ.eval E m + 6) = (tplAt E.det (κ.eval E m)).detBase := rfl
  have e7 : E.det (E.det dTpl + 16 * κ.eval E m + 7) = (tplAt E.det (κ.eval E m)).permOff := rfl
  have e8 : E.det (E.det dTpl + 16 * κ.eval E m + 8) = (tplAt E.det (κ.eval E m)).permCnt := rfl
  have e9 : E.det (E.det dTpl + 16 * κ.eval E m + 9) = (tplAt E.det (κ.eval E m)).coeffOff := rfl
  have e10 : E.det (E.det dTpl + 16 * κ.eval E m + 10) = (tplAt E.det (κ.eval E m)).coeffCnt := rfl
  have e11 : E.det (E.det dTpl + 16 * κ.eval E m + 11) = (tplAt E.det (κ.eval E m)).vsize := rfl
  have e12 : E.det (E.det dTpl + 16 * κ.eval E m + tRS) = (tplAt E.det (κ.eval E m)).RS := rfl
  generalize htdef : tplAt E.det (κ.eval E m) = t at *
  obtain ⟨hW, hcfgeq, hpay, hfpge, hfresh, hMlt, hTW⟩ := hctx
  obtain ⟨tWc1, tWcle, tvs, tRSge, troom, ⟨tfd, tfu⟩, tdet, tperm, tcoeff, tpwle, tpweq, tblk⟩ := htpl
  set C := cfgOf E with hC
  set κv := κ.eval E m with hκv
  set fp := m (fpCell E) with hfp
  set tb := E.det dTpl + 16 * κv with htb
  set jv := j.val with hjv
  set NW := wordsOf E.W M with hNW
  have hfpc : fpCell E = vbOf E + 2 := rfl
  have hc : C + 64 < 2 ^ E.W := by omega
  have hCfp : C + 64 ≤ fp := by omega
  have hfpC : fpCell E < C := by omega
  have hW2 : E.W < 2 ^ E.W := cl_W_lt
  have hmul1 := wordsOf_mul_ge t.Wc t.Mb tWc1
  have hmul2 := wordsOf_mul_le t.Wc t.Mb tWc1
  rw [← tpweq] at hmul1 hmul2
  have hWcW : 2 ^ t.Wc < 2 ^ E.W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hjv : jv < 2 ^ E.W := by omega
  set m1 := Function.update m (C + 16) jv with hm1
  have hm1o : ∀ x, (x < C ∨ C + 64 ≤ x) → m1 x = m x := fun x hx => by
    rw [hm1, Function.update_of_ne (by omega)]
  set idx1 := (L1t κ).map Prod.fst with hidx1
  set m2 := updL C idx1 (f1t tb) m1 with hm2
  have hi1 : ∀ j ∈ idx1, j < 64 := by intro j hj; simp [hidx1, L1t] at hj; omega
  set idx2 := (L2 tFuelUp).map Prod.fst with hidx2
  have hi2 : ∀ j ∈ idx2, j < 64 := by intro j hj; simp [hidx2, L2] at hj; omega
  set m3 := updL C idx2 (f2 E tFuelUp tb fp) m2 with hm3
  have hm3o : ∀ x, (x < C ∨ C + 64 ≤ x) → m3 x = m x := fun x hx => by
    rw [hm3, updL_out hi2 hx, hm2, updL_out hi1 hx, hm1o x hx]
  set m6 := Function.update m3 (fpCell E) (fp + t.RS) with hm6
  have m3c : ∀ i, i ∉ idx2 → m3 (C + i) = m2 (C + i) := fun i h => updL_nin h
  have m3f : ∀ i ∈ idx2, m3 (C + i) = f2 E tFuelUp tb fp i := fun i h => updL_in h
  have m2f : ∀ i ∈ idx1, m2 (C + i) = f1t tb i := fun i h => updL_in h
  have m2c : ∀ i, i ∉ idx1 → m2 (C + i) = m1 (C + i) := fun i h => updL_nin h
  have m6c : ∀ i, i < 64 → m6 (C + i) = m3 (C + i) := by
    intro i hi
    rw [hm6, Function.update_of_ne (by omega)]
  have m6o : ∀ x, (x < C ∨ C + 64 ≤ x) → x ≠ fpCell E → m6 x = m x := by
    intro x hx hne
    rw [hm6, Function.update_of_ne hne, hm3o x hx]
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
  have mem2 : ∀ i ∈ idx2, m6 (C + i) = f2 E tFuelUp tb fp i := fun i h => by
    rw [m6c i (hi2 i h), m3f i h]
  have fq : ∀ i ∈ idx2, i ≠ 1 → i ≠ 2 → i ≠ 12 → m6 (C + i) = E.det (tb + i) % 2 ^ E.W := by
    intro i hi a b c; rw [mem2 i hi]; simp only [f2, if_neg a, if_neg b, if_neg c]
  have c0 : m6 C = t.Wc := by
    have := fq 0 (by simp [hidx2, L2]) (by norm_num) (by norm_num) (by norm_num)
    exact (this.trans (by rw [e0]; exact Nat.mod_eq_of_lt bWc) : m6 (C + 0) = t.Wc)
  have c1 : m6 (C + 1) = t.fuelUp := by
    rw [mem2 1 (by simp [hidx2, L2])]; simp only [f2, if_pos rfl]; rw [e1]; exact Nat.mod_eq_of_lt tfu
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
    rw [m6c 13 (by norm_num), m3c 13 (by simp [hidx2, L2]), m2f 13 (by simp [hidx1, L1t])]
    simp [f1t]
  have creg : ∀ i < 16, m6 (C + 16 + i) = if i = 0 then jv else 0 := by
    intro i hi
    rw [show C + 16 + i = C + (16 + i) by ring, m6c _ (by omega),
      m3c _ (by simp [hidx2, L2]; omega)]
    by_cases h0 : i = 0
    · subst h0; rw [m2c _ (by simp [hidx1, L1t]), hm1, Function.update_self]; simp
    · rw [m2f _ (by simp [hidx1, L1t]; omega)]
      simp only [f1t]
      split_ifs <;> omega
  have hg : readCfg m6 C = tplCfg t fp t.fuelUp := by
    simp only [readCfg, tplCfg, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11]
  have m3e : ∀ i, i < 64 → m3 (C + i) = m6 (C + i) := fun i h1 => (m6c i h1).symm
  have hm2fp : m2 (fpCell E) = fp := by
    rw [hm2, updL_out hi1 (Or.inl hfpC), hm1o _ (Or.inl hfpC)]
  set blk : Fin t.Mb → ZMod 2 := blockOf y t.bo t.Mb with hblk
  set Hv := H (Pi.single j 1) with hHv
  obtain ⟨s', ⟨k0, hk0, hk0s, hk0H⟩, hs'⟩ := htog blk j
  have hk0' : k0 ≤ t.fuelUp := by exact_mod_cast hk0
  have hwEc : wordsOf Ec.W t.Mb = t.pw := by rw [hEcW, tpweq]
  unfold togCall
  refine wpS hLen (by simp [Ex.depth, cA, cX]) (by omega) (cA_eval hW (by norm_num) hc m) (V := jv) hj ?_
  refine wp_stList hLen hW hc (fun x => x < C ∨ C + 64 ≤ x) m (f1t tb) _ (L1t κ) ?_ m1 hm1o ?_
  · intro p hp
    simp only [L1t, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl
    · refine ⟨by norm_num, by simp [Ex.depth, tbX]; omega, by simp only; omega, fun mm h => ?_⟩
      rw [tbX_eval hW (hκI mm h) hκa]; rfl
    all_goals exact ⟨by norm_num, by simp [Ex.depth], by simp only; omega, fun mm h => by simp [Ex.eval, f1t]⟩
  rw [← hC, ← hidx1, ← hm2]
  refine wp_L2 hLen hW hc hTW (by omega) (fo := tFuelUp) (tb := tb) (by decide) (by omega) _
    (by rw [← m3c 13 (by simp [hidx2, L2]), m3e 13 (by norm_num), c13]) ?_
  rw [hm2fp, ← hC, ← hidx2, ← hm3]
  unfold fpSt
  refine wpS hLen (by simp [Ex.depth, fpA]) (by simp [Ex.depth, fpA, tfX, cR, cA, cX])
    (fpA_eval hW (by omega) _) (V := fp + t.RS) ?_ ?_
  · have h3fp : m3 (fpCell E) = fp := by rw [hm3o _ (Or.inl hfpC)]
    have h313 : m3 (C + 13) = tb := by rw [m3e 13 (by norm_num), c13]
    simp only [Ex.eval, fpA_eval hW (by omega), h3fp, tfX_eval hW hc (f := tRS) (show tb + tRS < 2 ^ E.W by unfold tRS; omega) (by decide) h313]
    rw [Nat.mod_eq_of_lt bfp, e12, Nat.mod_eq_of_lt bRS, Nat.mod_eq_of_lt (by omega)]
  rw [← hm6]
  have hcs : childStart E.W m6 C = initState (packMem Ec.W blk) jv 0 0 := by
    unfold childStart initState
    rw [hg]
    simp only [tplCfg, RAMState.mk.injEq, true_and]
    constructor
    · funext r
      rw [creg r.val r.isLt]
      rcases r with ⟨r, hr⟩
      by_cases h0 : r = 0
      · subst h0; simp
      · have h0' : (⟨r, hr⟩ : Fin 16) ≠ 0 := fun h => h0 (congrArg Fin.val h)
        simp only [h0, if_false, h0']
        split_ifs <;> rfl
    · funext a
      unfold VV
      simp only [Cfg.flag]
      by_cases ha : a < t.pw
      · have hfl0 : m6 (fp + t.vsize + a) = 0 := by
          rw [m6o _ (Or.inr (by omega)) (by omega)]; exact hfresh _ (by omega)
        have h1 : a < t.vsize := by omega
        simp only [h1, ha, hfl0, and_self, if_true]
        rw [hEcW]
        refine unpackW_packMem (Wc := t.Wc) (by omega) (by omega) y _ rfl tblk m6 ?_ a
        intro x hx
        have hxC : x < C := by omega
        rw [m6o x (Or.inl hxC) (by omega)]; exact hy x hx
      · have hz : packMem Ec.W blk a = 0 := packMem_ge (by omega) blk (by omega)
        rw [hz]
        simp only [ha, false_and, if_false]
        split_ifs
        · rw [m6o _ (Or.inr (by omega)) (by omega)]; exact hfresh _ (by omega)
        · rfl
  refine wp_seq ?_ hLen
  refine hG.2 progs k dCfg E Ec m6 _ (cl_small hW (by decide)) ?_ ?_ ?_
  · show EmuAgree E Ec (readCfg m6 C); rw [hg]; exact hag
  · show EmuPre E.W m6 C
    unfold EmuPre
    simp only [hg, tplCfg, Cfg.top, Cfg.flag]
    have hdiv : (t.bo + t.pw * t.Wc) / E.W ≤ wordsOf E.W M := by
      unfold wordsOf; exact Nat.div_le_div_right (by omega)
    refine ⟨tWc1, tWcle, tvs, by omega, hc, Or.inl hCfp, tfu, tdet, by omega, by omega, hmul1, by omega,
      by omega, by omega, ?_, ?_, c12, bpc, bcc⟩
    · intro i hi; rw [creg i hi]; split_ifs <;> omega
    · intro a ha
      rw [m6o _ (Or.inr (by omega)) (by omega)]; exact hfresh _ (by omega)
  intro c m' hpost
  change EmuPost E.W Ec (progs.getD k []) C m6 m' c at hpost
  unfold EmuPost at hpost
  simp only [hg, hcs] at hpost
  set g := tplCfg t fp t.fuelUp with hgdef
  obtain ⟨hfr0, hcase⟩ := hpost
  have hfr : ∀ x, (x < fp ∨ fp + t.vsize + 2 * t.pw ≤ x) → (x < C + 16 ∨ C + 64 ≤ x) → m' x = m6 x := hfr0
  rcases hcase with ⟨kk, hkk, hH, hfirst, h32, hce, hregs, hVV, hz, hTO, hcntk⟩ | ⟨hnh, h32, hce⟩
  swap
  · exact absurd (hk0s ▸ hk0H) (hnh k0 hk0')
  have hkk0 : kk ≤ k0 := by
    by_contra hcon
    exact hfirst k0 (by omega) (hk0s ▸ hk0H)
  have hfin : ∀ a < t.pw, ((step (progs.getD k []) Ec)^[kk] (initState (packMem Ec.W blk) jv 0 0)).mem a =
      packMem t.Wc (blk + Hv) a := by
    intro a ha
    have e : (step (progs.getD k []) Ec)^[k0] (initState (packMem Ec.W blk) jv 0 0) =
        (step (progs.getD k []) Ec)^[kk] (initState (packMem Ec.W blk) jv 0 0) := by
      rw [show k0 = (k0 - kk) + kk by omega, Function.iterate_add_apply, iter_halted hH]
    rw [← e, hk0s, hs' a (by rw [hwEc]; exact ha), hEcW]
  have hrc : readCfg m' C = g := by
    rw [← hg]; apply readCfg_congr; intro i hi; exact hfr _ (Or.inl (by omega)) (Or.inl (by omega))
  have hfr' : ∀ i, i < 16 → m' (C + i) = m6 (C + i) := fun i hi =>
    hfr _ (Or.inl (by omega)) (Or.inl (by omega))
  set cnt := m' (C + 33) with hcnt
  obtain ⟨hTO1, hTO2, -, hTO4⟩ := hTO
  have hpayl : ∀ x < NW, m' x = m x := fun x hx => by
    rw [hfr x (Or.inl (by omega)) (Or.inl (by omega)), m6o x (Or.inl (by omega)) (by omega)]
  have hflag1 : ∀ l < cnt, m' (g.flag (m' (g.lst l))) = 1 := by
    intro l hl
    rw [hTO4 _ (hTO2 l hl), if_pos ⟨l, hl, rfl⟩]
  have htv : ∀ l < cnt, m' (fp + m' (g.lst l)) = packMem t.Wc (blk + Hv) (m' (g.lst l)) := by
    intro l hl
    have ha := hTO2 l hl
    have h1 := hVV _ (show m' (g.lst l) < g.vsize from lt_of_lt_of_le ha tpwle)
    unfold VV at h1
    rw [if_neg (by rw [hflag1 l hl]; simp)] at h1
    rw [← hfin _ ha]; exact h1
  set y' := y + embedBlock (M := M) t.bo Hv with hy'
  have hTy : ∀ p, ¬ Dn m' g cnt p → Tbit y p = Tbit y' p := by
    intro p hp
    unfold Tbit
    by_cases hpM : p < M
    · rw [dif_pos hpM, dif_pos hpM, hy']
      simp only [Pi.add_apply, embedBlock]
      by_cases hin : t.bo ≤ p ∧ p < t.bo + t.Mb
      · rw [dif_pos hin]
        set q := p - t.bo with hq
        set a := q / t.Wc with ha
        set b := q % t.Wc with hb
        have hqab : a * t.Wc + b = q := by rw [mul_comm]; exact Nat.div_add_mod q t.Wc
        have hbW : b < t.Wc := Nat.mod_lt _ (by omega)
        have hapw : a < t.pw := by
          by_contra hcon
          have : t.pw * t.Wc ≤ a * t.Wc := Nat.mul_le_mul_right _ (by omega)
          omega
        have hnt : ¬ ∃ l < cnt, m' (g.lst l) = a := by
          rintro ⟨l, hl, hla⟩
          apply hp
          refine ⟨l, hl, ?_, ?_⟩
          · rw [hla]; show t.bo + a * t.Wc ≤ p; omega
          · rw [hla]
            have := lt_clNb (g := g) (a := a) (b := b) hbW (show a * t.Wc + b < t.Mb by omega)
            show p < t.bo + a * t.Wc + clNb g a; omega
        have hfl0 : m' (g.flag a) = 0 := by rw [hTO4 a hapw, if_neg hnt]
        have h1 := hVV a (show a < g.vsize from lt_of_lt_of_le hapw tpwle)
        unfold VV at h1
        rw [if_pos ⟨hapw, hfl0⟩, hfin a hapw] at h1
        rw [unpackW_packMem (Wc := t.Wc) (by omega) (by omega) y g rfl tblk m'
          (fun x hx => by rw [hpayl x hx]; exact hy x hx) a] at h1
        have h0 := untouched_zero (by omega) blk Hv a h1 b hbW (by omega)
        have hfe : (⟨p - t.bo, by omega⟩ : Fin t.Mb) = ⟨a * t.Wc + b, by omega⟩ := Fin.ext (by simp only; omega)
        rw [hfe, h0, add_zero]
      · rw [dif_neg hin, add_zero]
    · rw [dif_neg hpM, dif_neg hpM]
  unfold wbSt
  refine wpS hLen (by simp [Ex.depth, cA, cX]) (by simp [Ex.depth]) (cA_eval hW (by norm_num) hc m')
    (V := 0) (by simp [Ex.eval]) ?_
  have hblkN : t.bo + t.Mb ≤ NW * E.W := by
    have := wordsOf_mul_ge E.W M (by omega); rw [← hNW] at this; omega
  refine wp_wbLoop (g := g) (mA := m') (N := NW) (cnt := cnt) (T := Tbit y') hLen hW hc hTW
    ((hfr' 0 (by norm_num)).trans c0) ((hfr' 2 (by norm_num)).trans c2) ((hfr' 3 (by norm_num)).trans c3)
    ((hfr' 4 (by norm_num)).trans c4) ((hfr' 5 (by norm_num)).trans c5)
    ((hfr' 11 (by norm_num)).trans c11) rfl tWc1 tWcle (by show fp + t.vsize + 2 * t.pw < 2 ^ E.W; omega)
    (by omega) hCfp hmul2 (by show t.bo + t.Mb + t.Wc < 2 ^ E.W; omega) hblkN hTO1 hTO2
    (fun l hl => by rw [show g.S = fp from rfl, htv l hl]; exact cl_packMem_lt _ (by omega) _ _)
    (fun l hl b hb => by
      rw [show g.S = fp from rfl, htv l hl]
      obtain ⟨hb1, hb2⟩ := clNb_lt hb
      exact touched_bits (by omega) y Hv tblk _ b hb1 hb2)
    (cnt - 0) 0 rfl (by omega) _ ?_ ?_
  · refine ⟨by rw [Function.update_self], fun x hx1 hx2 _ => by rw [Function.update_of_ne hx2], ?_⟩
    intro x hx
    rw [Function.update_of_ne (by omega)]
    refine ⟨?_, fun b hb => ⟨fun hd => ?_, fun _ => rfl⟩⟩
    · rw [hpayl x hx, hy x hx]; exact cl_packMem_lt _ (by omega) _ _
    · obtain ⟨l, hl, -⟩ := hd; omega
  intro c2 m'' hc2 hinv
  obtain ⟨-, hfr2, hbit⟩ := hinv
  refine hQ _ m'' ?_ ?_ ?_ ?_ ?_
  · intro a ha
    obtain ⟨hlt, hb⟩ := hbit a ha
    refine cl_eq_of_bits hlt (cl_packMem_lt _ (by omega) _ _) (fun b hbW => ?_)
    rw [cl_packMem_bit _ (by omega) _ _ _ hbW]
    show _ = Tbit y' (a * E.W + b)
    by_cases hD : Dn m' g cnt (a * E.W + b)
    · exact (hb b hbW).1 hD
    · rw [(hb b hbW).2 hD, hpayl a ha, hy a ha, cl_packMem_bit _ (by omega) _ _ _ hbW]
      exact hTy _ hD
  · rw [hfr2 _ (by omega) (by omega) (Or.inl (by omega)), hfr _ (Or.inl (by omega)) (Or.inl (by omega)), m6fp]
  · intro x hx
    rw [hfr2 _ (by omega) (by omega) (Or.inr (by omega)), hfr x (Or.inr (by omega)) (Or.inr (by omega)),
      m6o x (Or.inr (by omega)) (by omega)]
    exact hfresh _ (by omega)
  · intro x hx1 hx2 hx3 hx4
    rw [hfr2 _ hx1 (by omega) (by omega), hfr x (Or.inl hx2) (by omega), m6o x hx3 hx4]
  · simp only [stCost, L1t, L2, List.map, List.sum_cons, List.sum_nil, Ex.size, tbX, tfX, cR, cA, cX,
      fpA, wX, callK, emuK] at hce hc2 ⊢
    omega
end LinearSetReconciliation327.Main.Z
end


