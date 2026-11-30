-- Prove2me | Definitions.hex_4c.hex_5a.Def_LinearSetReconciliation327_Main_ZR_D2Main
-- name    : LinearSetReconciliation327_Main_ZR_D2Main
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:16:28.356697+00:00
-- url     : https://prove2.me/theorems/4c5a925b-0a4e-5f7a-ad09-88c24ffbcad9
-- title:
--   Theorem 6.5 library chunk D2Main
-- statement:
--   Packaged library chunk for the formal proof of Theorem 6.5 (main guarantee) of *Linear Set Reconciliation with $O(d)$ Additive Redundancy*: a word-RAM top layer that runs the Theorem 5.1 hinted sketches, the Pinsketch decoder (Proposition 2.1) and the CR sketch (Proposition 2.3) as black boxes inside a verified emulator, together with the length, time and failure-probability accounting of Section 6.
-- source:
--   Linear Set Reconciliation with O(d) Additive Redundancy, Section 6 (Theorem 6.5, PDF p.31)

import Definitions.hex_0c.hex_31.Def_LinearSetReconciliation327_Main_ZR_PhA4
import Definitions.hex_22.hex_d2.Def_LinearSetReconciliation327_Main_ZR_PhB3
import Definitions.hex_e3.hex_2a.Def_LinearSetReconciliation327_Main_ZR_PhC3

set_option maxHeartbeats 4000000

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
noncomputable abbrev phInit : St := phInitImpl
noncomputable abbrev phWord : St := phWordImpl
noncomputable abbrev phColumn : St := phColumnImpl
noncomputable abbrev phFinal : St := phFinalImpl
noncomputable abbrev phResid : St := phResidImpl
noncomputable abbrev phOut : St := phOutImpl
def colCond : Ex := .lt (.m (scalE sCol)) (.det (.c dEll))
def wordCond : Ex := .lt (.mod (.m (scalE sCol)) (.det (.c dW))) (.c 1)
def phNext : St := .store (scalE sCol) (.add (.m (scalE sCol)) (.c 1))
noncomputable def colBody : St := .seq (.ite wordCond phWord .skip) (.seq phColumn phNext)
noncomputable def dec2St : St :=
  .seq phInit (.seq (.loop colCond colBody) (.seq phFinal (.seq phResid phOut)))
section Contracts
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem wp_phInit (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (y : Fin D.Mtot → ZMod 2)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (lay E).top → PayOK E D m' y → m' (scal E sCol) = 0 → c ≤ cK →
      Q c m') :
    WP G progs E phInit (decStart E y) Q := by
  exact wp_phInit_impl hG hM hR y hQ
theorem wp_phWord (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ} {h s : ℕ}
    (hs : s < D.P.ell) (hsw : s % D.P.w = 0) (hb : Base2 E D m h) (hsc : m (scal E sCol) = s)
    (hroom : h + rsM E * D.P.d ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * D.P.d) → m' (scal E sCol) = s →
      (∀ y', PayOK E D m y' → PayOK E D m' y') →
      c ≤ cK * (D.P.d * ((tplAt E.det (kapPin D.P.ell (s / D.P.w))).fuelDec + D.P.ell + D.P.B + 1)) →
      (∀ x, x ⊆ range D.P.n → ZOK E D x m s → ZOK E D x m' s ∧ WordOK E D x m' (s / D.P.w) 0) →
      Q c m') :
    WP G progs E phWord m Q := by
  exact wp_phWord_impl hG hM hR hR.inv hs hsw hb hsc hroom hQ
theorem wp_phColumn (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ}
    {h s : ℕ} (hs : s < D.P.ell) (hb : Base2 E D m h) (hsc : m (scal E sCol) = s)
    (hroom : h + rsM E * (D.P.d + 1) ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * (D.P.d + 1)) → m' (scal E sCol) = s →
      c ≤ cK * (D.P.d * ((tplAt E.det (kapChild s)).fuelUp + 1) +
        (tplAt E.det (kapChild s)).fuelDec + D.P.d + 1) →
      (∀ x y, x ⊆ range D.P.n → BlocksOK D x y → ZOK E D x m s →
        WordOK E D x m (s / D.P.w) (s % D.P.w) →
        (∀ j : Fin D.P.d, ∀ C, D.candA x j (s / D.P.w) = some C →
          m ((lay E).MM + j.val) < 2 ^ E.W) →
        PayOK E D m (D.yAt y x s) →
        ChildGood progs E D x ⟨s, hs⟩ →
        ZOK E D x m' (s + 1) ∧ WordOK E D x m' (s / D.P.w) (s % D.P.w + 1) ∧
          PayOK E D m' (D.yAt y x (s + 1)) ∧
          (∀ j : Fin D.P.d, m' ((lay E).MM + j.val) < 2 ^ E.W)) →
      Q c m') :
    WP G progs E phColumn m Q := by
  exact wp_phColumn_impl hG hM hR hs hb hsc hroom hQ
theorem wp_phFinal (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ} {h : ℕ}
    (hb : Base2 E D m h) (hroom : h + rsM E * D.P.d ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * D.P.d) → (∀ y', PayOK E D m y' → PayOK E D m' y') →
      XLB E D m' →
      c ≤ cK * (D.P.d * ((tplAt E.det (kapPin D.P.ell D.P.B)).fuelDec + D.P.ell + D.P.B + 1)) →
      (∀ x, x ⊆ range D.P.n → ZOK E D x m D.P.ell → XLOK E D x m') →
      Q c m') :
    WP G progs E phFinal m Q := by
  exact wp_phFinal_impl hG hM hR hR.inv hb hroom hQ
theorem wp_phResid (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ} {h : ℕ}
    (hb : Base2 E D m h) (hx : XLB E D m) (hroom : h + rsM E * (D.P.d * D.P.B + 1) ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', Base2 E D m' (h + rsM E * (D.P.d * D.P.B + 1)) →
      m' (scal E sNX) = m (scal E sNX) →
      (∀ i < m (scal E sNX), m' ((lay E).XL + i) = m ((lay E).XL + i)) → ELB E D m' →
      c ≤ cK * (D.P.d * D.P.B * ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) +
        (tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec + D.P.resid + 1) →
      (∀ x y, x ⊆ range D.P.n → BlocksOK D x y → PayOK E D m (D.yAt y x D.P.ell) →
        XLOK E D x m → CRGood progs E D x → (symmDiff x (D.xhat x)).card ≤ D.P.resid →
        ELOK E D x m') →
      Q c m') :
    WP G progs E phResid m Q := by
  exact wp_phResid_impl hG hM hR hb hx hroom hQ
theorem wp_phOut (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ} {h : ℕ}
    (hb : Base2 E D m h) (hx : XLB E D m) (he : ELB E D m)
    (hroom : h + D.P.n + D.P.d * D.P.B + D.P.resid ≤ fpCap E D)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ cK * (D.P.d * D.P.B + D.P.resid + 1) →
      (∀ x, x ⊆ range D.P.n → XLOK E D x m → ELOK E D x m →
        OutputsSupport (outState m' (vbOf E)) (vecOf D.P.n x)) →
      Q c m') :
    WP G progs E phOut m Q := by
  exact wp_phOut_impl hG hM hR hb hx he hroom hQ
end Contracts
end LinearSetReconciliation327.Main.Z
end

section
namespace LinearSetReconciliation327.Main.Z
open LinearSetReconciliation327.Main Finset
section D2Glue
variable {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F]
variable {G : EmuGen} {progs : List Program} {E : RAMEnv} {D : M2 F}
theorem d2g_two_pow (hR : Room2 E D) : 256 ≤ 2 ^ E.W := by
  have h8 := hR.W_ge
  calc 256 = 2 ^ 8 := by norm_num
    _ ≤ 2 ^ E.W := Nat.pow_le_pow_right (by norm_num) h8
theorem d2g_free_lt (hR : Room2 E D) : E.det dFree < 2 ^ E.W :=
  lt_of_le_of_lt (Nat.le_add_right _ _) hR.pool
theorem d2g_vb_lt (hR : Room2 E D) : E.det dVB + 4096 < 2 ^ E.W := by
  have := hR.work; have := d2g_free_lt hR; omega
theorem d2g_vbOf (hR : Room2 E D) : vbOf E = E.det dVB :=
  Nat.mod_eq_of_lt (by have := d2g_vb_lt hR; omega)
theorem d2g_le_prod (a b c u : ℕ) (hu : u ≤ b) : u ≤ 2 ^ 20 * (a + 2) * b * (c + 2) := by
  have h1 : 1 ≤ 2 ^ 20 * (a + 2) := Nat.mul_pos (by positivity) (by omega)
  calc u ≤ 1 * b * 1 := by simpa using hu
    _ ≤ 2 ^ 20 * (a + 2) * b * (c + 2) := Nat.mul_le_mul (Nat.mul_le_mul h1 le_rfl) (by omega)
theorem d2g_ell_lt (hR : Room2 E D) : D.P.ell + 1 < 2 ^ E.W := by
  have h := hR.pool
  have := d2g_le_prod D.P.d (D.P.ell + D.P.B + 2) (D.P.n + D.P.resid + E.det dRSmax)
    (D.P.ell + 1) (by omega)
  omega
theorem d2g_ell_eq : D.P.ell = D.P.B * D.P.w := rfl
theorem d2g_w_le (hM : M2OK progs E D) : D.P.w ≤ D.P.ell := by
  rw [d2g_ell_eq]; exact Nat.le_mul_of_pos_left _ hM.B_pos
theorem d2g_scalE (hR : Room2 E D) (k : ℕ) (hk : k < 4096) (m : ℕ → ℕ) :
    (scalE k).eval E m = scal E k := by
  have hW := d2g_two_pow hR
  have hvb := d2g_vb_lt hR
  simp only [scalE, Ex.eval, scal, d2g_vbOf hR]
  rw [Nat.mod_eq_of_lt (show dVB < 2 ^ E.W by unfold dVB; omega),
    Nat.mod_eq_of_lt (show E.det dVB < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show k < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show E.det dVB + k < 2 ^ E.W by omega)]
theorem d2g_colCond (hM : M2OK progs E D) (hR : Room2 E D) (m : ℕ → ℕ) (s : ℕ)
    (hs : m (scal E sCol) = s) (hsl : s ≤ D.P.ell) :
    colCond.eval E m = if s < D.P.ell then 1 else 0 := by
  have hW := d2g_two_pow hR
  have hl := d2g_ell_lt hR
  simp only [colCond, Ex.eval]
  simp only [d2g_scalE hR sCol (by unfold sCol; omega) m, hs,
    Nat.mod_eq_of_lt (show dEll < 2 ^ E.W by unfold dEll; omega), hM.hell,
    Nat.mod_eq_of_lt (show s < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show D.P.ell < 2 ^ E.W by omega)]
  split_ifs <;> simp [Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)]
theorem d2g_wordCond (hM : M2OK progs E D) (hR : Room2 E D) (m : ℕ → ℕ) (s : ℕ)
    (hs : m (scal E sCol) = s) (hsl : s ≤ D.P.ell) :
    wordCond.eval E m = if s % D.P.w = 0 then 1 else 0 := by
  have hW := d2g_two_pow hR
  have hl := d2g_ell_lt hR
  have hwl := d2g_w_le hM
  have hw0 := hM.w_pos
  have hmw : s % D.P.w < D.P.w := Nat.mod_lt _ (by omega)
  simp only [wordCond, Ex.eval]
  simp only [d2g_scalE hR sCol (by unfold sCol; omega) m, hs,
    Nat.mod_eq_of_lt (show dW < 2 ^ E.W by unfold dW; omega), hM.hw,
    Nat.mod_eq_of_lt (show s < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show D.P.w < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show s % D.P.w < 2 ^ E.W by omega),
    Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)]
  by_cases h : s % D.P.w = 0
  · simp [h, Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega)]
  · have : ¬ s % D.P.w < 1 := by omega
    simp [h, this]
theorem d2g_sizes : colCond.size = 8 ∧ wordCond.size = 10 := ⟨rfl, rfl⟩
theorem d2g_next (hR : Room2 E D) (m : ℕ → ℕ) (s : ℕ) (hs : m (scal E sCol) = s)
    (hsl : s < D.P.ell) {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : Q 12 (Function.update m (scal E sCol) (s + 1))) : WP G progs E phNext m Q := by
  have hW := d2g_two_pow hR
  have hl := d2g_ell_lt hR
  unfold phNext
  refine wp_store (by decide) (by decide) ?_
  have e1 : (scalE sCol).eval E m = scal E sCol := d2g_scalE hR sCol (by unfold sCol; omega) m
  have e2 : (Ex.add (.m (scalE sCol)) (.c 1)).eval E m = s + 1 := by
    simp only [Ex.eval]
    rw [e1, hs, Nat.mod_eq_of_lt (show s < 2 ^ E.W by omega),
      Nat.mod_eq_of_lt (show 1 < 2 ^ E.W by omega), Nat.mod_eq_of_lt (show s + 1 < 2 ^ E.W by omega)]
  have e3 : (scalE sCol).size + (Ex.add (.m (scalE sCol)) (.c 1)).size + 1 = 12 := rfl
  rw [e1, e2, e3]; exact hQ
theorem d2g_lay_ge :
    E.det dFree ≤ (lay E).PR ∧ E.det dFree ≤ (lay E).CW ∧ E.det dFree ≤ (lay E).CF ∧
    E.det dFree ≤ (lay E).MM ∧ E.det dFree ≤ (lay E).XL ∧ E.det dFree ≤ (lay E).top := by
  simp only [lay]; omega
theorem d2g_top (hM : M2OK progs E D) :
    (lay E).top = E.det dFree + D.P.d * D.P.ell + 7 * D.P.d + D.P.ell + 1 + D.P.d * D.P.B +
      D.P.resid := by
  simp only [lay]; rw [hM.hd, hM.hell, hM.hB, hM.ht]; ring
theorem d2g_scal_lt (hR : Room2 E D) : scal E sCol + 1 < E.det dFree ∧
    wordsOf E.W D.Mtot < scal E sCol ∧ fpCell E ≠ scal E sCol := by
  have := hR.work; have := hR.payload.1
  simp only [scal, fpCell, d2g_vbOf hR, sCol]; omega
theorem d2g_base2_mono {m : ℕ → ℕ} {h h' : ℕ} (hb : Base2 E D m h) (hh : h ≤ h') :
    Base2 E D m h' := ⟨hb.pay, hb.fp_lo, le_trans hb.fp_hi hh, hb.fresh⟩
theorem d2g_base2_upd (hR : Room2 E D) {m : ℕ → ℕ} {h v : ℕ} (hb : Base2 E D m h) :
    Base2 E D (Function.update m (scal E sCol) v) h := by
  obtain ⟨h1, h2, h3⟩ := d2g_scal_lt hR
  have htop := (d2g_lay_ge (E := E)).2.2.2.2.2
  have efp : Function.update m (scal E sCol) v (fpCell E) = m (fpCell E) :=
    Function.update_of_ne h3 _ _
  obtain ⟨y', hy'⟩ := hb.pay
  refine ⟨⟨y', fun a ha => ?_⟩, ?_, ?_, ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact hy' a ha
  · rw [efp]; exact hb.fp_lo
  · rw [efp]; exact hb.fp_hi
  · intro a ha
    rw [efp] at ha
    have := hb.fp_lo
    rw [Function.update_of_ne (by omega)]; exact hb.fresh a ha
theorem d2g_pay_upd (hR : Room2 E D) {m : ℕ → ℕ} {v : ℕ} {y' : Fin D.Mtot → ZMod 2}
    (hp : PayOK E D m y') : PayOK E D (Function.update m (scal E sCol) v) y' := by
  obtain ⟨-, h2, -⟩ := d2g_scal_lt hR
  intro a ha
  rw [Function.update_of_ne (by omega)]; exact hp a ha
theorem d2g_zok_upd (hR : Room2 E D) {m : ℕ → ℕ} {v s : ℕ} {x : Finset ℕ}
    (hz : ZOK E D x m s) : ZOK E D x (Function.update m (scal E sCol) v) s := by
  obtain ⟨h1, -, -⟩ := d2g_scal_lt hR
  have := (d2g_lay_ge (E := E)).1
  intro j s' h1' h2'
  rw [Function.update_of_ne (by omega)]; exact hz j s' h1' h2'
theorem d2g_wok_upd (hR : Room2 E D) {m : ℕ → ℕ} {v a k : ℕ} {x : Finset ℕ}
    (hw : WordOK E D x m a k) : WordOK E D x (Function.update m (scal E sCol) v) a k := by
  obtain ⟨h1, -, -⟩ := d2g_scal_lt hR
  obtain ⟨-, l2, l3, l4, -⟩ := d2g_lay_ge (E := E)
  intro j
  rw [Function.update_of_ne (show (lay E).CF + j.val ≠ scal E sCol by omega),
    Function.update_of_ne (show (lay E).CW + j.val ≠ scal E sCol by omega),
    Function.update_of_ne (show (lay E).MM + j.val ≠ scal E sCol by omega)]
  exact hw j
def d2gH (E : RAMEnv) (D : M2 F) (s : ℕ) : ℕ := (lay E).top + s * (rsM E * (2 * D.P.d + 1))
theorem d2gH_succ (s : ℕ) :
    d2gH E D s + rsM E * D.P.d + rsM E * (D.P.d + 1) = d2gH E D (s + 1) := by
  unfold d2gH; ring
theorem d2gH_mono {s s' : ℕ} (h : s ≤ s') : d2gH E D s ≤ d2gH E D s' := by
  unfold d2gH; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _
theorem d2g_P (a b c u v w : ℕ) (hu : u ≤ a) (hv : v ≤ b) (hw : w ≤ c) : u * v * w ≤ a * b * c :=
  Nat.mul_le_mul (Nat.mul_le_mul hu hv) hw
theorem d2g_room (hM : M2OK progs E D) :
    d2gH E D D.P.ell + rsM E * D.P.d + rsM E * (D.P.d * D.P.B + 1) + D.P.n + D.P.d * D.P.B +
      D.P.resid ≤ fpCap E D := by
  unfold d2gH fpCap
  rw [d2g_top hM]
  unfold rsM
  generalize E.det dRSmax = r
  set d := D.P.d
  set l := D.P.ell
  set B := D.P.B
  set n := D.P.n
  set t := D.P.resid
  have e1 : 2 ^ 19 * (d + 2) * (l + B + 2) * (n + t + r + 2) =
      2 ^ 19 * ((d + 2) * (l + B + 2) * (n + t + r + 2)) := by ring
  rw [e1]
  set a := d + 2
  set b := l + B + 2
  set c := n + t + r + 2
  have f1 := d2g_P a b c d l 1 (by omega) (by omega) (by omega)
  have f2 := d2g_P a b c d 1 1 (by omega) (by omega) (by omega)
  have f3 := d2g_P a b c 1 l 1 (by omega) (by omega) (by omega)
  have f4 := d2g_P a b c 1 1 1 (by omega) (by omega) (by omega)
  have f5 := d2g_P a b c d B 1 (by omega) (by omega) (by omega)
  have f6 := d2g_P a b c 1 1 t (by omega) (by omega) (by omega)
  have f7 := d2g_P (2 * a) b c (2 * d + 1) l r (by omega) (by omega) (by omega)
  have f8 := d2g_P a b c d 1 r (by omega) (by omega) (by omega)
  have g9 : d * B + 1 ≤ a * b := by
    have : a * b = d * l + d * B + 2 * d + 2 * l + 2 * B + 4 := by simp only [a, b]; ring
    omega
  have f9 : r * (d * B + 1) ≤ a * b * c := by
    rw [Nat.mul_comm r]; exact Nat.mul_le_mul g9 (by omega)
  have f10 := d2g_P a b c 1 1 n (by omega) (by omega) (by omega)
  have e7 : l * (r * (2 * d + 1)) = (2 * d + 1) * l * r := by ring
  have e7' : 2 * a * b * c = 2 * (a * b * c) := by ring
  simp only [Nat.mul_one, Nat.one_mul] at f1 f2 f3 f4 f5 f6 f8 f10
  have f8' : r * d ≤ a * b * c := by rw [Nat.mul_comm]; exact f8
  rw [e7]; rw [e7'] at f7
  omega
noncomputable def d2gColT (E : RAMEnv) (D : M2 F) (s : ℕ) : ℕ :=
  D.P.d * ((tplAt E.det (kapChild s)).fuelUp + 1) + (tplAt E.det (kapChild s)).fuelDec + D.P.d + 1
noncomputable def d2gPinT (E : RAMEnv) (D : M2 F) (i : ℕ) : ℕ :=
  D.P.d * ((tplAt E.det (kapPin D.P.ell i)).fuelDec + D.P.ell + D.P.B + 1)
noncomputable def d2gWordT (E : RAMEnv) (D : M2 F) (s : ℕ) : ℕ :=
  if s % D.P.w = 0 then cK * d2gPinT E D (s / D.P.w) else 0
noncomputable def d2gIterT (E : RAMEnv) (D : M2 F) (s : ℕ) : ℕ := cK * d2gColT E D s + d2gWordT E D s + 40
def D2Good (progs : List Program) (E : RAMEnv) (D : M2 F) (y : Fin D.Mtot → ZMod 2)
    (x : Finset ℕ) : Prop :=
  x ⊆ range D.P.n ∧ BlocksOK D x y ∧ ∀ s : Fin D.P.ell, ChildGood progs E D x s
def D2MMB (E : RAMEnv) (D : M2 F) (m : ℕ → ℕ) : Prop :=
  ∀ j : Fin D.P.d, m ((lay E).MM + j.val) < 2 ^ E.W
theorem d2g_mmb_upd (hR : Room2 E D) {m : ℕ → ℕ} {v : ℕ} (h : D2MMB E D m) :
    D2MMB E D (Function.update m (scal E sCol) v) := by
  obtain ⟨h1, -, -⟩ := d2g_scal_lt hR
  obtain ⟨-, -, -, l4, -⟩ := d2g_lay_ge (E := E)
  intro j
  rw [Function.update_of_ne (show (lay E).MM + j.val ≠ scal E sCol by omega)]
  exact h j
structure D2LInv (progs : List Program) (E : RAMEnv) (D : M2 F) (y : Fin D.Mtot → ZMod 2)
    (m : ℕ → ℕ) (s : ℕ) : Prop where
  base : Base2 E D m (d2gH E D s)
  sc : m (scal E sCol) = s
  le : s ≤ D.P.ell
  corr : ∀ x, D2Good progs E D y x → ZOK E D x m s ∧
    (s % D.P.w ≠ 0 → WordOK E D x m (s / D.P.w) (s % D.P.w) ∧ D2MMB E D m) ∧
    PayOK E D m (D.yAt y x s)
theorem d2g_divmod_succ {s w : ℕ} (hw : 0 < w) (h : (s + 1) % w ≠ 0) :
    (s + 1) / w = s / w ∧ (s + 1) % w = s % w + 1 := by
  have h1 := Nat.div_add_mod s w
  have h2 := Nat.mod_lt s hw
  have h3 : s % w + 1 < w := by
    by_contra hc
    have he : s % w + 1 = w := by omega
    apply h
    have : s + 1 = w * (s / w + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right]
  exact (Nat.div_mod_unique hw).2 ⟨by omega, h3⟩
theorem d2g_colNext (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) {m : ℕ → ℕ} {h s : ℕ}
    (hs : s < D.P.ell) (hb : Base2 E D m h) (hsc : m (scal E sCol) = s)
    (hroom : h + rsM E * (D.P.d + 1) ≤ fpCap E D) {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ cK * d2gColT E D s + 12 → Base2 E D m' (h + rsM E * (D.P.d + 1)) →
      m' (scal E sCol) = s + 1 →
      (∀ x y, x ⊆ range D.P.n → BlocksOK D x y → ZOK E D x m s →
        WordOK E D x m (s / D.P.w) (s % D.P.w) →
        (∀ j : Fin D.P.d, ∀ C, D.candA x j (s / D.P.w) = some C →
          m ((lay E).MM + j.val) < 2 ^ E.W) →
        PayOK E D m (D.yAt y x s) →
        ChildGood progs E D x ⟨s, hs⟩ →
        ZOK E D x m' (s + 1) ∧ WordOK E D x m' (s / D.P.w) (s % D.P.w + 1) ∧
          PayOK E D m' (D.yAt y x (s + 1)) ∧ D2MMB E D m') → Q c m') :
    WP G progs E (.seq phColumn phNext) m Q := by
  have hL : LenOK G := hG.1
  refine wp_seq ?_
  refine wp_phColumn hG hM hR hs hb hsc hroom ?_
  intro c1 m1 hb1 hsc1 hc1 hcorr1
  refine d2g_next hR m1 s hsc1 hs ?_
  refine hQ _ _ ?_ (d2g_base2_upd hR hb1) (by simp) ?_
  · unfold d2gColT; omega
  · intro x y hx hB hz hw hmm hp hc
    obtain ⟨a, b, c, e⟩ := hcorr1 x y hx hB hz hw hmm hp hc
    exact ⟨d2g_zok_upd hR a, d2g_wok_upd hR b, d2g_pay_upd hR c, d2g_mmb_upd hR e⟩
theorem d2g_inv_step (hM : M2OK progs E D) {y : Fin D.Mtot → ZMod 2} {m' : ℕ → ℕ} {s : ℕ}
    (hs : s < D.P.ell) (hb : Base2 E D m' (d2gH E D (s + 1))) (hsc : m' (scal E sCol) = s + 1)
    (hcorr : ∀ x, D2Good progs E D y x → ZOK E D x m' (s + 1) ∧
      WordOK E D x m' (s / D.P.w) (s % D.P.w + 1) ∧ PayOK E D m' (D.yAt y x (s + 1)) ∧
      D2MMB E D m') :
    D2LInv progs E D y m' (s + 1) := by
  refine ⟨hb, hsc, hs, fun x hg => ?_⟩
  obtain ⟨a, b, c, e⟩ := hcorr x hg
  refine ⟨a, fun hne => ⟨?_, e⟩, c⟩
  obtain ⟨e1, e2⟩ := d2g_divmod_succ (by have := hM.w_pos; omega) hne
  rw [e1, e2]; exact b
theorem d2g_iter (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (y : Fin D.Mtot → ZMod 2)
    {m : ℕ → ℕ} {s : ℕ} (hI : D2LInv progs E D y m s) (hs : s < D.P.ell)
    {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ cK * d2gColT E D s + d2gWordT E D s + 24 → D2LInv progs E D y m' (s + 1) →
      Q c m') :
    WP G progs E colBody m Q := by
  have hL : LenOK G := hG.1
  have hroomA := d2g_room hM
  have hHs := d2gH_succ (E := E) (D := D) s
  have hHm := d2gH_mono (E := E) (D := D) (show s + 1 ≤ D.P.ell by omega)
  have hwc := d2g_wordCond hM hR m s hI.sc hI.le
  have hsz := d2g_sizes
  unfold colBody
  refine wp_seq ?_
  refine wp_ite (by decide) ?_ ?_
  · intro hc
    have hsw : s % D.P.w = 0 := by
      by_contra hne; rw [hwc, if_neg hne] at hc; exact hc rfl
    refine wp_phWord hG hM hR hs hsw hI.base hI.sc (by omega) ?_
    intro cw m1 hb1 hsc1 hpay1 hcw hcorr1
    refine d2g_colNext hG hM hR hs hb1 hsc1 (by omega) ?_
    intro c2 m2 hc2 hb2 hsc2 hcorr2
    refine hQ _ _ ?_ (d2g_inv_step hM hs (d2g_base2_mono hb2 (by omega)) hsc2 ?_)
    · unfold d2gWordT d2gPinT; rw [if_pos hsw]; omega
    · intro x hg
      obtain ⟨hx, hB, hC⟩ := hg
      obtain ⟨hz, -, hp⟩ := hI.corr x ⟨hx, hB, hC⟩
      obtain ⟨hz1, hw1⟩ := hcorr1 x hx hz
      have hmm : ∀ j : Fin D.P.d, ∀ C, D.candA x j (s / D.P.w) = some C →
          m1 ((lay E).MM + j.val) < 2 ^ E.W := by
        intro j C hCa
        rw [((hw1 j).2 C hCa).2.2.2 (fun k' hk' => absurd hk' (Nat.not_lt_zero _))]
        exact Nat.two_pow_pos _
      rw [← hsw] at hw1
      exact hcorr2 x y hx hB hz1 hw1 hmm (hpay1 _ hp) (hC ⟨s, hs⟩)
  · intro hc
    have hsw : s % D.P.w ≠ 0 := by
      intro he; rw [hwc, if_pos he] at hc; exact one_ne_zero hc
    refine wp_skip ?_
    refine d2g_colNext hG hM hR hs (d2g_base2_mono hI.base (Nat.le_add_right _ (rsM E * D.P.d)))
      hI.sc (by omega) ?_
    intro c2 m2 hc2 hb2 hsc2 hcorr2
    refine hQ _ _ ?_ (d2g_inv_step hM hs (d2g_base2_mono hb2 (by omega)) hsc2 ?_)
    · unfold d2gWordT; rw [if_neg hsw]; omega
    · intro x hg
      obtain ⟨hx, hB, hC⟩ := hg
      obtain ⟨hz, hw, hp⟩ := hI.corr x ⟨hx, hB, hC⟩
      obtain ⟨hw', hmb⟩ := hw hsw
      exact hcorr2 x y hx hB hz hw' (fun j _ _ => hmb j) hp (hC ⟨s, hs⟩)
theorem d2g_loop (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (y : Fin D.Mtot → ZMod 2) :
    ∀ k s (m : ℕ → ℕ), D.P.ell - s = k → D2LInv progs E D y m s →
      WP G progs E (.loop colCond colBody) m (fun c m' =>
        c ≤ ∑ s' ∈ Ico s D.P.ell, d2gIterT E D s' + 9 ∧ D2LInv progs E D y m' D.P.ell) := by
  have hL : LenOK G := hG.1
  have hsz := d2g_sizes
  intro k
  induction k with
  | zero =>
    intro s m hk hI
    have hsl : s = D.P.ell := by have := hI.le; omega
    have hcc := d2g_colCond hM hR m s hI.sc hI.le
    refine wp_loop (by decide) ?_ ?_
    · intro _
      subst hsl
      refine ⟨?_, hI⟩
      rw [Finset.Ico_self, Finset.sum_empty]; omega
    · intro hc; exfalso; rw [hcc, if_neg (by omega)] at hc; exact hc rfl
  | succ k ih =>
    intro s m hk hI
    have hs : s < D.P.ell := by omega
    have hcc := d2g_colCond hM hR m s hI.sc hI.le
    refine wp_loop (by decide) ?_ ?_
    · intro hc; exfalso; rw [hcc, if_pos hs] at hc; exact one_ne_zero hc
    · intro _
      refine d2g_iter hG hM hR y hI hs ?_
      intro c1 m1 hc1 hI1
      refine wp_mono (ih (s + 1) m1 (by omega) hI1) ?_
      rintro c2 m2 ⟨hc2, hI2⟩
      refine ⟨?_, hI2⟩
      rw [Finset.sum_eq_sum_Ico_succ_bot hs]
      have e : d2gIterT E D s = cK * d2gColT E D s + d2gWordT E D s + 40 := rfl
      omega
noncomputable def d2gCrT (E : RAMEnv) (D : M2 F) : ℕ :=
  D.P.d * D.P.B * ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) +
    (tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec
theorem d2g_listAt_congr {m m' : ℕ → ℕ} {base len len' : ℕ} (hl : len' = len)
    (he : ∀ i < len, m' (base + i) = m (base + i)) : listAt m' base len' = listAt m base len := by
  subst hl
  unfold listAt
  exact List.map_congr_left (fun i hi => he i (List.mem_range.1 hi))
theorem d2g_tail (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D) (y : Fin D.Mtot → ZMod 2)
    {m : ℕ → ℕ} (hI : D2LInv progs E D y m D.P.ell) {Q : ℕ → (ℕ → ℕ) → Prop}
    (hQ : ∀ c m', c ≤ cK * d2gPinT E D D.P.B + cK * (d2gCrT E D + D.P.resid + 1) +
        cK * (D.P.d * D.P.B + D.P.resid + 1) →
      (∀ x, D2Good progs E D y x → CRGood progs E D x →
        (symmDiff x (D.xhat x)).card ≤ D.P.resid →
        OutputsSupport (outState m' (vbOf E)) (vecOf D.P.n x)) → Q c m') :
    WP G progs E (.seq phFinal (.seq phResid phOut)) m Q := by
  have hL : LenOK G := hG.1
  have hroomA := d2g_room hM
  refine wp_seq ?_
  refine wp_phFinal hG hM hR hI.base (by omega) ?_
  intro c3 m3 hb3 hpay3 hx3 hc3 hcorr3
  refine wp_seq ?_
  refine wp_phResid hG hM hR hb3 hx3 (by omega) ?_
  intro c4 m4 hb4 hnx4 hxl4 he4 hc4 hcorr4
  have hx4 : XLB E D m4 := by
    refine ⟨by rw [hnx4]; exact hx3.1, fun i hi => ?_⟩
    rw [hnx4] at hi; rw [hxl4 i hi]; exact hx3.2 i hi
  have hlist : listAt m4 (lay E).XL (m4 (scal E sNX)) = listAt m3 (lay E).XL (m3 (scal E sNX)) :=
    d2g_listAt_congr hnx4 hxl4
  refine wp_phOut hG hM hR hb4 hx4 he4 (by omega) ?_
  intro c5 m5 hc5 hcorr5
  refine hQ _ _ ?_ ?_
  · have e1 : cK * d2gPinT E D D.P.B =
        cK * (D.P.d * ((tplAt E.det (kapPin D.P.ell D.P.B)).fuelDec + D.P.ell + D.P.B + 1)) := rfl
    have e2 : cK * (d2gCrT E D + D.P.resid + 1) =
        cK * (D.P.d * D.P.B * ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelUp + 1) +
          (tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec + D.P.resid + 1) := rfl
    omega
  · intro x hg hcr hcard
    obtain ⟨hx, hB, hC⟩ := hg
    obtain ⟨hz, -, hp⟩ := hI.corr x ⟨hx, hB, hC⟩
    have hxl3 := hcorr3 x hx hz
    have hel4 := hcorr4 x y hx hB (hpay3 _ hp) hxl3 hcr hcard
    have hxl4 : XLOK E D x m4 := by
      unfold XLOK; rw [hlist]; exact hxl3
    exact hcorr5 x hx hxl4 hel4
theorem d2g_word_sum (hM : M2OK progs E D) :
    ∑ s ∈ range D.P.ell, d2gWordT E D s = cK * ∑ a ∈ range D.P.B, d2gPinT E D a := by
  have hw := hM.w_pos
  rw [Finset.mul_sum]
  unfold d2gWordT
  rw [← Finset.sum_filter]
  have himg : (range D.P.ell).filter (fun s => s % D.P.w = 0) =
      (range D.P.B).image (fun a => a * D.P.w) := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, d2g_ell_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨s / D.P.w, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hw).2 h1
      · have := Nat.div_add_mod s D.P.w; rw [h2] at this; rw [Nat.mul_comm]; omega
    · rintro ⟨a, ha, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_right ha hw, Nat.mul_mod_left _ _⟩
  rw [himg, Finset.sum_image]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Nat.mul_div_cancel _ hw]
  · intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hw hab
theorem d2g_iter_sum (hM : M2OK progs E D) :
    ∑ s ∈ Ico 0 D.P.ell, d2gIterT E D s =
      cK * ∑ s : Fin D.P.ell, d2gColT E D s.val + cK * ∑ a ∈ range D.P.B, d2gPinT E D a +
        40 * D.P.ell := by
  rw [← Finset.range_eq_Ico]
  unfold d2gIterT
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, d2g_word_sum hM, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun s => d2gColT E D s)]
  simp [Nat.mul_comm]
theorem d2g_ell_le_col : D.P.ell ≤ ∑ s : Fin D.P.ell, d2gColT E D s.val := by
  calc D.P.ell = ∑ _s : Fin D.P.ell, 1 := by simp
    _ ≤ ∑ s : Fin D.P.ell, d2gColT E D s.val :=
      Finset.sum_le_sum fun s _ => by unfold d2gColT; omega
theorem d2g_bound_eq (K : ℕ) : dec2Bound E D K = K * (∑ s : Fin D.P.ell, d2gColT E D s.val +
    (∑ a ∈ range D.P.B, d2gPinT E D a + d2gPinT E D D.P.B) + d2gCrT E D + D.P.resid +
    D.P.d * D.P.B + 1) := by
  rw [← Finset.sum_range_succ]
  unfold dec2Bound d2gCrT d2gColT d2gPinT
  ring
theorem d2g_master (hG : EmuOK G) (hM : M2OK progs E D) (hR : Room2 E D)
    (y : Fin D.Mtot → ZMod 2) :
    WP G progs E dec2St (decStart E y) (fun c m' => c ≤ dec2Bound E D (4 * cK) ∧
      ∀ x, D2Good progs E D y x → CRGood progs E D x →
        (symmDiff x (D.xhat x)).card ≤ D.P.resid →
        OutputsSupport (outState m' (vbOf E)) (vecOf D.P.n x)) := by
  have hL : LenOK G := hG.1
  unfold dec2St
  refine wp_seq ?_
  refine wp_phInit hG hM hR y ?_
  intro c1 m1 hb1 hpay1 hsc1 hc1
  have hI : D2LInv progs E D y m1 0 := by
    refine ⟨d2g_base2_mono hb1 (by unfold d2gH; omega), hsc1, Nat.zero_le _, fun x _ => ?_⟩
    refine ⟨fun j s' h _ => absurd h (Nat.not_lt_zero _), fun h => absurd (Nat.zero_mod _) h, ?_⟩
    rw [yAt_zero]; exact hpay1
  refine wp_seq ?_
  refine wp_mono (d2g_loop hG hM hR y _ 0 m1 rfl hI) ?_
  rintro c2 m2 ⟨hc2, hI2⟩
  refine d2g_tail hG hM hR y hI2 ?_
  intro c3 m3 hc3 hcorr
  refine ⟨?_, hcorr⟩
  rw [d2g_iter_sum hM] at hc2
  rw [d2g_bound_eq]
  have hl := d2g_ell_le_col (E := E) (D := D)
  generalize ∑ s : Fin D.P.ell, d2gColT E D s.val = SC at hc2 hl ⊢
  generalize ∑ a ∈ range D.P.B, d2gPinT E D a = SP at hc2 ⊢
  generalize D.P.d * D.P.B = dB at hc3 ⊢
  unfold cK at *
  omega
end D2Glue
theorem dec2time_ok : ∀ (G : EmuGen) (progs : List Program), Dec2TimeSpec G progs dec2St := by
  intro G progs
  refine ⟨4 * cK, ?_⟩
  intro F _ _ _ E D hG hM hR y
  exact wp_mono (d2g_master hG hM hR y) fun _ _ h => h.1
def Dec2CorrectSpecT (G : EmuGen) (progs : List Program) (dec2 : St) : Prop :=
  ∀ {F : Type} [Field F] [Fintype F] [Algebra (ZMod 2) F] (E : RAMEnv) (D : M2 F),
    EmuOK G → M2OK progs E D → Room2 E D →
    ∀ (x : Finset ℕ) (y : Fin D.Mtot → ZMod 2), x ⊆ Finset.range D.P.n →
      (∀ s : Fin D.P.ell, blockOf y (boOf D.Ms s.val) (D.Ms s) = D.Hs s (D.colVec x s)) →
      blockOf y D.boCR D.R = D.Hcr (vecOf D.P.n x) →
      (∀ s : Fin D.P.ell, ∃ s' : RAMState, HaltsWithin (progs.getD kHdec []) (D.Ecs s)
          ((tplAt E.det (kapChild s.val)).fuelDec : ℝ)
          (decoderStart (D.Ws s)
            (D.Hs s (vecOf D.P.d ((D.P.scheme D.b D.ι).exactChildInput D.lr x ∅ s)))
            (D.hintList x s)) s' ∧
          OutputsSupport s' (vecOf D.P.d ((D.P.scheme D.b D.ι).exactChildInput D.lr x ∅ s))) →
      (symmDiff x ((D.P.scheme D.b D.ι).exactEstimate D.lr x ∅)).card ≤ D.P.resid →
      (∃ s' : RAMState, HaltsWithin (progs.getD kCdec []) D.Ecr
          ((tplAt E.det (kapCR D.P.ell D.P.B)).fuelDec : ℝ)
          (decoderStart D.Wcr
            (D.Hcr (vecOf D.P.n (symmDiff x ((D.P.scheme D.b D.ι).exactEstimate D.lr x ∅)))) [])
          s' ∧
          OutputsSupport s' (vecOf D.P.n (symmDiff x ((D.P.scheme D.b D.ι).exactEstimate D.lr x ∅)))) →
      WP G progs E dec2 (decStart E y)
        (fun _ m' => OutputsSupport (outState m' (E.det dVB % 2 ^ E.W)) (vecOf D.P.n x))
theorem dec2corr_ok : ∀ (G : EmuGen) (progs : List Program), Dec2CorrectSpecT G progs dec2St := by
  intro G progs F _ _ _ E D hG hM hR x y hx hblk hcr hchild hcard hcrg
  exact wp_mono (d2g_master hG hM hR y) fun _ _ h =>
    h.2 x ⟨hx, ⟨hblk, hcr⟩, hchild⟩ hcrg hcard
end LinearSetReconciliation327.Main.Z
end


