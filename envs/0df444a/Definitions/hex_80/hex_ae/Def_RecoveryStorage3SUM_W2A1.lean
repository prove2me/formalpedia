-- Prove2me | Definitions.hex_80.hex_ae.Def_RecoveryStorage3SUM_W2A1
-- name    : RecoveryStorage3SUM_W2A1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:18:36.504056+00:00
-- url     : https://prove2.me/theorems/80ae76e3-36ea-455d-8e43-969fbf3eac96
-- title:
--   Integer-valued RAM layer, floor division, residues and floor square roots
-- statement:
--   An integer-valued layer over the verified word-RAM framework, together with verified program fragments for signed floor division, residues modulo a positive number, and the floor square root by binary search.
--
--   This is part of the machine-level proof of Lemma 2.1 (the fixed-point FFT program); it contains program fragments together with their verified run specifications.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Definitions.hex_e0.hex_17.Def_RecoveryStorage3SUM_RR
import Definitions.hex_4c.hex_c0.Def_RecoveryStorage3SUM_FFT

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

structure ZS where
  v : Fin NV → ℤ
  a : Fin NA → ℕ → ℤ
  e : ℕ → ℤ

def ZS.emb (w : ℕ) (Z : ZS) : St w :=
  ⟨fun x => iv w (Z.v x), fun t k => iv w (Z.a t k), fun n => iv w (Z.e n)⟩

def ZS.setv (Z : ZS) (x : Fin NV) (u : ℤ) : ZS := ⟨Function.update Z.v x u, Z.a, Z.e⟩
def ZS.seta (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) : ZS :=
  ⟨Z.v, Function.update Z.a t (Function.update (Z.a t) k u), Z.e⟩
def ZS.sete (Z : ZS) (n : ℕ) (u : ℤ) : ZS := ⟨Z.v, Z.a, Function.update Z.e n u⟩

@[simp] theorem ZS.setv_v (Z : ZS) (x : Fin NV) (u : ℤ) (y : Fin NV) :
    (Z.setv x u).v y = if y = x then u else Z.v y := by
  simp [ZS.setv, Function.update_apply]
@[simp] theorem ZS.setv_a (Z : ZS) (x : Fin NV) (u : ℤ) : (Z.setv x u).a = Z.a := rfl
@[simp] theorem ZS.setv_e (Z : ZS) (x : Fin NV) (u : ℤ) : (Z.setv x u).e = Z.e := rfl
@[simp] theorem ZS.seta_v (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) : (Z.seta t k u).v = Z.v := rfl
@[simp] theorem ZS.seta_e (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) : (Z.seta t k u).e = Z.e := rfl
@[simp] theorem ZS.seta_a (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) (s : Fin NA) (l : ℕ) :
    (Z.seta t k u).a s l = if s = t ∧ l = k then u else Z.a s l := by
  simp only [ZS.seta, Function.update_apply]
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k <;> simp [hl]
  · simp [hs]
@[simp] theorem ZS.sete_v (Z : ZS) (n : ℕ) (u : ℤ) : (Z.sete n u).v = Z.v := rfl
@[simp] theorem ZS.sete_a (Z : ZS) (n : ℕ) (u : ℤ) : (Z.sete n u).a = Z.a := rfl
@[simp] theorem ZS.sete_e (Z : ZS) (n : ℕ) (u : ℤ) (p : ℕ) :
    (Z.sete n u).e p = if p = n then u else Z.e p := by
  simp [ZS.sete, Function.update_apply]

theorem ZS.emb_setv (w : ℕ) (Z : ZS) (x : Fin NV) (u : ℤ) :
    (Z.setv x u).emb w = (Z.emb w).setv x (iv w u) := by
  simp only [ZS.emb, ZS.setv, St.setv]; congr 1; funext y
  simp only [Function.update_apply]; split_ifs <;> rfl

theorem ZS.emb_seta (w : ℕ) (Z : ZS) (t : Fin NA) (k : ℕ) (u : ℤ) :
    (Z.seta t k u).emb w = (Z.emb w).seta t k (iv w u) := by
  simp only [ZS.emb, ZS.seta, St.seta]; congr 1; funext s l
  by_cases hs : s = t
  · subst hs; by_cases hl : l = k
    · subst hl; simp
    · simp [Function.update_apply, hl]
  · simp [Function.update_apply, hs]

theorem ZS.emb_sete (w : ℕ) (Z : ZS) (n : ℕ) (u : ℤ) :
    (Z.sete n u).emb w = (Z.emb w).sete n (iv w u) := by
  simp only [ZS.emb, ZS.sete, St.sete]; congr 1; funext y
  simp only [Function.update_apply]; split_ifs <;> rfl

theorem ZS.emb_setv_toInt (w : ℕ) (Z : ZS) (x : Fin NV) (u : BitVec w) :
    (Z.emb w).setv x u = (Z.setv x u.toInt).emb w := by
  rw [ZS.emb_setv, iv_toInt]

theorem iv_udiv {w : ℕ} {a b : ℤ} (ha : 0 ≤ a) (ha' : a < 2 ^ (w - 1)) (hb : 0 ≤ b)
    (hb' : b < 2 ^ (w - 1)) : iv w a / iv w b = iv w (a / b) := by
  have hw : (2:ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  apply BitVec.eq_of_toNat_eq
  have hd : ((a' : ℤ) / (b' : ℤ)) = ((a' / b' : ℕ) : ℤ) := by push_cast; rfl
  have hle : a' / b' ≤ a' := Nat.div_le_self _ _
  rw [BitVec.toNat_udiv, toNat_iv ha (by linarith), toNat_iv hb (by linarith), hd,
    toNat_iv (by positivity) (by push_cast; omega)]
  simp only [Int.toNat_natCast]

theorem iv_umod {w : ℕ} {a b : ℤ} (ha : 0 ≤ a) (ha' : a < 2 ^ (w - 1)) (hb : 0 ≤ b)
    (hb' : b < 2 ^ (w - 1)) : iv w a % iv w b = iv w (a % b) := by
  have hw : (2:ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  obtain ⟨a', rfl⟩ := Int.eq_ofNat_of_zero_le ha
  obtain ⟨b', rfl⟩ := Int.eq_ofNat_of_zero_le hb
  apply BitVec.eq_of_toNat_eq
  have hd : ((a' : ℤ) % (b' : ℤ)) = ((a' % b' : ℕ) : ℤ) := by push_cast; rfl
  have hle : a' % b' ≤ a' := Nat.mod_le _ _
  rw [BitVec.toNat_umod, toNat_iv ha (by linarith), toNat_iv hb (by linarith), hd,
    toNat_iv (by positivity) (by push_cast; omega)]
  simp only [Int.toNat_natCast]

theorem toInt_iv' {w : ℕ} (hw : 0 < w) {x : ℤ} (h1 : -(2 ^ (w - 1) : ℤ) ≤ x) (h2 : x < 2 ^ (w - 1)) :
    (iv w x).toInt = x := by
  rcases w with _ | w
  · omega
  · apply toInt_iv
    · simp only [Nat.add_sub_cancel] at h1; rw [pow_succ]; linarith
    · simp only [Nat.add_sub_cancel] at h2; rw [pow_succ]; linarith

def zsl : HS → ZS → ZS
  | .skip, Z => Z
  | .setc x k, Z => Z.setv x k
  | .mov x y, Z => Z.setv x (Z.v y)
  | .add x y z, Z => Z.setv x (Z.v y + Z.v z)
  | .sub x y z, Z => Z.setv x (Z.v y - Z.v z)
  | .mul x y z, Z => Z.setv x (Z.v y * Z.v z)
  | .udiv x y z, Z => Z.setv x (Z.v y / Z.v z)
  | .umod x y z, Z => Z.setv x (Z.v y % Z.v z)
  | .aget x t i, Z => Z.setv x (Z.a t (Z.v i).toNat)
  | .aset t i y, Z => Z.seta t (Z.v i).toNat (Z.v y)
  | .eget x p, Z => Z.setv x (Z.e (Z.v p).toNat)
  | .eset p y, Z => Z.sete (Z.v p).toNat (Z.v y)
  | .seq a b, Z => zsl b (zsl a Z)
  | .ite c a b, Z => if Z.v c < 0 then zsl a Z else zsl b Z
  | _, Z => Z

def zok (w : ℕ) : HS → ZS → Prop
  | .skip, _ => True
  | .setc _ _, _ => True
  | .mov _ _, _ => True
  | .add _ _ _, _ => True
  | .sub _ _ _, _ => True
  | .mul _ _ _, _ => True
  | .udiv _ y z, Z => 0 ≤ Z.v y ∧ Z.v y < 2 ^ (w - 1) ∧ 0 ≤ Z.v z ∧ Z.v z < 2 ^ (w - 1)
  | .umod _ y z, Z => 0 ≤ Z.v y ∧ Z.v y < 2 ^ (w - 1) ∧ 0 ≤ Z.v z ∧ Z.v z < 2 ^ (w - 1)
  | .aget _ _ i, Z => 0 ≤ Z.v i ∧ Z.v i < 2 ^ (w - 1) ∧ Win w (Z.v i).toNat
  | .aset _ i _, Z => 0 ≤ Z.v i ∧ Z.v i < 2 ^ (w - 1) ∧ Win w (Z.v i).toNat
  | .eget _ p, Z => 0 ≤ Z.v p ∧ Z.v p < 2 ^ (w - 1)
  | .eset p _, Z => 0 ≤ Z.v p ∧ Z.v p < 2 ^ (w - 1)
  | .seq a b, Z => zok w a Z ∧ zok w b (zsl a Z)
  | .ite c a b, Z => (iv w (Z.v c)).toInt = Z.v c ∧
      (if Z.v c < 0 then zok w a Z else zok w b Z)
  | _, _ => False

def zcost : HS → ℕ
  | .skip => 0
  | .setc _ k => cC k
  | .mov _ _ => 2
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .mul _ _ _ => 1
  | .udiv _ _ _ => 1
  | .umod _ _ _ => 1
  | .aget _ t _ => cA t
  | .aset t _ _ => cA t
  | .eget _ _ => 1
  | .eset _ _ => 1
  | .seq a b => zcost a + zcost b
  | .ite _ a b => max (zcost a) (zcost b) + 5
  | _ => 0

def ZRuns (E : Env) (w : ℕ) (s : HS) (Z : ZS) (k : ℕ) (Post : ZS → Prop) : Prop :=
  ∀ c, Runs E s (Z.emb w) c k (fun A' c' => c' = c ∧ ∃ Z', A' = Z'.emb w ∧ Post Z')

section
variable {E : Env} {w : ℕ}

theorem zsl_exec (s : HS) : ∀ (Z : ZS), zok w s Z → ∀ c,
    ∃ t, t ≤ zcost s ∧ HExec E s (Z.emb w) c t ((zsl s Z).emb w) c := by
  induction s with
  | skip => intro Z _ c; exact ⟨0, le_rfl, HExec.skip _ _⟩
  | setc x k => intro Z _ c; exact ⟨_, le_rfl, by rw [zsl, ZS.emb_setv]; exact HExec.setc _ _ _ _⟩
  | mov x y => intro Z _ c; exact ⟨_, le_rfl, by rw [zsl, ZS.emb_setv]; exact HExec.mov _ _ _ _⟩
  | add x y z =>
    intro Z _ c; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, iv_add]; exact HExec.add _ _ _ _ _
  | sub x y z =>
    intro Z _ c; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, iv_sub]; exact HExec.sub _ _ _ _ _
  | mul x y z =>
    intro Z _ c; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, iv_mul]; exact HExec.mul _ _ _ _ _
  | udiv x y z =>
    intro Z h c; obtain ⟨h1, h2, h3, h4⟩ := h; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, ← iv_udiv h1 h2 h3 h4]; exact HExec.udiv _ _ _ _ _
  | umod x y z =>
    intro Z h c; obtain ⟨h1, h2, h3, h4⟩ := h; refine ⟨_, le_rfl, ?_⟩
    rw [zsl, ZS.emb_setv, ← iv_umod h1 h2 h3 h4]; exact HExec.umod _ _ _ _ _
  | aget x t i =>
    intro Z h c; obtain ⟨h1, h2, h3⟩ := h
    have hi : ((Z.emb w).v i).toInt = Z.v i := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.aget (E := E) x t i (Z.emb w) c (by rw [hi]; exact h1)
      (by unfold St.nat; rw [hi]; exact h3)
    rw [zsl, ZS.emb_setv]; unfold St.nat at this; rw [hi] at this; exact this
  | aset t i y =>
    intro Z h c; obtain ⟨h1, h2, h3⟩ := h
    have hi : ((Z.emb w).v i).toInt = Z.v i := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.aset (E := E) t i y (Z.emb w) c (by rw [hi]; exact h1)
      (by unfold St.nat; rw [hi]; exact h3)
    rw [zsl, ZS.emb_seta]; unfold St.nat at this; rw [hi] at this; exact this
  | eget x p =>
    intro Z h c; obtain ⟨h1, h2⟩ := h
    have hi : ((Z.emb w).v p).toInt = Z.v p := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.eget (E := E) x p (Z.emb w) c (by rw [hi]; exact h1)
    rw [zsl, ZS.emb_setv]; unfold St.nat at this; rw [hi] at this; exact this
  | eset p y =>
    intro Z h c; obtain ⟨h1, h2⟩ := h
    have hi : ((Z.emb w).v p).toInt = Z.v p := toInt_iv_nat h1 h2
    refine ⟨_, le_rfl, ?_⟩
    have := HExec.eset (E := E) p y (Z.emb w) c (by rw [hi]; exact h1)
    rw [zsl, ZS.emb_sete]; unfold St.nat at this; rw [hi] at this; exact this
  | coin => intro Z h; exact h.elim
  | orc => intro Z h; exact h.elim
  | loop => intro Z h; exact h.elim
  | seq a b iha ihb =>
    intro Z h c
    obtain ⟨t1, ht1, E1⟩ := iha Z h.1 c
    obtain ⟨t2, ht2, E2⟩ := ihb _ h.2 c
    exact ⟨t1 + t2, by simp only [zcost]; omega, HExec.seq _ _ _ _ _ _ _ _ _ _ E1 E2⟩
  | ite x a b iha ihb =>
    intro Z h c
    obtain ⟨hx, h3⟩ := h
    by_cases hc : Z.v x < 0
    · rw [if_pos hc] at h3
      obtain ⟨t, ht, E1⟩ := iha Z h3 c
      refine ⟨t + 1, by simp only [zcost]; omega, ?_⟩
      rw [zsl, if_pos hc]
      exact HExec.iteT _ _ _ _ _ _ _ _ (by show (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc) E1
    · rw [if_neg hc] at h3
      obtain ⟨t, ht, E1⟩ := ihb Z h3 c
      refine ⟨t + 5, by simp only [zcost]; omega, ?_⟩
      rw [zsl, if_neg hc]
      exact HExec.iteF _ _ _ _ _ _ _ _ (by show ¬ (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc) E1

theorem zsl_runs (s : HS) (Z : ZS) (h : zok w s Z) {P : ZS → Prop} (hP : P (zsl s Z)) :
    ZRuns E w s Z (zcost s) P := by
  intro c
  obtain ⟨t, ht, E1⟩ := zsl_exec (E := E) s Z h c
  exact ⟨t, _, c, E1, ⟨rfl, _, rfl, hP⟩, ht⟩

theorem ZRuns.seq {s1 s2 : HS} {Z : ZS} {k1 k2 : ℕ} {P1 P2 : ZS → Prop}
    (h1 : ZRuns E w s1 Z k1 P1) (h2 : ∀ Z1, P1 Z1 → ZRuns E w s2 Z1 k2 P2) :
    ZRuns E w (.seq s1 s2) Z (k1 + k2) P2 := by
  intro c
  refine Runs.seq (h1 c) ?_
  rintro A1 c1 ⟨hc1, Z1, rfl, hP⟩
  subst c1
  exact h2 Z1 hP c

theorem ZRuns.mono {s : HS} {Z : ZS} {k k' : ℕ} {P P' : ZS → Prop}
    (h : ZRuns E w s Z k P) (hk : k ≤ k') (hP : ∀ Z', P Z' → P' Z') : ZRuns E w s Z k' P' := by
  intro c
  refine (h c).mono hk ?_
  rintro A' c' ⟨hc', Z', rfl, hp⟩; exact ⟨hc', Z', rfl, hP _ hp⟩

theorem ZRuns.seq' {s1 s2 : HS} {Z : ZS} {k1 k2 k : ℕ} {P1 P2 : ZS → Prop}
    (h1 : ZRuns E w s1 Z k1 P1) (h2 : ∀ Z1, P1 Z1 → ZRuns E w s2 Z1 k2 P2) (hk : k1 + k2 ≤ k) :
    ZRuns E w (.seq s1 s2) Z k P2 := (ZRuns.seq h1 h2).mono hk (fun _ h => h)

theorem ZRuns.ite {x : Fin NV} {a b : HS} {Z : ZS} {ka kb : ℕ} {P : ZS → Prop}
    (hx : (iv w (Z.v x)).toInt = Z.v x)
    (ha : Z.v x < 0 → ZRuns E w a Z ka P) (hb : ¬ Z.v x < 0 → ZRuns E w b Z kb P) :
    ZRuns E w (.ite x a b) Z (max ka kb + 5) P := by
  intro c
  refine Runs.ite (fun h => ?_) (fun h => ?_)
  · change (iv w (Z.v x)).toInt < 0 at h
    rw [hx] at h; exact ha h c
  · change ¬ (iv w (Z.v x)).toInt < 0 at h
    rw [hx] at h; exact hb h c

theorem zwhile (x : Fin NV) (body : HS) (Inv : ZS → Prop) (μ : ZS → ℕ) (cost : ℕ)
    (hr : ∀ Z, Inv Z → (iv w (Z.v x)).toInt = Z.v x)
    (hstep : ∀ Z, Inv Z → Z.v x < 0 →
      ZRuns E w body Z cost (fun Z' => Inv Z' ∧ μ Z' < μ Z)) :
    ∀ Z, Inv Z → ZRuns E w (.loop x body) Z (μ Z * (cost + 5) + 5)
      (fun Z' => Inv Z' ∧ ¬ Z'.v x < 0) := by
  intro Z
  induction hm : μ Z using Nat.strong_induction_on generalizing Z with
  | _ n ih =>
    intro hI c
    have hx : (iv w (Z.v x)).toInt = Z.v x := hr Z hI
    by_cases hc : Z.v x < 0
    · obtain ⟨t1, A1, c1, E1, ⟨hc1, Z1, rfl, hI1, hμ⟩, ht1⟩ := hstep Z hI hc c
      subst c1
      obtain ⟨t2, A2, c2, E2, p2, ht2⟩ := ih (μ Z1) (by omega) Z1 rfl hI1 c
      refine ⟨t1 + 5 + t2, A2, c2,
        HExec.loopT x body _ c _ c _ c2 t1 t2 (by show (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc) E1 E2, p2, ?_⟩
      have : μ Z1 * (cost + 5) + 5 ≤ (n - 1) * (cost + 5) + 5 := by
        have : μ Z1 ≤ n - 1 := by omega
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ this) _
      have h2 : (n - 1) * (cost + 5) + (cost + 5) = n * (cost + 5) := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
    · exact ⟨5, _, c, HExec.loopF _ _ _ _ (by show ¬ (iv w (Z.v x)).toInt < 0; rw [hx]; exact hc), ⟨rfl, Z, rfl, hI, hc⟩, by omega⟩

theorem zfor (i n cv one : Fin NV) (hin : i ≠ n) (hicv : i ≠ cv) (hione : i ≠ one)
    (hncv : n ≠ cv) (hnone : n ≠ one) (hcvone : cv ≠ one)
    (body : HS) (N cost : ℕ) (hN : (N : ℤ) < 2 ^ (w - 1))
    (Inv : ℕ → ZS → Prop)
    (hframe : ∀ k Z (x : Fin NV) (u : ℤ), (x = i ∨ x = cv ∨ x = one) → Inv k Z →
      Inv k (Z.setv x u))
    (hstep : ∀ k, k < N → ∀ Z, Inv k Z → Z.v i = k → Z.v one = 1 → Z.v n = N →
      ZRuns E w body Z cost (fun Z' => Inv (k + 1) Z' ∧ Z'.v i = Z.v i ∧ Z'.v n = Z.v n ∧
        Z'.v one = Z.v one)) :
    ∀ Z, Inv 0 Z → Z.v n = N →
      ZRuns E w (forLoop i n cv one body) Z (N * (cost + 7) + 12)
        (fun Z' => Inv N Z' ∧ Z'.v n = N) := by
  intro Z0 h0 hn0 c0
  have hN0 : (0 : ℤ) ≤ N := by positivity
  let Inv' : ℕ → St w → ℕ → Prop := fun k A c =>
    c = c0 ∧ ∃ Z, A = Z.emb w ∧ Inv k Z ∧ Z.v n = N
  have hn0' : ((Z0.emb w).v n).toInt = N := by
    show (iv w (Z0.v n)).toInt = N; rw [hn0]; exact toInt_iv_nat hN0 hN
  have H := forLoop_runs (E := E) i n cv one hin hicv hione hncv hnone hcvone body N cost hN Inv'
    (by
      rintro k A c x u hx ⟨hcc, Z, rfl, hI, hZn⟩
      refine ⟨hcc, Z.setv x u.toInt, ZS.emb_setv_toInt w Z x u, hframe k Z x _ hx hI, ?_⟩
      have : n ≠ x := by
        rcases hx with h | h | h <;> rw [h]
        exacts [hin.symm, hncv, hnone]
      simp [this, hZn])
    (by
      rintro k hk A c ⟨hcc, Z, rfl, hI, hZn⟩ hi hone _
      subst c
      set Z1 := (Z.setv i k).setv one 1 with hZ1
      have hZ1e : Z1.emb w = Z.emb w := by
        rw [hZ1, ZS.emb_setv, ZS.emb_setv]
        have e1 : (Z.emb w).v i = iv w k := by rw [← hi, iv_toInt]
        have e2 : (Z.emb w).v one = iv w 1 := by rw [hone, iv_one]
        cases Z with | mk v a e =>
        simp only [ZS.emb, St.setv] at e1 e2 ⊢
        congr 1; funext y
        simp only [Function.update_apply]
        split_ifs with h1 h2 <;> subst_vars <;> simp_all
      have hI1 : Inv k Z1 := hframe _ _ _ _ (Or.inr (Or.inr rfl))
        (hframe _ _ _ _ (Or.inl rfl) hI)
      have hZ1i : Z1.v i = k := by simp [hZ1, hione]
      have hZ1one : Z1.v one = 1 := by simp [hZ1]
      have hZ1n : Z1.v n = N := by simp [hZ1, hnone, hin.symm, hZn]
      have := hstep k hk Z1 hI1 hZ1i hZ1one hZ1n c0
      rw [hZ1e] at this
      refine this.mono le_rfl ?_
      rintro A' c' ⟨hcc', Z', rfl, hI', hi', hn', hone'⟩
      refine ⟨⟨hcc', Z', rfl, hI', by rw [hn', hZ1n]⟩, ?_, ?_, ?_⟩
      · show iv w (Z'.v i) = iv w (Z.v i)
        rw [hi']; exact congrArg (fun A : St w => A.v i) hZ1e
      · show iv w (Z'.v n) = iv w (Z.v n); rw [hn', hZ1n, hZn]
      · show iv w (Z'.v one) = iv w (Z.v one)
        rw [hone']; exact congrArg (fun A : St w => A.v one) hZ1e)
    (Z0.emb w) c0 ⟨rfl, Z0, rfl, h0, hn0⟩ hn0'
  refine H.mono le_rfl ?_
  rintro A' c' ⟨⟨hcc, Z', rfl, hI, hn⟩, -⟩
  exact ⟨hcc, Z', rfl, hI, hn⟩

end

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

theorem ZS.ext' {Z Z' : ZS} (hv : ∀ x, Z.v x = Z'.v x) (ha : ∀ t k, Z.a t k = Z'.a t k)
    (he : ∀ n, Z.e n = Z'.e n) : Z = Z' := by
  cases Z; cases Z'; simp only [ZS.mk.injEq]
  exact ⟨funext hv, funext fun t => funext (ha t), funext he⟩

@[simp] theorem zsl_seq (a b : HS) (Z : ZS) : zsl (.seq a b) Z = zsl b (zsl a Z) := rfl
@[simp] theorem zok_seq (w : ℕ) (a b : HS) (Z : ZS) :
    zok w (.seq a b) Z ↔ zok w a Z ∧ zok w b (zsl a Z) := Iff.rfl
@[simp] theorem zcost_seq (a b : HS) : zcost (.seq a b) = zcost a + zcost b := rfl

theorem bmod_id {w : ℕ} (hw : 0 < w) {x : ℤ} (h1 : -(2 ^ (w - 1) : ℤ) ≤ x) (h2 : x < 2 ^ (w - 1)) :
    x.bmod (2 ^ w) = x := by
  have := toInt_iv' hw h1 h2
  simpa [iv] using this

def HS.wv : HS → Fin NV → Bool
  | .setc x _, y => decide (x = y)
  | .mov x _, y => decide (x = y)
  | .add x _ _, y => decide (x = y)
  | .sub x _ _, y => decide (x = y)
  | .mul x _ _, y => decide (x = y)
  | .udiv x _ _, y => decide (x = y)
  | .umod x _ _, y => decide (x = y)
  | .aget x _ _, y => decide (x = y)
  | .eget x _, y => decide (x = y)
  | .coin x _, y => decide (x = y)
  | .orc x _, y => decide (x = y)
  | .seq a b, y => a.wv y || b.wv y
  | .ite _ a b, y => a.wv y || b.wv y
  | .loop _ b, y => b.wv y
  | _, _ => false

def HS.wa : HS → Fin NA → Bool
  | .aset t _ _, u => decide (t = u)
  | .seq a b, u => a.wa u || b.wa u
  | .ite _ a b, u => a.wa u || b.wa u
  | .loop _ b, u => b.wa u
  | _, _ => false

def HS.we : HS → Bool
  | .eset _ _ => true
  | .seq a b => a.we || b.we
  | .ite _ a b => a.we || b.we
  | .loop _ b => b.we
  | _ => false

theorem zsl_v_frame (s : HS) (y : Fin NV) (h : s.wv y = false) (Z : ZS) : (zsl s Z).v y = Z.v y := by
  induction s generalizing Z with
  | seq a b iha ihb =>
    simp only [HS.wv, Bool.or_eq_false_iff] at h
    rw [zsl, ihb h.2, iha h.1]
  | ite c a b iha ihb =>
    simp only [HS.wv, Bool.or_eq_false_iff] at h
    rw [zsl]; split_ifs
    · exact iha h.1 _
    · exact ihb h.2 _
  | _ =>
    simp only [HS.wv, decide_eq_false_iff_not] at h
    try simp [zsl, Ne.symm h]
    all_goals rfl

theorem zsl_a_frame (s : HS) (t : Fin NA) (h : s.wa t = false) (Z : ZS) : (zsl s Z).a t = Z.a t := by
  induction s generalizing Z with
  | seq a b iha ihb =>
    simp only [HS.wa, Bool.or_eq_false_iff] at h
    rw [zsl, ihb h.2, iha h.1]
  | ite c a b iha ihb =>
    simp only [HS.wa, Bool.or_eq_false_iff] at h
    rw [zsl]; split_ifs
    · exact iha h.1 _
    · exact ihb h.2 _
  | aset u i y =>
    simp only [HS.wa, decide_eq_false_iff_not] at h
    funext l; simp [zsl, Ne.symm h]
  | _ => rfl

theorem zsl_e_frame (s : HS) (h : s.we = false) (Z : ZS) : (zsl s Z).e = Z.e := by
  induction s generalizing Z with
  | seq a b iha ihb =>
    simp only [HS.we, Bool.or_eq_false_iff] at h
    rw [zsl, ihb h.2, iha h.1]
  | ite c a b iha ihb =>
    simp only [HS.we, Bool.or_eq_false_iff] at h
    rw [zsl]; split_ifs
    · exact iha h.1 _
    · exact ihb h.2 _
  | eset => simp [HS.we] at h
  | _ => rfl

theorem ediv_neg_formula (u d : ℤ) (hd : 0 < d) (hu : u < 0) : u / d = -((-u - 1) / d) - 1 := by
  have h := Int.emod_add_mul_ediv (-u - 1) d
  have h0 := Int.emod_nonneg (-u - 1) hd.ne'
  have h1 := Int.emod_lt_of_pos (-u - 1) hd
  refine ((Int.ediv_emod_unique (r := d - 1 - (-u - 1) % d) hd).mpr ⟨?_, ?_, ?_⟩).1
  · linarith [show d * (-((-u - 1) / d) - 1) = -(d * ((-u - 1) / d)) - d by ring]
  · linarith
  · linarith

def fdivHS (o u d t : Fin NV) : HS :=
  .ite u
    (seqs [.setc t 0, .sub t t u, .setc o 1, .sub t t o, .udiv o t d, .setc t 0, .sub o t o,
      .setc t 1, .sub o o t, .setc t 0])
    (seqs [.udiv o u d, .setc t 0])

def fdivV (u d : ℤ) : ℤ := if u < 0 then -((-u - 1) / d) - 1 else u / d

theorem fdivV_eq (u d : ℤ) (hd : 0 < d) : fdivV u d = u / d := by
  unfold fdivV; split_ifs with h
  · exact (ediv_neg_formula u d hd h).symm
  · rfl

theorem zsl_fdivV (o u d t : Fin NV) (hot : o ≠ t) (hou : o ≠ u) (hod : o ≠ d) (htu : t ≠ u)
    (htd : t ≠ d) (Z : ZS) :
    zsl (fdivHS o u d t) Z = (Z.setv o (fdivV (Z.v u) (Z.v d))).setv t 0 := by
  unfold fdivHS fdivV
  by_cases hu : Z.v u < 0
  · rw [zsl, if_pos hu]
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm,
      hod.symm, htu.symm, htd.symm, hu] <;> split_ifs <;> simp_all <;> omega
  · rw [zsl, if_neg hu]
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm,
      hod.symm, htu.symm, htd.symm, hu] <;> split_ifs <;> simp_all

theorem zsl_fdiv (o u d t : Fin NV) (hot : o ≠ t) (hou : o ≠ u) (hod : o ≠ d) (htu : t ≠ u)
    (htd : t ≠ d) (Z : ZS) (hd : 0 < Z.v d) :
    zsl (fdivHS o u d t) Z = (Z.setv o (Z.v u / Z.v d)).setv t 0 := by
  unfold fdivHS
  by_cases hu : Z.v u < 0
  · rw [zsl, if_pos hu]
    have key := ediv_neg_formula _ _ hd hu
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm,
      hod.symm, htu.symm, htd.symm] <;> split_ifs <;> simp_all <;> omega
  · rw [zsl, if_neg hu]
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm,
      hod.symm, htu.symm, htd.symm] <;> split_ifs <;> simp_all

theorem zok_fdiv {w : ℕ} (hw : 0 < w) (o u d t : Fin NV) (hot : o ≠ t) (hou : o ≠ u) (hod : o ≠ d)
    (htu : t ≠ u) (htd : t ≠ d) (Z : ZS) (hu1 : -(2 ^ (w - 1) : ℤ) < Z.v u)
    (hu2 : Z.v u < 2 ^ (w - 1)) (hd : 0 < Z.v d) (hd2 : Z.v d < 2 ^ (w - 1)) :
    zok w (fdivHS o u d t) Z := by
  unfold fdivHS
  refine ⟨toInt_iv' hw (by linarith) hu2, ?_⟩
  split_ifs with hu
  · simp [seqs, zok, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm, hod.symm, htu.symm,
      htd.symm]
    omega
  · simp [seqs, zok, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm, hod.symm, htu.symm,
      htd.symm]
    omega

def FDok (w : ℕ) (u d : ℤ) : Prop :=
  (iv w u).toInt = u ∧ (if u < 0 then 0 ≤ -u - 1 ∧ -u - 1 < 2 ^ (w - 1) ∧ 0 ≤ d ∧ d < 2 ^ (w - 1)
    else 0 ≤ u ∧ u < 2 ^ (w - 1) ∧ 0 ≤ d ∧ d < 2 ^ (w - 1))

theorem zok_fdiv_eq (w : ℕ) (o u d t : Fin NV) (hot : o ≠ t) (hou : o ≠ u) (hod : o ≠ d)
    (htu : t ≠ u) (htd : t ≠ d) (Z : ZS) : zok w (fdivHS o u d t) Z = FDok w (Z.v u) (Z.v d) := by
  unfold fdivHS FDok
  apply propext
  simp only [zok]
  split_ifs with hu
  · simp [seqs, zok, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm, hod.symm, htu.symm,
      htd.symm]
    try (constructor <;> intro h <;> refine ⟨h.1, ?_⟩ <;> omega)
  · simp [seqs, zok, zsl, hot, hou, hod, htu, htd, hot.symm, hou.symm, hod.symm, htu.symm,
      htd.symm]

theorem FDok_of {w : ℕ} (hw : 0 < w) {u d : ℤ} (hu1 : -(2 ^ (w - 1) : ℤ) < u)
    (hu2 : u < 2 ^ (w - 1)) (hd : 0 < d) (hd2 : d < 2 ^ (w - 1)) : FDok w u d := by
  refine ⟨toInt_iv' hw (by linarith) hu2, ?_⟩
  split_ifs <;> omega

theorem zcost_fdiv (o u d t : Fin NV) : zcost (fdivHS o u d t) ≤ 60 := by
  simp [fdivHS, seqs, zcost, cC_0, cC_1]

def resHS (o a p t : Fin NV) : HS :=
  .ite a (seqs [.setc t 0, .sub t t a, .umod t t p, .sub t p t, .umod o t p, .setc t 0])
    (seqs [.umod o a p, .setc t 0])

theorem emod_neg_formula (a p : ℤ) (hp : 0 < p) : (p - (-a) % p) % p = a % p := by
  have h := Int.emod_add_mul_ediv (-a) p
  have : p - (-a) % p = a + p * (1 + (-a) / p) := by linarith
  rw [this, Int.add_mul_emod_self_left]

theorem zsl_res (o a p t : Fin NV) (hot : o ≠ t) (hoa : o ≠ a) (hop : o ≠ p) (hta : t ≠ a)
    (htp : t ≠ p) (Z : ZS) (hp : 0 < Z.v p) :
    zsl (resHS o a p t) Z = (Z.setv o (Z.v a % Z.v p)).setv t 0 := by
  unfold resHS
  by_cases ha : Z.v a < 0
  · rw [zsl, if_pos ha]
    have key := emod_neg_formula (Z.v a) _ hp
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm,
      hop.symm, hta.symm, htp.symm] <;> split_ifs <;> simp_all
  · rw [zsl, if_neg ha]
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm,
      hop.symm, hta.symm, htp.symm] <;> split_ifs <;> simp_all

theorem zok_res {w : ℕ} (hw : 0 < w) (o a p t : Fin NV) (hot : o ≠ t) (hoa : o ≠ a) (hop : o ≠ p)
    (hta : t ≠ a) (htp : t ≠ p) (Z : ZS) (ha1 : -(2 ^ (w - 1) : ℤ) < Z.v a)
    (ha2 : Z.v a < 2 ^ (w - 1)) (hp : 0 < Z.v p) (hp2 : Z.v p < 2 ^ (w - 1)) :
    zok w (resHS o a p t) Z := by
  unfold resHS
  refine ⟨toInt_iv' hw (by linarith) ha2, ?_⟩
  have m0 := Int.emod_nonneg (-Z.v a) hp.ne'
  have m1 := Int.emod_lt_of_pos (-Z.v a) hp
  have m2 := Int.emod_nonneg (Z.v p - (-Z.v a) % Z.v p) hp.ne'
  split_ifs with ha
  · simp [seqs, zok, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm, hop.symm, hta.symm,
      htp.symm]
    omega
  · simp [seqs, zok, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm, hop.symm, hta.symm,
      htp.symm]
    omega

theorem zcost_res (o a p t : Fin NV) : zcost (resHS o a p t) ≤ 30 := by
  simp [resHS, seqs, zcost, cC_0]

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def isqrtPre : HS :=
  seqs [.setc 40 0, .setc 44 1, .add 41 6 44, .add 42 40 44, .sub 42 42 41]

def isqrtBody : HS :=
  seqs [.add 43 40 41, .setc 44 2, .udiv 43 43 44, .mul 44 43 43, .sub 44 45 44,
    .ite 44 (.mov 41 43) (.mov 40 43), .setc 44 1, .add 42 40 44, .sub 42 42 41]

def isqrtHS : HS := .seq isqrtPre (.loop 42 isqrtBody)

theorem clog_half_lt (g g' : ℕ) (hg : 2 ≤ g) (hg' : g' ≤ (g + 1) / 2) :
    Nat.clog 2 g' < Nat.clog 2 g := by
  rw [Nat.clog_of_two_le (by norm_num) hg]
  have := Nat.clog_mono_right 2 hg'
  have e : (g + 2 - 1) / 2 = (g + 1) / 2 := by omega
  rw [e]; omega

theorem zsl_isqrtPre (Z : ZS) :
    zsl isqrtPre Z = (((Z.setv 40 0).setv 44 1).setv 41 (Z.v 6 + 1)).setv 42 (- Z.v 6) := by
  simp [isqrtPre, seqs, zsl]
  apply ZS.ext' <;> intros <;> simp
  split_ifs <;> simp_all

theorem zsl_isqrtBody_T (Y : ZS)
    (hc : Y.v 45 - ((Y.v 40 + Y.v 41) / 2) * ((Y.v 40 + Y.v 41) / 2) < 0) :
    zsl isqrtBody Y = ((((Y.setv 43 ((Y.v 40 + Y.v 41) / 2)).setv 41 ((Y.v 40 + Y.v 41) / 2)).setv 44
      1).setv 42 (Y.v 40 + 1 - (Y.v 40 + Y.v 41) / 2)) := by
  simp [isqrtBody, seqs, zsl, hc]
  apply ZS.ext' <;> intros <;> simp
  split_ifs <;> simp_all

theorem zsl_isqrtBody_F (Y : ZS)
    (hc : ¬ Y.v 45 - ((Y.v 40 + Y.v 41) / 2) * ((Y.v 40 + Y.v 41) / 2) < 0) :
    zsl isqrtBody Y = ((((Y.setv 43 ((Y.v 40 + Y.v 41) / 2)).setv 40 ((Y.v 40 + Y.v 41) / 2)).setv 44
      1).setv 42 ((Y.v 40 + Y.v 41) / 2 + 1 - Y.v 41)) := by
  simp [isqrtBody, seqs, zsl, hc]
  apply ZS.ext' <;> intros <;> simp
  split_ifs <;> simp_all

def isqrtFrame (Z Z' : ZS) : Prop :=
  (∀ y : Fin NV, y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → Z'.v y = Z.v y) ∧
    Z'.a = Z.a ∧ Z'.e = Z.e

theorem isqrt_runs {E : Env} {w : ℕ} (hw : 0 < w) (Z : ZS) (hX0 : 0 ≤ Z.v 45) (hS0 : 0 ≤ Z.v 6)
    (hXS : Z.v 45 < (Z.v 6 + 1) ^ 2) (hR : 4 * (Z.v 6 + 1) ^ 2 < 2 ^ (w - 1)) :
    ZRuns E w isqrtHS Z (zcost isqrtPre + (Nat.clog 2 ((Z.v 6).toNat + 1) * (zcost isqrtBody + 5) + 5))
      (fun Z' => Z'.v 40 = Nat.sqrt (Z.v 45).toNat ∧ isqrtFrame Z Z') := by
  have hR1 : (Z.v 6 + 1) ^ 2 < 2 ^ (w - 1) := by nlinarith
  let Inv : ZS → Prop := fun Y => isqrtFrame Z Y ∧ 0 ≤ Y.v 40 ∧ Y.v 40 < Y.v 41 ∧
    Y.v 41 ≤ Z.v 6 + 1 ∧ Y.v 40 ^ 2 ≤ Z.v 45 ∧ Z.v 45 < Y.v 41 ^ 2 ∧ Y.v 42 = Y.v 40 + 1 - Y.v 41
  let μ : ZS → ℕ := fun Y => Nat.clog 2 (Y.v 41 - Y.v 40).toNat
  have hpre := zsl_runs (E := E) (w := w) isqrtPre Z (by simp [isqrtPre, seqs, zok])
    (P := fun Y => Y = zsl isqrtPre Z) rfl
  refine ZRuns.seq hpre (fun Z1 hZ1 => ?_)
  subst hZ1
  have hI0 : Inv (zsl isqrtPre Z) := by
    rw [zsl_isqrtPre]
    refine ⟨⟨fun y h1 h2 h3 h4 h5 => by simp [h1, h2, h3, h4, h5], rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp <;> nlinarith
  have hμ0 : μ (zsl isqrtPre Z) = Nat.clog 2 ((Z.v 6).toNat + 1) := by
    simp only [μ]; rw [zsl_isqrtPre]; simp; congr 1; omega
  have hloop := zwhile (E := E) (w := w) 42 isqrtBody Inv μ (zcost isqrtBody)
    (by
      rintro Y ⟨-, h0, h1, h2, -, -, h3⟩
      rw [h3]; apply toInt_iv' hw <;> nlinarith)
    (by
      rintro Y ⟨hfr, h0, h1, h2, h4, h5, h3⟩ hd
      have hg : Y.v 40 + 2 ≤ Y.v 41 := by omega
      have hm1 : Y.v 40 + 1 ≤ (Y.v 40 + Y.v 41) / 2 := by omega
      have hm2 : (Y.v 40 + Y.v 41) / 2 + 1 ≤ Y.v 41 := by omega
      have hX45 : Y.v 45 = Z.v 45 := hfr.1 45 (by decide) (by decide) (by decide) (by decide)
        (by decide)
      have hmm : (Y.v 40 + Y.v 41) / 2 * ((Y.v 40 + Y.v 41) / 2) ≤ (Z.v 6 + 1) ^ 2 := by nlinarith
      have hok : zok w isqrtBody Y := by
        simp [isqrtBody, seqs, zok, zsl]
        refine ⟨⟨by omega, by nlinarith, by nlinarith⟩, ?_⟩
        rw [hX45]; apply bmod_id hw <;> nlinarith
      refine zsl_runs isqrtBody Y hok ?_
      by_cases hc : Y.v 45 - ((Y.v 40 + Y.v 41) / 2) * ((Y.v 40 + Y.v 41) / 2) < 0
      · rw [zsl_isqrtBody_T Y hc]
        rw [hX45] at hc
        refine ⟨⟨⟨fun y h1 h2 h3 h4 h5 => by simp [h1, h2, h3, h4, h5, hfr.1 y h1 h2 h3 h4 h5],
          hfr.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try simp
        · exact h0
        · omega
        · omega
        · exact h4
        · nlinarith
        · simp only [μ]
          simp only [ZS.setv_v]
          simp
          apply clog_half_lt _ _ (by omega)
          have e1 := Int.toNat_of_nonneg (show 0 ≤ Y.v 41 - Y.v 40 by omega)
          rw [Int.toNat_le]
          omega
      · rw [zsl_isqrtBody_F Y hc]
        rw [hX45] at hc
        refine ⟨⟨⟨fun y h1 h2 h3 h4 h5 => by simp [h1, h2, h3, h4, h5, hfr.1 y h1 h2 h3 h4 h5],
          hfr.2⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> try simp
        · omega
        · omega
        · exact h2
        · nlinarith
        · exact h5
        · simp only [μ]
          simp only [ZS.setv_v]
          simp
          apply clog_half_lt _ _ (by omega)
          have e1 := Int.toNat_of_nonneg (show 0 ≤ Y.v 41 - Y.v 40 by omega)
          rw [Int.toNat_le]
          omega)
    (zsl isqrtPre Z) hI0
  rw [hμ0] at hloop
  refine hloop.mono le_rfl ?_
  rintro Y ⟨⟨hfr, h0, h1, h2, h4, h5, h3⟩, hd⟩
  refine ⟨?_, hfr⟩
  have hhi : Y.v 41 = Y.v 40 + 1 := by omega
  rw [hhi] at h5
  have ha : ((Y.v 40).toNat : ℤ) = Y.v 40 := Int.toNat_of_nonneg h0
  have hx : ((Z.v 45).toNat : ℤ) = Z.v 45 := Int.toNat_of_nonneg hX0
  rw [← ha]; congr 1
  rw [Nat.eq_sqrt]
  constructor
  · have : (((Y.v 40).toNat * (Y.v 40).toNat : ℕ) : ℤ) ≤ ((Z.v 45).toNat : ℤ) := by
      push_cast; rw [ha, hx]; nlinarith
    exact_mod_cast this
  · have : ((Z.v 45).toNat : ℤ) < ((((Y.v 40).toNat + 1) * ((Y.v 40).toNat + 1) : ℕ) : ℤ) := by
      push_cast; rw [ha, hx]; nlinarith
    exact_mod_cast this

theorem zcost_isqrtPre : zcost isqrtPre ≤ 20 := by simp [isqrtPre, seqs, zcost, cC_0, cC_1]
theorem zcost_isqrtBody : zcost isqrtBody ≤ 40 := by
  simp [isqrtBody, seqs, zcost, cC_1]
  have : cC 2 ≤ 2 * Nat.log 2 (2 : ℤ).natAbs + 7 := cC_le 2
  norm_num at this; omega

end RS3_RR
end


