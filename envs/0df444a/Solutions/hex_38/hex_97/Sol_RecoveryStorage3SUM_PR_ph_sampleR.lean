-- Prove2me | solution 1 for RecoveryStorage3SUM.PR.ph_sampleR
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:48:14.533192+00:00
-- url     : https://prove2.me/submissions/3f4976ba-ad88-4559-a9e9-c822ba7e6187

import Mathlib
import Definitions.hex_06.hex_02.Def_RecoveryStorage3SUM_PR

set_option autoImplicit false

namespace RS3_PR3

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Sampler RS3_RR
  RecoveryStorage3SUM.PR
open RecoveryStorage3SUM.Variant (fySteps swapL sampleR)

variable {w : ℕ} {E : Env}

/-! ## Natural-number words and exact primitive runs (copied from W4a_Base) -/

abbrev nv (w : ℕ) (a : ℕ) : BitVec w := iv w (a : ℤ)

theorem nv_add (a b : ℕ) : nv w a + nv w b = nv w (a + b) := by
  rw [← iv_add]; rfl

theorem nv_sub (a b : ℕ) (h : b ≤ a) : nv w a - nv w b = nv w (a - b) := by
  rw [← iv_sub]; congr 1; push_cast [Nat.cast_sub h]; ring

theorem nv_toInt {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toInt = a :=
  toInt_iv_nat (by positivity) h

theorem nv_toNat {a : ℕ} (h : (a : ℤ) < 2 ^ (w - 1)) : (nv w a).toNat = a := by
  have hw : (2 : ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  rw [toNat_iv (by positivity) (by linarith)]; simp

theorem nv_nonneg {a : ℕ} (ha : (a : ℤ) < 2 ^ (w - 1)) : 0 ≤ (nv w a).toInt := by
  rw [nv_toInt ha]; positivity

theorem nv_ofNat (a : ℕ) : BitVec.ofNat w a = nv w a := by
  simp [nv, iv, BitVec.ofInt_natCast]

theorem natv {A : St w} {x : Fin NV} {a : ℕ} (h : A.v x = nv w a) (ha : (a : ℤ) < 2 ^ (w - 1)) :
    A.nat x = a := by
  unfold St.nat; rw [h, nv_toInt ha]; simp

theorem v_nv {A : St w} {x : Fin NV} {a : ℕ} (h : (A.v x).toInt = a) : A.v x = nv w a := by
  rw [← iv_toInt (A.v x), h]

theorem Win_lt {k : ℕ} (h : Win w k) : (k : ℤ) < 2 ^ (w - 1) := by
  unfold Win at h
  have : k < 2 ^ (w - 1) := by omega
  exact_mod_cast this

theorem Runs.bind' {s1 s2 : HS} {A A1 : St w} {c c1 k1 k2 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s1 A c k1 (fun B d => B = A1 ∧ d = c1)) (h2 : Runs E s2 A1 c1 k2 P)
    (hk : k1 + k2 ≤ k) : Runs E (.seq s1 s2) A c k P :=
  (Runs.seq h1 (fun _ _ h => h.1 ▸ h.2 ▸ h2)).mono hk (fun _ _ h => h)

theorem Runs.last {s : HS} {A A1 : St w} {c c1 k : ℕ} {P : St w → ℕ → Prop}
    (h1 : Runs E s A c k (fun B d => B = A1 ∧ d = c1)) (hP : P A1 c1) : Runs E s A c k P :=
  h1.mono le_rfl (fun _ _ h => h.1 ▸ h.2 ▸ hP)

theorem r_setc (x : Fin NV) (k : ℤ) (A : St w) (c : ℕ) {u : BitVec w}
    (hu : BitVec.ofInt w k = u) :
    Runs E (.setc x k) A c (cC k) (fun B d => B = A.setv x u ∧ d = c) :=
  hu ▸ Runs.prim (HExec.setc x k A c)

theorem r_mov (x y : Fin NV) (A : St w) (c : ℕ) {u : BitVec w} (hu : A.v y = u) :
    Runs E (.mov x y) A c 2 (fun B d => B = A.setv x u ∧ d = c) :=
  hu ▸ Runs.prim (HExec.mov x y A c)

theorem r_add (x y z : Fin NV) (A : St w) (c : ℕ) {u : BitVec w} (hu : A.v y + A.v z = u) :
    Runs E (.add x y z) A c 1 (fun B d => B = A.setv x u ∧ d = c) :=
  hu ▸ Runs.prim (HExec.add x y z A c)

theorem r_sub (x y z : Fin NV) (A : St w) (c : ℕ) {u : BitVec w} (hu : A.v y - A.v z = u) :
    Runs E (.sub x y z) A c 1 (fun B d => B = A.setv x u ∧ d = c) :=
  hu ▸ Runs.prim (HExec.sub x y z A c)

theorem r_coin (x y : Fin NV) (A : St w) (c : ℕ) {u : BitVec w} (hu : cval E c (A.v y) = u) :
    Runs E (.coin x y) A c 1 (fun B d => B = A.setv x u ∧ d = c + 1) :=
  hu ▸ Runs.prim (HExec.coin x y A c)

theorem r_aget (x : Fin NV) (t : Fin NA) (i : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hW : Win w k) {u : BitVec w} (hu : A.a t k = u) :
    Runs E (.aget x t i) A c 30 (fun B d => B = A.setv x u ∧ d = c) := by
  have hk := Win_lt hW
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aget (E := E) x t i A c h0 (by rw [hn]; exact hW)
  rw [hn, hu] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem r_aset (t : Fin NA) (i y : Fin NV) (A : St w) (c : ℕ) {k : ℕ}
    (hi : A.v i = nv w k) (hW : Win w k) {u : BitVec w} (hu : A.v y = u) :
    Runs E (.aset t i y) A c 30 (fun B d => B = A.seta t k u ∧ d = c) := by
  have hk := Win_lt hW
  have h0 : 0 ≤ (A.v i).toInt := by rw [hi]; exact nv_nonneg hk
  have hn : A.nat i = k := natv hi hk
  have := HExec.aset (E := E) t i y A c h0 (by rw [hn]; exact hW)
  rw [hn, hu] at this
  exact (Runs.prim this).mono (cA_le t) (fun _ _ h => h)

theorem sv_eq (A : St w) (x : Fin NV) (u : BitVec w) : (A.setv x u).v x = u := by simp

theorem sv_ne {A : St w} {x y : Fin NV} (u : BitVec w) (h : x ≠ y) : (A.setv y u).v x = A.v x := by
  simp [h]

/-! ## Pure Fisher–Yates facts -/

theorem swapL_length (l : List ℤ) (i j : ℕ) : (swapL l i j).length = l.length := by
  simp [swapL]

theorem swapL_getD (l : List ℤ) (a b m : ℕ) (ha : a < l.length) (hb : b < l.length) :
    (swapL l a b).getD m 0 =
      if m = b then l.getD a 0 else if m = a then l.getD b 0 else l.getD m 0 := by
  unfold swapL
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set, List.length_set]
  by_cases hmb : m = b
  · subst hmb; simp [hb]
  · by_cases hma : m = a
    · subst hma; simp [Ne.symm hmb, ha, hmb]
    · simp [Ne.symm hmb, Ne.symm hma, hmb, hma]

theorem fy_run_len (ω : Coins) : ∀ (k : ℕ) (l : List ℤ) (t c : ℕ),
    ((fySteps k l t).run ω c).1.length = l.length
  | 0, _, _, _ => rfl
  | k + 1, l, t, c => by
    simp only [fySteps, Sampler.run]; rw [fy_run_len ω k, swapL_length]

theorem fy_run_snd (ω : Coins) : ∀ (k : ℕ) (l : List ℤ) (t c : ℕ),
    ((fySteps k l t).run ω c).2 = c + k
  | 0, _, _, _ => rfl
  | k + 1, l, t, c => by
    simp only [fySteps, Sampler.run]; rw [fy_run_snd ω k]; omega

/-- One more Fisher–Yates step at the end. -/
theorem fy_run_succ (ω : Coins) : ∀ (k : ℕ) (l : List ℤ) (t c : ℕ),
    (fySteps (k + 1) l t).run ω c =
      (swapL ((fySteps k l t).run ω c).1 (t + k)
        (t + k + draw (ω ((fySteps k l t).run ω c).2) (l.length - (t + k))),
        ((fySteps k l t).run ω c).2 + 1)
  | 0, l, t, c => by simp [fySteps, Sampler.run]
  | k + 1, l, t, c => by
    rw [show (fySteps (k + 1 + 1) l t).run ω c =
      (fySteps (k + 1) (swapL l t (t + draw (ω c) (l.length - t))) (t + 1)).run ω (c + 1) from rfl,
      fy_run_succ ω k, swapL_length]
    rw [show (fySteps (k + 1) l t).run ω c =
      (fySteps k (swapL l t (t + draw (ω c) (l.length - t))) (t + 1)).run ω (c + 1) from rfl]
    rw [show t + 1 + k = t + (k + 1) by omega]

/-! ## Generic Fisher–Yates loop on an array slice

`fyHS t`: for `i < k` (`k` in `vFK`): `v := coin(len - i)`, swap `t[off+i]` and `t[off+i+v]`,
where `off` is in `vOFF` and `len` in `vLEN`. Uses only variables `52..63`. -/

def vOFF : Fin NV := 52
def vLEN : Fin NV := 53
def vFK : Fin NV := 54
def vFI : Fin NV := 55
def vFCV : Fin NV := 56
def vFONE : Fin NV := 57
def vFD : Fin NV := 58
def vFV : Fin NV := 59
def vFP : Fin NV := 60
def vFQ : Fin NV := 61
def vFX : Fin NV := 62
def vFY : Fin NV := 63

def fyBody (t : Fin NA) : HS :=
  .seq (.sub vFD vLEN vFI) (.seq (.coin vFV vFD) (.seq (.add vFP vOFF vFI)
    (.seq (.add vFQ vFP vFV) (.seq (.aget vFX t vFP) (.seq (.aget vFY t vFQ)
      (.seq (.aset t vFP vFY) (.aset t vFQ vFX)))))))

def fyHS (t : Fin NA) : HS := forLoop vFI vFK vFCV vFONE (fyBody t)

theorem fyHS_evalFree (t : Fin NA) : (fyHS t).EvalFree := by
  simp [fyHS, fyBody, forLoop, HS.EvalFree]

theorem fyBody_runs (t : Fin NA) (B : St w) (d off len i : ℕ) (L : List ℤ) (hL : L.length = len)
    (hi : i < len) (hW : Win w (off + len)) (hoff : B.v vOFF = nv w off)
    (hlen : B.v vLEN = nv w len) (hI : B.v vFI = nv w i) (hA : ALo B t off L) :
    Runs E (fyBody t) B d 124 (fun B' d' => d' = d + 1 ∧
      ALo B' t off (swapL L i (i + draw (E.ω d) (len - i))) ∧
      (∀ m, (m < off ∨ off + len ≤ m) → B'.a t m = B.a t m) ∧
      (∀ s, s ≠ t → B'.a s = B.a s) ∧ B'.e = B.e ∧
      (∀ x : Fin NV, x.val < 58 → B'.v x = B.v x)) := by
  set V := draw (E.ω d) (len - i) with hVdef
  have hV : V < len - i := draw_lt _ (by omega)
  have hlt := Win_lt hW
  have hlt' : ((len - i : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((len - i : ℕ) : ℤ) ≤ ((off + len : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  have e1 : B.v vLEN - B.v vFI = nv w (len - i) := by rw [hlen, hI, nv_sub _ _ hi.le]
  obtain ⟨B1, hB1⟩ : ∃ B1 : St w, B1 = B.setv vFD (nv w (len - i)) := ⟨_, rfl⟩
  have e2 : cval E d (B1.v vFD) = nv w V := by
    rw [hB1, sv_eq]
    unfold cval; rw [nv_toNat hlt', nv_ofNat]
  obtain ⟨B2, hB2⟩ : ∃ B2 : St w, B2 = B1.setv vFV (nv w V) := ⟨_, rfl⟩
  have e3 : B2.v vOFF + B2.v vFI = nv w (off + i) := by
    rw [hB2, hB1, sv_ne _ (by decide), sv_ne _ (by decide), sv_ne _ (by decide),
      sv_ne _ (by decide), hoff, hI, nv_add]
  obtain ⟨B3, hB3⟩ : ∃ B3 : St w, B3 = B2.setv vFP (nv w (off + i)) := ⟨_, rfl⟩
  have e4 : B3.v vFP + B3.v vFV = nv w (off + i + V) := by
    rw [hB3, hB2, sv_eq, sv_ne _ (by decide), sv_eq, nv_add]
  obtain ⟨B4, hB4⟩ : ∃ B4 : St w, B4 = B3.setv vFQ (nv w (off + i + V)) := ⟨_, rfl⟩
  have hP4 : B4.v vFP = nv w (off + i) := by rw [hB4, sv_ne _ (by decide), hB3, sv_eq]
  have hQ4 : B4.v vFQ = nv w (off + i + V) := by rw [hB4, sv_eq]
  have hWp : Win w (off + i) := hW.mono (by omega)
  have hWq : Win w (off + i + V) := hW.mono (by omega)
  have a4 : B4.a = B.a := by rw [hB4, hB3, hB2, hB1]; rfl
  obtain ⟨B5, hB5⟩ : ∃ B5 : St w, B5 = B4.setv vFX (B.a t (off + i)) := ⟨_, rfl⟩
  obtain ⟨B6, hB6⟩ : ∃ B6 : St w, B6 = B5.setv vFY (B.a t (off + i + V)) := ⟨_, rfl⟩
  obtain ⟨B7, hB7⟩ : ∃ B7 : St w, B7 = B6.seta t (off + i) (B.a t (off + i + V)) := ⟨_, rfl⟩
  obtain ⟨B8, hB8⟩ : ∃ B8 : St w, B8 = B7.seta t (off + i + V) (B.a t (off + i)) := ⟨_, rfl⟩
  refine Runs.bind' (k2 := 123) (r_sub vFD vLEN vFI B d e1) ?_ le_rfl
  rw [← hB1]
  refine Runs.bind' (k2 := 122) (r_coin vFV vFD B1 d e2) ?_ le_rfl
  rw [← hB2]
  refine Runs.bind' (k2 := 121) (r_add vFP vOFF vFI B2 (d + 1) e3) ?_ le_rfl
  rw [← hB3]
  refine Runs.bind' (k2 := 120) (r_add vFQ vFP vFV B3 (d + 1) e4) ?_ le_rfl
  rw [← hB4]
  refine Runs.bind' (k2 := 90) (r_aget vFX t vFP B4 (d + 1) hP4 hWp (u := B.a t (off + i))
    (by rw [a4])) ?_ le_rfl
  rw [← hB5]
  refine Runs.bind' (k2 := 60) (r_aget vFY t vFQ B5 (d + 1) (by rw [hB5, sv_ne _ (by decide), hQ4]) hWq
    (u := B.a t (off + i + V)) (by rw [hB5, St.setv_a, a4])) ?_ le_rfl
  rw [← hB6]
  refine Runs.bind' (k2 := 30) (r_aset t vFP vFY B6 (d + 1) (by rw [hB6, sv_ne _ (by decide),
    hB5, sv_ne _ (by decide), hP4]) hWp (by rw [hB6, sv_eq])) ?_ le_rfl
  rw [← hB7]
  refine Runs.last (r_aset t vFQ vFX B7 (d + 1) (by rw [hB7, St.seta_v, hB6, sv_ne _ (by decide),
    hB5, sv_ne _ (by decide), hQ4]) hWq
    (by rw [hB7, St.seta_v, hB6, sv_ne _ (by decide), hB5, sv_eq])) ?_
  rw [← hB8]
  have a6 : B6.a = B.a := by rw [hB6, hB5, St.setv_a, St.setv_a, a4]
  have e8 : B8.e = B.e := by rw [hB8, hB7, hB6, hB5, hB4, hB3, hB2, hB1]; rfl
  have hB8a : ∀ m, B8.a t m = if m = off + i + V then B.a t (off + i) else
      if m = off + i then B.a t (off + i + V) else B.a t m := by
    intro m; rw [hB8, St.seta_a, hB7, St.seta_a, a6]; simp
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro m hm
    rw [swapL_length] at hm
    rw [hB8a, swapL_getD L i (i + V) m (by omega) (by omega)]
    by_cases h1 : m = i + V
    · rw [if_pos (by omega), if_pos h1]; exact hA i (by omega)
    · rw [if_neg (by omega), if_neg h1]
      by_cases h2 : m = i
      · rw [if_pos (by omega), if_pos h2, show off + i + V = off + (i + V) by omega]
        exact hA (i + V) (by omega)
      · rw [if_neg (by omega), if_neg h2]; exact hA m hm
  · intro m hm
    rw [hB8a, if_neg (by omega), if_neg (by omega)]
  · intro s hs; funext m; rw [hB8, St.seta_a, hB7, St.seta_a, a6]; simp [hs]
  · exact e8
  · intro x hx
    have h58 : ∀ y : Fin NV, 58 ≤ y.val → x ≠ y := fun y hy h => by subst h; omega
    rw [hB8, St.seta_v, hB7, St.seta_v, hB6, sv_ne _ (h58 vFY (by decide)), hB5,
      sv_ne _ (h58 vFX (by decide)), hB4, sv_ne _ (h58 vFQ (by decide)), hB3,
      sv_ne _ (h58 vFP (by decide)), hB2, sv_ne _ (h58 vFV (by decide)), hB1,
      sv_ne _ (h58 vFD (by decide))]

/-- **Generic FY loop spec.** On the slice `t[off .. off+len)` holding `l`, `k ≤ len` steps of
`fyHS t` leave `(fySteps k l 0).run ω c` there and consume coins `c .. c+k`. -/
theorem fy_runs (t : Fin NA) (A : St w) (c off len k : ℕ) (l : List ℤ) (hl : l.length = len)
    (hk : k ≤ len) (hW : Win w (off + len)) (hoff : A.v vOFF = nv w off)
    (hlen : A.v vLEN = nv w len) (hK : (A.v vFK).toInt = k) (hA : ALo A t off l) :
    Runs E (fyHS t) A c (k * 131 + 12) (fun A' c' => c' = c + k ∧
      ALo A' t off ((fySteps k l 0).run E.ω c).1 ∧
      (∀ m, (m < off ∨ off + len ≤ m) → A'.a t m = A.a t m) ∧
      (∀ s, s ≠ t → A'.a s = A.a s) ∧ A'.e = A.e ∧
      (∀ x : Fin NV, x.val < 55 → A'.v x = A.v x)) := by
  have hlt := Win_lt hW
  have hkN : (k : ℤ) < 2 ^ (w - 1) := by
    have : (k : ℤ) ≤ ((off + len : ℕ) : ℤ) := by exact_mod_cast (by omega)
    omega
  let Inv : ℕ → St w → ℕ → Prop := fun j B d => d = c + j ∧
    ALo B t off ((fySteps j l 0).run E.ω c).1 ∧
    (∀ m, (m < off ∨ off + len ≤ m) → B.a t m = A.a t m) ∧
    (∀ s, s ≠ t → B.a s = A.a s) ∧ B.e = A.e ∧ (∀ x : Fin NV, x.val < 55 → B.v x = A.v x)
  have H := forLoop_runs (E := E) vFI vFK vFCV vFONE (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (fyBody t) k 124 hkN Inv ?_ ?_ A c
    ⟨by simp, hA, fun _ _ => rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩ hK
  · exact H.mono (by omega) (fun _ _ h => h.1)
  · rintro j B d x u hx ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, h4, h5, fun y hy => ?_⟩
    simp only [St.setv_v]
    rw [if_neg (by rintro rfl; rcases hx with rfl | rfl | rfl <;> exact absurd hy (by decide))]
    exact h6 y hy
  · intro j hj B d ⟨h1, h2, h3, h4, h5, h6⟩ hi _ _
    have hoffB : B.v vOFF = nv w off := by rw [h6 vOFF (by decide), hoff]
    have hlenB : B.v vLEN = nv w len := by rw [h6 vLEN (by decide), hlen]
    have hIB : B.v vFI = nv w j := v_nv hi
    have hLl : ((fySteps j l 0).run E.ω c).1.length = len := by rw [fy_run_len, hl]
    refine (fyBody_runs t B d off len j _ hLl (by omega) hW hoffB hlenB hIB h2).mono le_rfl ?_
    rintro B' d' ⟨g1, g2, g3, g4, g5, g6⟩
    refine ⟨⟨by omega, ?_, fun m hm => (g3 m hm).trans (h3 m hm),
      fun s hs => (g4 s hs).trans (h4 s hs), g5.trans h5,
      fun x hx => (g6 x (by omega)).trans (h6 x hx)⟩, g6 _ (by decide), g6 _ (by decide),
      g6 _ (by decide)⟩
    rw [fy_run_succ, fy_run_snd, Nat.zero_add, hl, ← h1]
    exact g2

/-! ## Phase P3: `RV := AS`, then `s` FY steps on `RV[0..n)` -/

def phR : HS :=
  .seq (copyArr aAS aRV vFI vN vFCV vFONE vFX) (.seq (.setc vOFF 0) (.seq (.mov vLEN vN)
    (.seq (.mov vFK vS) (fyHS aRV))))

theorem phR_evalFree : phR.EvalFree := by
  simp [phR, copyArr, fyHS, fyBody, forLoop, HS.EvalFree]

theorem n_le_bigI (cfg : VCfg) (n : ℕ) : n ≤ bigI cfg n := by
  unfold bigI
  have h1 : n ≤ (n + 2) ^ 10 :=
    (Nat.le_succ_of_le (Nat.le_succ n)).trans (Nat.le_self_pow (by norm_num) _)
  exact h1.trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))

theorem sampleR_run (s : ℕ) (as : List ℤ) (ω : Coins) (c : ℕ) :
    (sampleR s as).run ω c = (((fySteps s as 0).run ω c).1.take s, ((fySteps s as 0).run ω c).2) := by
  unfold sampleR Sampler.map; rw [Sampler.run_bind]; rfl

theorem S_par_frame (X : PCtx) (A A' : St X.w) (hv : ∀ x : Fin NV, x.val < 16 → A'.v x = A.v x)
    (ha : A'.a aAS = A.a aAS) (hb : A'.a aBS = A.a aBS) (h : X.S_par A) : X.S_par A' := by
  obtain ⟨⟨i1, i2, i3, i4, i5⟩, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ := h
  unfold VI at *
  refine ⟨⟨?_, ?_, fun i hi => by rw [ha]; exact i3 i hi, fun i hi => by rw [hb]; exact i4 i hi,
    ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> unfold VI <;>
    first
    | (rw [hv vN (by decide)]; assumption)
    | (rw [hv vWH (by decide)]; assumption)
    | (rw [hv vBR (by decide)]; assumption)
    | (rw [hv vLG (by decide)]; assumption)
    | (rw [hv vTAU (by decide)]; assumption)
    | (rw [hv vL (by decide)]; assumption)
    | (rw [hv vS (by decide)]; assumption)
    | (rw [hv vRP (by decide)]; assumption)
    | (rw [hv vK (by decide)]; assumption)
    | (rw [hv vJ (by decide)]; assumption)
    | (rw [hv vNA (by decide)]; assumption)
    | (rw [hv vT (by decide)]; assumption)
    | (rw [hv vTH (by decide)]; assumption)

theorem phR_runs (X : PCtx) (hG : X.Good) (A : St X.w) (hp : X.S_par A) (hE : X.ExtInit A) :
    Runs X.E phR A 0 (200 * X.sh0) (fun A' c' => X.S_R A' ∧ X.ExtInit A' ∧ c' = X.c1) := by
  have hp0 := hp
  obtain ⟨⟨hN, -, hAS, -, -⟩, -, -, -, hS, -⟩ := hp
  have hWin : Win X.w X.n := hG.2.1.2.2.1.mono ((n_le_bigI _ _).trans (Nat.le_add_right _ _))
  have hNlt := Win_lt hWin
  have hs : X.cfg.s X.n ≤ X.n := min_le_right _ _
  have hNv : A.v vN = nv X.w X.n := v_nv hN
  have hSv : A.v vS = nv X.w (X.cfg.s X.n) := v_nv hS
  have hslt : ((X.cfg.s X.n : ℕ) : ℤ) < 2 ^ (X.w - 1) := by
    have : ((X.cfg.s X.n : ℕ) : ℤ) ≤ X.n := by exact_mod_cast hs
    omega
  have hcp := copyArr_runs (E := X.E) aAS aRV (by decide) vFI vN vFCV vFONE vFX (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) X.n hNlt hWin A 0 hN
  refine Runs.seq' hcp ?_ (k2 := 2 + 2 + 2 + (X.cfg.s X.n * 131 + 12)) ?_
  · rintro A1 c1 ⟨rfl, he1, hv1, ha1, hrv1⟩
    have hN1 : A1.v vN = nv X.w X.n := by rw [hv1 vN (by decide) (by decide) (by decide) (by decide), hNv]
    have hS1 : A1.v vS = nv X.w (X.cfg.s X.n) := by
      rw [hv1 vS (by decide) (by decide) (by decide) (by decide), hSv]
    refine Runs.bind' (k1 := cC 0) (k2 := 2 + (2 + (X.cfg.s X.n * 131 + 12)))
      (r_setc vOFF 0 A1 0 (u := nv X.w 0) (by simp)) ?_ (by rw [cC_0]; omega)
    refine Runs.bind' (k2 := 2 + (X.cfg.s X.n * 131 + 12)) (r_mov vLEN vN _ 0 (u := nv X.w X.n) (by rw [sv_ne _ (by decide), hN1])) ?_
      le_rfl
    refine Runs.bind' (k2 := X.cfg.s X.n * 131 + 12) (r_mov vFK vS _ 0 (u := nv X.w (X.cfg.s X.n))
      (by rw [sv_ne _ (by decide), sv_ne _ (by decide), hS1])) ?_ le_rfl
    set A4 := ((A1.setv vOFF (nv X.w 0)).setv vLEN (nv X.w X.n)).setv vFK (nv X.w (X.cfg.s X.n))
      with hA4
    have hA4a : A4.a = A1.a := rfl
    have hA4e : A4.e = A1.e := rfl
    have hfy := fy_runs (E := X.E) aRV A4 0 0 X.n (X.cfg.s X.n) X.as rfl hs (by simpa using hWin)
      (by rw [hA4, sv_ne _ (by decide), sv_ne _ (by decide), sv_eq])
      (by rw [hA4, sv_ne _ (by decide), sv_eq]) (by rw [hA4, sv_eq, nv_toInt hslt]) (by
        intro i hi
        rw [hA4a, hrv1, if_pos (by simpa using hi), Nat.zero_add]
        have := hAS i hi; rwa [Nat.zero_add] at this)
    refine hfy.mono le_rfl ?_
    rintro A' c' ⟨g1, g2, g3, g4, g5, g6⟩
    have hvA : ∀ x : Fin NV, x.val < 16 → A'.v x = A.v x := by
      intro x hx
      have h52 : ∀ y : Fin NV, 16 ≤ y.val → x ≠ y := fun y hy h => by subst h; omega
      rw [g6 x (by omega), hA4, sv_ne _ (h52 vFK (by decide)), sv_ne _ (h52 vLEN (by decide)),
        sv_ne _ (h52 vOFF (by decide))]
      exact hv1 x (h52 vFI (by decide)) (h52 vFCV (by decide)) (h52 vFONE (by decide))
        (h52 vFX (by decide))
    refine ⟨⟨S_par_frame X A A' hvA ?_ ?_ hp0, ?_⟩, ?_, ?_⟩
    · rw [g4 aAS (by decide), hA4a, ha1 aAS (by decide)]
    · rw [g4 aBS (by decide), hA4a, ha1 aBS (by decide)]
    · intro i hi
      unfold PCtx.Rl at hi ⊢
      rw [sampleR_run] at hi ⊢
      rw [List.length_take] at hi
      have hi' : i < ((fySteps (X.cfg.s X.n) X.as 0).run X.ω 0).1.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega),
        ← List.getD_eq_getElem?_getD]
      exact g2 i hi'
    · intro m; rw [g5, hA4e, he1]; exact hE m
    · rw [g1]; unfold PCtx.c1; rw [sampleR_run, fy_run_snd]
  · unfold PCtx.sh0; have := Nat.mul_le_mul_right 131 hs; omega

end RS3_PR3

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param RecoveryStorage3SUM.FN
  RecoveryStorage3SUM.Sampler RS3_RR RecoveryStorage3SUM.PR in
theorem solution (S : PSt) : ∃ ph : HS, ph.EvalFree ∧ ∃ κ : ℕ, ∀ X : PCtx, X.S = S → X.Good →
    X.cfg.n0 < X.n → ∀ (A : St X.w), X.S_par A → X.ExtInit A →
    Runs X.E ph A 0 (κ * X.sh0) (fun A' c' => X.S_R A' ∧ X.ExtInit A' ∧ c' = X.c1) :=
  ⟨RS3_PR3.phR, RS3_PR3.phR_evalFree, 200, fun X _ hG _ A hp hE => RS3_PR3.phR_runs X hG A hp hE⟩
