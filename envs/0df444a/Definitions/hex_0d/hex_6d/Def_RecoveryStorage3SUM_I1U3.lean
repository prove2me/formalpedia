-- Prove2me | Definitions.hex_0d.hex_6d.Def_RecoveryStorage3SUM_I1U3
-- name    : RecoveryStorage3SUM_I1U3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:38:15.163648+00:00
-- url     : https://prove2.me/theorems/0d6d8c22-30fc-49c3-a34c-f230913c5465
-- title:
--   Guest interpreter with address width and copy-on-write images
-- statement:
--   The final form of the verified guest interpreter. Guest instruction operands may be arbitrary constants: an address width $w_a\ge w_g$ bounds all addresses touched by the guest, while indirect addresses are $w_g$-bit words. Guest memory is accessed through an abstract image with read and write blocks. Two images are provided:
--
--   1. an exact piecewise translation of guest cells into a fresh host region, used to run a preprocessing guest;
--   2. a copy-on-write image over a stored host region: stored cells are read in place modulo $2^{w_g}$ until the guest writes them, and writes go to shadow slots of the call's fresh region, so the stored region is provably unchanged after the call. This is used to run a query guest on a stored table without copying it.
--
--   The main theorems simulate a halting guest run with $O(1)$ host steps per guest step.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_3c.hex_17.Def_RecoveryStorage3SUM_I1U2

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def TV : Fin NV := 58

theorem InGr_mono {w w' : ℕ} (h : w ≤ w') {z : ℤ} (hz : InGr w z) : InGr w' z := by
  obtain ⟨h1, h2⟩ := hz
  have : (2:ℤ) ^ (w - 1) ≤ 2 ^ (w' - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor <;> omega

structure ICtx where
  E : Env
  wh : ℕ
  wg : ℕ
  wa : ℕ
  J : ZS → Prop
  img : ZS → ℤ → ℤ
  rdB : HS
  wrB : HS
  cT : ℕ
  evB : HS
  cE : ℕ
  cnB : HS
  cN : ℕ
  ωc : Coins
  Ng : ℕ
  fg : ℕ → ℕ
  hwg : 1 ≤ wg
  hwa : wg ≤ wa
  hW : 2 * wg + 2 ≤ wh
  hcT : 1 ≤ cT

  img_fr : ∀ Z Z', (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) → Z'.e = Z.e → img Z' = img Z

  jframe : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
    (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) → Z'.e = Z.e → J Z'

  rd : ∀ Z z, J Z → InGr wa z → Z.v TIN = z → Z.v MV = 2 ^ wg →
    ZRuns E wh rdB Z (cT - 1) (fun Z' => Z'.v TOUT = img Z z ∧ Agr Z Z')

  wr : ∀ Z z (x : ℕ), J Z → InGr wa z → x < 2 ^ wg → Z.v TIN = z → Z.v TV = x →
    Z.v MV = 2 ^ wg →
    ZRuns E wh wrB Z (cT - 1) (fun Z' => (∀ y : Fin NV, (y : ℕ) < 56 → Z'.v y = Z.v y) ∧
      Z'.a = Z.a ∧ (∀ z', InGr wa z' → img Z' z' = if z' = z then (x : ℤ) else img Z z') ∧ J Z')
  ev : ∀ Z x, J Z → InGr wg x → Z.v EIN = x → Z.v MV = 2 ^ wg →
    ZRuns E wh evB Z cE (fun Z' => Z'.v EOUT = ((evalV Ng fg x % 2 ^ wg : ℕ) : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
      (∀ z, InGr wa z → img Z' z = img Z z) ∧ J Z')
  cn : ∀ Z (m k : ℕ), J Z → m < 2 ^ wg → (k : ℤ) < 2 ^ (wh - 2) → Z.v CIN = m → Z.v CIX = k →
    ZRuns E wh cnB Z cN (fun Z' => Z'.v COUT = (draw (ωc k) m : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Z'.v y = Z.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
      (∀ z, InGr wa z → img Z' z = img Z z) ∧ J Z')

theorem ICtx.img_agr (K : ICtx) {Zs Z : ZS} (h : Agr Zs Z) : K.img Z = K.img Zs :=
  K.img_fr Zs Z (fun y hy => h.2.2 y (by omega)) h.2.1

theorem ICtx.img_setv_hi (K : ICtx) (Zs : ZS) (y : Fin NV) (hy : 40 ≤ (y : ℕ)) (u : ℤ) :
    K.img (Zs.setv y u) = K.img Zs :=
  K.img_fr Zs _ (fun x hx => by simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; omega)]) rfl

structure IState (K : ICtx) (Pg : List OInstr) (gc : ℕ) (Zs : ZS) (pc : ℕ)
    (mg : ℤ → BitVec K.wg) (r : ℤ) : Prop where
  hpc : Zs.v PC = ((min pc Pg.length : ℕ) : ℤ)
  hlen : Zs.v LEN = Pg.length
  hM : Zs.v MV = 2 ^ K.wg
  hMh : Zs.v MH = 2 ^ (K.wg - 1)
  hrun : Zs.v RUN = r
  hone : Zs.v ONE = 1
  hgc : Zs.v GC = gc
  hcode : ∀ p < Pg.length, ∀ f, Zs.a (CA f) p = encF Pg.length (Pg.getD p (.base .halt)) f
  hG : ∀ z, InGr K.wa z → K.img Zs z = ((mg z).toNat : ℤ)
  hJ : K.J Zs

section
variable {K : ICtx} {Pg : List OInstr} {g : ℕ} {pc : ℕ} {mg : ℤ → BitVec K.wg} {r : ℤ}

theorem IState.frame {Zs Zs' : ZS} (h : IState K Pg g Zs pc mg r)
    (hv : ∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 46 ∨ (y : ℕ) = 54 → Zs'.v y = Zs.v y)
    (ha : ∀ f, Zs'.a (CA f) = Zs.a (CA f))
    (he : ∀ z, InGr K.wa z → K.img Zs' z = K.img Zs z) (hJ : K.J Zs') :
    IState K Pg g Zs' pc mg r where
  hpc := (hv PC (by decide) (by decide)).trans h.hpc
  hlen := (hv LEN (by decide) (by decide)).trans h.hlen
  hM := (hv MV (by decide) (by decide)).trans h.hM
  hMh := (hv MH (by decide) (by decide)).trans h.hMh
  hrun := (hv RUN (by decide) (by decide)).trans h.hrun
  hone := (hv ONE (by decide) (by decide)).trans h.hone
  hgc := (hv GC (by decide) (by decide)).trans h.hgc
  hcode p hp f := by rw [ha f]; exact h.hcode p hp f
  hG z hz := by rw [he z hz]; exact h.hG z hz
  hJ := hJ

theorem jframe_agr {Zs Z : ZS} (hJ : K.J Zs) (h : Agr Zs Z) : K.J Z :=
  K.jframe Zs Z hJ (fun y hy => h.2.2 y (by omega)) (fun t _ => by rw [h.1]) h.2.1

theorem IState.agr {Zs Z : ZS} (h : IState K Pg g Zs pc mg r) (hA : Agr Zs Z) :
    IState K Pg g Z pc mg r :=
  h.frame (fun y _ hy => hA.2.2 y (by omega)) (fun f => by rw [hA.1])
    (fun z _ => by rw [K.img_agr hA]) (jframe_agr h.hJ hA)

theorem IState.setv {Zs : ZS} (h : IState K Pg g Zs pc mg r) (x : Fin NV)
    (hx : 46 ≤ (x : ℕ) ∧ (x : ℕ) ≠ 54) (u : ℤ) : IState K Pg g (Zs.setv x u) pc mg r :=
  h.frame (fun y _ hy => by simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; omega)])
    (fun _ => rfl) (fun _ _ => by rw [K.img_setv_hi _ _ (by omega)])
    (K.jframe Zs _ h.hJ (fun y hy => by simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; omega)])
      (fun _ _ => rfl) rfl)

theorem IState.setGC {Zs : ZS} (h : IState K Pg g Zs pc mg r) (g' : ℕ) :
    IState K Pg g' (Zs.setv GC g') pc mg r where
  hpc := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hpc
  hlen := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hlen
  hM := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hM
  hMh := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hMh
  hrun := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hrun
  hone := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hone
  hgc := by simp
  hcode := h.hcode
  hG z hz := by rw [K.img_setv_hi _ _ (by decide)]; exact h.hG z hz
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) rfl

theorem IState.setPC {Zs : ZS} (h : IState K Pg g Zs pc mg r) (pc' : ℕ) :
    IState K Pg g (Zs.setv PC ((min pc' Pg.length : ℕ) : ℤ)) pc' mg r where
  hpc := by simp
  hlen := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hlen
  hM := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hM
  hMh := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hMh
  hrun := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hrun
  hone := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hone
  hgc := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hgc
  hcode := h.hcode
  hG z hz := by rw [K.img_setv_hi _ _ (by decide)]; exact h.hG z hz
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) rfl

theorem IState.setRun {Zs : ZS} (h : IState K Pg g Zs pc mg r) (r' : ℤ) :
    IState K Pg g (Zs.setv RUN r') pc mg r' where
  hpc := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hpc
  hlen := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hlen
  hM := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hM
  hMh := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hMh
  hrun := by simp
  hone := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hone
  hgc := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hgc
  hcode := h.hcode
  hG z hz := by rw [K.img_setv_hi _ _ (by decide)]; exact h.hG z hz
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) rfl

theorem IState.write {Zs Zs' : ZS} (h : IState K Pg g Zs pc mg r) {i : ℤ} (v : BitVec K.wg)
    (hv : ∀ y : Fin NV, (y : ℕ) < 56 → Zs'.v y = Zs.v y) (ha : Zs'.a = Zs.a)
    (himg : ∀ z', InGr K.wa z' → K.img Zs' z' = if z' = i then (v.toNat : ℤ) else K.img Zs z')
    (hJ : K.J Zs') : IState K Pg g Zs' pc (upd mg i v) r where
  hpc := (hv PC (by decide)).trans h.hpc
  hlen := (hv LEN (by decide)).trans h.hlen
  hM := (hv MV (by decide)).trans h.hM
  hMh := (hv MH (by decide)).trans h.hMh
  hrun := (hv RUN (by decide)).trans h.hrun
  hone := (hv ONE (by decide)).trans h.hone
  hgc := (hv GC (by decide)).trans h.hgc
  hcode p hp f := by rw [ha]; exact h.hcode p hp f
  hG z hz := by
    rw [himg z hz, upd_eq]
    by_cases hzi : z = i
    · rw [if_pos hzi, if_pos hzi]
    · rw [if_neg hzi, if_neg hzi]; exact h.hG z hz
  hJ := hJ

end

structure Blk where
  rdB : HS
  wrB : HS
  evB : HS
  cnB : HS

def ICtx.blk (K : ICtx) : Blk := ⟨K.rdB, K.wrB, K.evB, K.cnB⟩

instance : Coe ICtx Blk := ⟨ICtx.blk⟩

@[simp] theorem ICtx.blk_rdB (K : ICtx) : K.blk.rdB = K.rdB := rfl
@[simp] theorem ICtx.blk_wrB (K : ICtx) : K.blk.wrB = K.wrB := rfl
@[simp] theorem ICtx.blk_evB (K : ICtx) : K.blk.evB = K.evB := rfl
@[simp] theorem ICtx.blk_cnB (K : ICtx) : K.blk.cnB = K.cnB := rfl

def rd (K : Blk) (x a : Fin NV) : HS := .seq (.mov TIN a) (.seq K.rdB (.mov x TOUT))

def wr (K : Blk) (a x : Fin NV) : HS := .seq (.mov TIN a) (.seq (.mov TV x) K.wrB)

def evc (K : Blk) : HS := .seq (.mov EIN T2) K.evB

def cnc (K : Blk) : HS := .seq (.mov CIN T1) (.seq (.mov CIX GC) K.cnB)

section
variable (K : ICtx)

theorem hexec_mov {Z : ZS} (x y : Fin NV) {u : ℤ} (hy : Z.v y = u) {c : ℕ} :
    HExec K.E (.mov x y) (Z.emb K.wh) c 2 ((Z.setv x u).emb K.wh) c := by
  have := HExec.mov (E := K.E) x y (Z.emb K.wh) c
  rw [ZS.emb_setv, ← hy]; exact this

theorem rd_run {x a : Fin NV} (ha : (a : ℕ) < 56) {Zs : ZS} {c : ℕ} {z : ℤ}
    (hJ : K.J Zs) (hM : Zs.v MV = 2 ^ K.wg) (hz : InGr K.wa z) (haz : Zs.v a = z) :
    ARun K.E K.wh (rd K x a) Zs c (K.cT + 3)
      (fun Zs' c' => Zs' = Zs.setv x (K.img Zs z) ∧ c' = c) := by
  have hcT := K.hcT
  intro Z hZ
  have e1 : Z.v a = z := (hZ.2.2 a ha).trans haz
  set Z1 := Z.setv TIN z with hZ1
  have hA1 : Agr Zs Z1 := hZ.setv_hi TIN (by decide) z
  have hJ1 : K.J Z1 := jframe_agr hJ hA1
  have hT := K.rd Z1 z hJ1 hz (by simp [Z1]) (by rw [hA1.2.2 MV (by decide), hM]) c
  refine (Runs.step (hexec_mov K TIN a e1) (Runs.seq (k2 := 2) hT ?_)).mono (by omega) (fun _ _ h => h)
  rintro A2 c2 ⟨rfl, Z2, rfl, hout, hA2⟩
  have e2 : Z2.v TOUT = K.img Zs z := by rw [hout, K.img_agr hA1]
  refine ⟨2, _, c2, hexec_mov K x TOUT e2, ⟨_, rfl, _, ⟨rfl, rfl⟩, ?_⟩, le_rfl⟩
  exact (hA1.trans hA2).setv x _

theorem wr_run {a x : Fin NV} (ha : (a : ℕ) < 56) (hx : (x : ℕ) < 56) {Zs : ZS} {c : ℕ}
    {z : ℤ} {v : ℕ} (hJ : K.J Zs) (hM : Zs.v MV = 2 ^ K.wg) (hz : InGr K.wa z)
    (haz : Zs.v a = z) (hxv : Zs.v x = v) (hv : v < 2 ^ K.wg) :
    ARun K.E K.wh (wr K a x) Zs c (K.cT + 3) (fun Zs' c' => c' = c ∧
      (∀ y : Fin NV, (y : ℕ) < 56 → Zs'.v y = Zs.v y) ∧ Zs'.a = Zs.a ∧
      (∀ z', InGr K.wa z' → K.img Zs' z' = if z' = z then (v : ℤ) else K.img Zs z') ∧
      K.J Zs') := by
  have hcT := K.hcT
  intro Z hZ
  have e1 : Z.v a = z := (hZ.2.2 a ha).trans haz
  set Z1 := Z.setv TIN z with hZ1
  have hA1 : Agr Zs Z1 := hZ.setv_hi TIN (by decide) z
  have e2 : Z1.v x = v := by
    rw [hZ1, ZS.setv_v, if_neg (by rintro rfl; exact absurd hx (by decide)), hZ.2.2 x hx, hxv]
  set Z2 := Z1.setv TV v with hZ2
  have hA2 : Agr Zs Z2 := hA1.setv_hi TV (by decide) v
  have hJ2 : K.J Z2 := jframe_agr hJ hA2
  have hT := K.wr Z2 z v hJ2 hz hv
    (by rw [hZ2, ZS.setv_v, if_neg (by decide), hZ1]; simp) (by simp [Z2])
    (by rw [hA2.2.2 MV (by decide), hM]) c
  refine (Runs.step (hexec_mov K TIN a e1) (Runs.step (hexec_mov K TV x e2) hT)).mono
    (by omega) ?_
  rintro A3 c3 ⟨rfl, Z3, rfl, hv3, ha3, himg, hJ3⟩
  refine ⟨Z3, rfl, Z3, ⟨rfl, fun y hy => ?_, ?_, fun z' hz' => ?_, hJ3⟩, Agr.refl _⟩
  · rw [hv3 y hy]; exact hA2.2.2 y hy
  · rw [ha3, hA2.1]
  · rw [himg z' hz', K.img_agr hA2]

theorem evc_run {Zs : ZS} {c : ℕ} {x : ℤ} (hJ : K.J Zs) (hx : InGr K.wg x)
    (h2 : Zs.v T2 = x) (hM : Zs.v MV = 2 ^ K.wg) :
    ARun K.E K.wh (evc K) Zs c (K.cE + 2) (fun Zs' c' => c' = c ∧
      Zs'.v EOUT = ((evalV K.Ng K.fg x % 2 ^ K.wg : ℕ) : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Zs'.v y = Zs.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Zs'.a t = Zs.a t) ∧
      (∀ z, InGr K.wa z → K.img Zs' z = K.img Zs z) ∧ K.J Zs') := by
  intro Z hZ
  have e1 : Z.v T2 = x := (hZ.2.2 T2 (by decide)).trans h2
  set Z1 := Z.setv EIN x with hZ1
  have hA1 : Agr Zs Z1 := hZ.setv_hi EIN (by decide) x
  have hJ1 : K.J Z1 := jframe_agr hJ hA1
  have hT := K.ev Z1 x hJ1 hx (by simp [Z1])
    (by rw [hZ1, ZS.setv_v, if_neg (by decide), hZ.2.2 MV (by decide), hM]) c
  refine (Runs.step (hexec_mov K EIN T2 e1) (hT.mono le_rfl ?_)).mono (by omega)
    (fun _ _ h => h)
  rintro A2 c2 ⟨rfl, Z2, rfl, hout, hv, ha, he, hJ2⟩
  refine ⟨Z2, rfl, Z2, ⟨rfl, hout, fun y h1 h2 h3 => ?_, fun t ht => ?_, fun z hz => ?_, hJ2⟩,
    Agr.refl _⟩
  · rw [hv y h1 h2 h3]; exact hA1.2.2 y h2
  · rw [ha t ht, hA1.1]
  · rw [he z hz, K.img_agr hA1]

theorem cnc_run {Zs : ZS} {c : ℕ} {m k : ℕ} (hJ : K.J Zs) (hm : m < 2 ^ K.wg)
    (hk : (k : ℤ) < 2 ^ (K.wh - 2)) (h1 : Zs.v T1 = m) (hg : Zs.v GC = k) :
    ARun K.E K.wh (cnc K) Zs c (K.cN + 4) (fun Zs' c' => c' = c ∧
      Zs'.v COUT = (draw (K.ωc k) m : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Zs'.v y = Zs.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Zs'.a t = Zs.a t) ∧
      (∀ z, InGr K.wa z → K.img Zs' z = K.img Zs z) ∧ K.J Zs') := by
  intro Z hZ
  have e1 : Z.v T1 = m := (hZ.2.2 T1 (by decide)).trans h1
  have eg : Z.v GC = k := (hZ.2.2 GC (by decide)).trans hg
  set Z1 := Z.setv CIN m with hZ1
  set Z2 := Z1.setv CIX k with hZ2
  have hA1 : Agr Zs Z1 := hZ.setv_hi CIN (by decide) m
  have hA2 : Agr Zs Z2 := hA1.setv_hi CIX (by decide) k
  have hJ2 : K.J Z2 := jframe_agr hJ hA2
  have hT := K.cn Z2 m k hJ2 hm hk (by rw [hZ2, ZS.setv_v, if_neg (by decide), hZ1]; simp)
    (by simp [Z2]) c
  have e2 : Z1.v GC = k := by rw [hZ1, ZS.setv_v, if_neg (by decide), eg]
  refine (Runs.step (hexec_mov K CIN T1 e1) (Runs.step (hexec_mov K CIX GC e2)
    (hT.mono le_rfl ?_))).mono (by omega) (fun _ _ h => h)
  rintro A3 c3 ⟨rfl, Z3, rfl, hout, hv, ha, he, hJ3⟩
  refine ⟨Z3, rfl, Z3, ⟨rfl, hout, fun y h1 h2 h3 => ?_, fun t ht => ?_, fun z hz => ?_, hJ3⟩,
    Agr.refl _⟩
  · rw [hv y h1 h2 h3]; exact hA2.2.2 y h2
  · rw [ha t ht, hA2.1]
  · rw [he z hz, K.img_agr hA2]

end

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

theorem toInt_split {w : ℕ} (hw : 1 ≤ w) (u : BitVec w) :
    u.toInt = if (u.toNat : ℤ) < 2 ^ (w - 1) then (u.toNat : ℤ) else u.toNat - 2 ^ w := by
  rw [BitVec.toInt_eq_toNat_cond]
  have e : (2:ℕ) ^ w = 2 * 2 ^ (w - 1) := by rw [← pow_succ']; congr 1; omega
  have e'' : ((2 ^ (w - 1) : ℕ) : ℤ) = (2:ℤ) ^ (w - 1) := by push_cast; rfl
  by_cases h : 2 * u.toNat < 2 ^ w
  · rw [if_pos h, if_pos (by rw [← e'']; rw [e] at h; omega)]
  · rw [if_neg h, if_neg (by rw [← e'']; rw [e] at h; omega)]; push_cast; rfl

theorem InGr_toInt {w : ℕ} (u : BitVec w) : InGr w u.toInt :=
  ⟨BitVec.le_toInt u, BitVec.toInt_lt⟩

theorem bv_lt {w : ℕ} (u : BitVec w) : (u.toNat : ℤ) < 2 ^ w := by exact_mod_cast u.isLt

section
variable (K : ICtx)

theorem wbig : 2 * ((2:ℤ) ^ K.wg * 2 ^ K.wg) ≤ 2 ^ (K.wh - 1) := by
  have := K.hW
  calc 2 * ((2:ℤ) ^ K.wg * 2 ^ K.wg) = 2 ^ (2 * K.wg + 1) := by ring
    _ ≤ 2 ^ (K.wh - 1) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem mh2 : 2 * (2:ℤ) ^ (K.wg - 1) = 2 ^ K.wg := by
  rw [← pow_succ']; congr 1; have := K.hwg; omega

theorem M_ge : (2:ℤ) ≤ 2 ^ K.wg := by
  have := K.hwg
  calc (2:ℤ) = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ K.wg := pow_le_pow_right₀ (by norm_num) this

theorem MH_bnd : 2 * (2:ℤ) ^ K.wg ≤ 2 ^ (K.wh - 1) := by
  have h1 := wbig K; have h2 := M_ge K; nlinarith

theorem InGr_host {z : ℤ} (hz : InGr K.wg z) :
    -(2:ℤ) ^ (K.wh - 1) ≤ z ∧ z < 2 ^ (K.wh - 1) := by
  have h1 := MH_bnd K; have h2 := mh2 K; have h3 : (0:ℤ) < 2 ^ (K.wg - 1) := by positivity
  obtain ⟨a, b⟩ := hz; constructor <;> nlinarith

end

def adv : HS := .add PC PC ONE

def sgn (x y : Fin NV) : HS := .seq (.sub D y MH) (.ite D (.mov x y) (.sub x y MV))
def cHalt : HS := .setc RUN 0
def cOne (K : Blk) : HS := .seq (.setc T1 1) (.seq (wr K F1 T1) adv)
def opAdd : HS := .seq (.add T1 T1 T2) (.umod T1 T1 MV)
def opSub : HS := .seq (.sub T3 MV T2) (.seq (.add T1 T1 T3) (.umod T1 T1 MV))
def opMul : HS := .seq (.mul T1 T1 T2) (.umod T1 T1 MV)
def opUdiv : HS := .udiv T1 T1 T2
def opUmod : HS := .umod T1 T1 T2

def cAr (K : Blk) (op : HS) : HS :=
  .seq (rd K T1 F2) (.seq (rd K T2 F3) (.seq op (.seq (wr K F1 T1) adv)))
def cLoad (K : Blk) : HS :=
  .seq (rd K T1 F2) (.seq (sgn T2 T1) (.seq (rd K T3 T2) (.seq (wr K F1 T3) adv)))
def cStore (K : Blk) : HS :=
  .seq (rd K T1 F1) (.seq (sgn T2 T1) (.seq (rd K T3 F2) (.seq (wr K T2 T3) adv)))
def cBltz (K : Blk) : HS :=
  .seq (rd K T1 F1) (.seq (.sub D T1 MH) (.ite D adv (.mov PC F2)))

def cCoin (K : Blk) : HS :=
  .seq (rd K T1 F2) (.seq (cnc K) (.seq (.add GC GC ONE) (.seq (wr K F1 COUT) adv)))
def cEval (K : Blk) : HS :=
  .seq (rd K T1 F2) (.seq (sgn T2 T1) (.seq (evc K) (.seq (wr K F1 EOUT) adv)))

def StepPost (K : ICtx) (Pg : List OInstr) (ch pc g : ℕ) (mg : ℤ → BitVec K.wg)
    (Zs' : ZS) (c' : ℕ) : Prop :=
  match ostep K.Ng K.fg K.ωc Pg pc g mg with
  | none => IState K Pg g Zs' pc mg 0 ∧ c' = ch
  | some (pc', g2, mg') => IState K Pg g2 Zs' pc' mg' (-1) ∧ c' = ch

section
variable (K : ICtx) {Pg : List OInstr} {g : ℕ} {pc : ℕ} {mg : ℤ → BitVec K.wg}

theorem fin_wr {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {A X : Fin NV} (hA : (A : ℕ) < 56) (hX : (X : ℕ) < 56) {i : ℤ} (hi : InGr K.wa i)
    (hAi : Zs.v A = i) (v : BitVec K.wg) (hXv : Zs.v X = (v.toNat : ℤ)) {c : ℕ} :
    ARun K.E K.wh (.seq (wr K A X) adv) Zs c (K.cT + 4)
      (fun Zs' c' => IState K Pg g Zs' (pc + 1) (upd mg i v) (-1) ∧ c' = c) := by
  refine ARun.seq' (wr_run K hA hX h.hJ h.hM hi hAi hXv v.isLt) ?_ (k2 := 1) (by omega)
  rintro Zs1 c1 ⟨rfl, hv, ha, himg, hJ1⟩
  have h1 := h.write v hv ha himg hJ1
  refine ARun.sl (s := adv) ⟨by decide, by decide⟩ trivial ⟨?_, rfl⟩
  have e : Zs1.v PC + Zs1.v ONE = ((min (pc + 1) Pg.length : ℕ) : ℤ) := by
    rw [h1.hpc, h1.hone]; push_cast; omega
  simp only [zsl, adv, e]
  exact h1.setPC (pc + 1)

theorem sgn_run {Zs : ZS} {r : ℤ} (h : IState K Pg g Zs pc mg r) {x y : Fin NV}
    (hy : (y : ℕ) < 56) (hyD : y ≠ D) (u : BitVec K.wg) (hyu : Zs.v y = (u.toNat : ℤ)) {c : ℕ} :
    ARun K.E K.wh (sgn x y) Zs c 8
      (fun Zs' c' => Zs' = (Zs.setv D (Zs.v y - Zs.v MH)).setv x u.toInt ∧ c' = c) := by
  have hb := bv_lt u
  have h2 := mh2 K
  have hH := MH_bnd K
  have hsp := toInt_split K.hwg u
  unfold sgn
  refine ARun.slseq (s := .sub D y MH) ⟨hy, by decide⟩ trivial ?_ (k := 7) (by simp [zcost])
  simp only [zsl]
  have hD : (Zs.setv D (Zs.v y - Zs.v MH)).v D = (u.toNat : ℤ) - 2 ^ (K.wg - 1) := by
    simp [hyu, h.hMh]
  have hyv : (Zs.setv D (Zs.v y - Zs.v MH)).v y = (u.toNat : ℤ) := by
    simp only [ZS.setv_v]; rw [if_neg hyD, hyu]
  refine ARun.ite (by decide) ?_ (fun hlt => ?_) (fun hlt => ?_) (ka := 2) (kb := 1) (by omega)
  · rw [hD]; apply toInt_iv' (by have := K.hW; omega) <;> nlinarith
  · refine ARun.sl (s := .mov x y) hy trivial ⟨?_, rfl⟩
    simp only [zsl]; rw [hyv, hsp, if_pos (by rw [hD] at hlt; linarith)]
  · refine ARun.sl (s := .sub x y MV) ⟨hy, by decide⟩ trivial ⟨?_, rfl⟩
    simp only [zsl]
    rw [hyv, hsp, if_neg (by rw [hD] at hlt; linarith)]
    have : (Zs.setv D (Zs.v y - Zs.v MH)).v MV = 2 ^ K.wg := by
      simp only [ZS.setv_v]; rw [if_neg (by decide), h.hM]
    rw [this]

theorem cHalt_run {Zs : ZS} {r : ℤ} (h : IState K Pg g Zs pc mg r) {c : ℕ} :
    ARun K.E K.wh cHalt Zs c 2 (fun Zs' c' => IState K Pg g Zs' pc mg 0 ∧ c' = c) :=
  ARun.sl (s := .setc RUN 0) trivial trivial ⟨h.setRun 0, rfl⟩

theorem cAr_run {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j k : ℤ} (hi : InGr K.wa i) (hj : InGr K.wa j) (hk : InGr K.wa k)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) (hF3 : Zs.v F3 = k) (op : HS) (v : BitVec K.wg)
    (hop : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
      Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
      Low op ∧ zok K.wh op Zs1 ∧ IState K Pg g (zsl op Zs1) pc mg (-1) ∧
        (zsl op Zs1).v F1 = i ∧ (zsl op Zs1).v T1 = (v.toNat : ℤ) ∧ zcost op ≤ 3) {c : ℕ} :
    ARun K.E K.wh (cAr K op) Zs c (3 * K.cT + 13)
      (fun Zs' c' => IState K Pg g Zs' (pc + 1) (upd mg i v) (-1) ∧ c' = c) := by
  unfold cAr
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ h.hM hj hF2) ?_ (k2 := 2 * K.cT + 10)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (K.img Zs j)
  refine ARun.seq' (rd_run K (x := T2) (by decide) h1.hJ h1.hM hk
    (by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact hF3)) ?_ (k2 := K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := h1.setv T2 (by decide) (K.img (Zs.setv T1 (K.img Zs j)) k)
  obtain ⟨hl, hz, h3, h3F, h3T, hc⟩ := hop _ h2
    (by simp only [ZS.setv_v]; rw [if_neg (by decide), if_neg (by decide)]; exact hF1)
    (by simp +decide only [ZS.setv_v, if_true, if_false]; exact h.hG j hj)
    (by simp +decide only [ZS.setv_v, if_true, if_false]; rw [K.img_setv_hi _ _ (by decide)]; exact h.hG k hk)
  exact ARun.slseq hl hz (fin_wr K h3 hpc (by decide) (by decide) hi h3F v h3T) (by omega)

end

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def Kc (K : ICtx) : ℕ := 3 * K.cT + K.cE + K.cN + 40

section
variable (K : ICtx) {Pg : List OInstr} {g : ℕ} {pc : ℕ} {mg : ℤ → BitVec K.wg}

theorem StepPost_some {ch : ℕ} {I : OInstr}
    (hI : Pg.getD pc (.base .halt) = I) {pc' g2 : ℕ} {mg' : ℤ → BitVec K.wg}
    (hst : ostepI K.Ng K.fg K.ωc I pc g mg = some (pc', g2, mg')) {Zs' : ZS} {c' : ℕ}
    (h1 : IState K Pg g2 Zs' pc' mg' (-1)) (h2 : c' = ch) :
    StepPost K Pg ch pc g mg Zs' c' := by
  unfold StepPost ostep; rw [hI, hst]; exact ⟨h1, h2⟩

theorem StepPost_none {ch : ℕ} {I : OInstr}
    (hI : Pg.getD pc (.base .halt) = I) (hst : ostepI K.Ng K.fg K.ωc I pc g mg = none)
    {Zs' : ZS} {c' : ℕ} (h1 : IState K Pg g Zs' pc mg 0) (h2 : c' = ch) :
    StepPost K Pg ch pc g mg Zs' c' := by
  unfold StepPost ostep; rw [hI, hst]; exact ⟨h1, h2⟩

section ops
variable {i j k : ℤ}

theorem op_add : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opAdd ∧ zok K.wh opAdd Zs1 ∧ IState K Pg g (zsl opAdd Zs1) pc mg (-1) ∧
      (zsl opAdd Zs1).v F1 = i ∧ (zsl opAdd Zs1).v T1 = ((mg j + mg k).toNat : ℤ) ∧
      zcost opAdd ≤ 3 := by
  intro Zs1 h hF1 h1 h2
  have ha := bv_lt (mg j); have hb := bv_lt (mg k); have hH := MH_bnd K; have hM2 := M_ge K
  refine ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, ?_, ?_, ?_, ?_, by simp [zcost, opAdd]⟩
  · simp +decide only [opAdd, zok, zsl, ZS.setv_v, if_true, if_false, h1, h2, h.hM]
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [opAdd, zsl]; exact (h.setv T1 (by decide) _).setv T1 (by decide) _
  · simp +decide only [opAdd, zsl, ZS.setv_v, if_false, hF1]
  · simp +decide only [opAdd, zsl, ZS.setv_v, if_true, if_false, h1, h2, h.hM]
    rw [BitVec.toNat_add]; push_cast; rfl

theorem op_sub : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opSub ∧ zok K.wh opSub Zs1 ∧ IState K Pg g (zsl opSub Zs1) pc mg (-1) ∧
      (zsl opSub Zs1).v F1 = i ∧ (zsl opSub Zs1).v T1 = ((mg j - mg k).toNat : ℤ) ∧
      zcost opSub ≤ 3 := by
  intro Zs1 h hF1 h1 h2
  have ha := bv_lt (mg j); have hb := bv_lt (mg k); have hH := MH_bnd K; have hM2 := M_ge K
  have hbn : (mg k).toNat ≤ 2 ^ K.wg := (mg k).isLt.le
  refine ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide, by decide⟩, ?_, ?_, ?_, ?_,
    by simp [zcost, opSub]⟩
  · simp +decide only [opSub, zok, zsl, ZS.setv_v, if_true, if_false, h1, h2, h.hM]
    refine ⟨trivial, trivial, ?_, ?_, ?_, ?_⟩ <;> linarith
  · simp only [opSub, zsl]
    exact ((h.setv T3 (by decide) _).setv T1 (by decide) _).setv T1 (by decide) _
  · simp +decide only [opSub, zsl, ZS.setv_v, if_false, hF1]
  · simp +decide only [opSub, zsl, ZS.setv_v, if_true, if_false, h1, h2, h.hM]
    rw [BitVec.toNat_sub]; push_cast [Nat.cast_sub hbn]; congr 1; ring

theorem op_mul : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opMul ∧ zok K.wh opMul Zs1 ∧ IState K Pg g (zsl opMul Zs1) pc mg (-1) ∧
      (zsl opMul Zs1).v F1 = i ∧ (zsl opMul Zs1).v T1 = ((mg j * mg k).toNat : ℤ) ∧
      zcost opMul ≤ 3 := by
  intro Zs1 h hF1 h1 h2
  have ha := bv_lt (mg j); have hb := bv_lt (mg k); have hH := MH_bnd K; have hM2 := M_ge K
  have hB := wbig K
  have a0 : (0:ℤ) ≤ (mg j).toNat := by positivity
  have b0 : (0:ℤ) ≤ (mg k).toNat := by positivity
  refine ⟨⟨⟨by decide, by decide⟩, by decide, by decide⟩, ?_, ?_, ?_, ?_, by simp [zcost, opMul]⟩
  · simp +decide only [opMul, zok, zsl, ZS.setv_v, if_true, if_false, h1, h2, h.hM]
    refine ⟨trivial, ?_, ?_, ?_, ?_⟩
    · positivity
    · nlinarith
    · linarith
    · linarith
  · simp only [opMul, zsl]; exact (h.setv T1 (by decide) _).setv T1 (by decide) _
  · simp +decide only [opMul, zsl, ZS.setv_v, if_false, hF1]
  · simp +decide only [opMul, zsl, ZS.setv_v, if_true, if_false, h1, h2, h.hM]
    rw [BitVec.toNat_mul]; push_cast; rfl

theorem op_udiv : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opUdiv ∧ zok K.wh opUdiv Zs1 ∧ IState K Pg g (zsl opUdiv Zs1) pc mg (-1) ∧
      (zsl opUdiv Zs1).v F1 = i ∧ (zsl opUdiv Zs1).v T1 = ((mg j / mg k).toNat : ℤ) ∧
      zcost opUdiv ≤ 3 := by
  intro Zs1 h hF1 h1 h2
  have ha := bv_lt (mg j); have hb := bv_lt (mg k); have hH := MH_bnd K; have hM2 := M_ge K
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, by simp [zcost, opUdiv]⟩
  · simp only [opUdiv, zok, h1, h2]
    refine ⟨by positivity, ?_, by positivity, ?_⟩ <;> linarith
  · simp only [opUdiv, zsl]; exact h.setv T1 (by decide) _
  · simp +decide only [opUdiv, zsl, ZS.setv_v, if_false, hF1]
  · simp +decide only [opUdiv, zsl, ZS.setv_v, if_true, h1, h2]
    rw [BitVec.toNat_udiv]; push_cast; rfl

theorem op_umod : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opUmod ∧ zok K.wh opUmod Zs1 ∧ IState K Pg g (zsl opUmod Zs1) pc mg (-1) ∧
      (zsl opUmod Zs1).v F1 = i ∧ (zsl opUmod Zs1).v T1 = ((mg j % mg k).toNat : ℤ) ∧
      zcost opUmod ≤ 3 := by
  intro Zs1 h hF1 h1 h2
  have ha := bv_lt (mg j); have hb := bv_lt (mg k); have hH := MH_bnd K; have hM2 := M_ge K
  refine ⟨⟨by decide, by decide⟩, ?_, ?_, ?_, ?_, by simp [zcost, opUmod]⟩
  · simp only [opUmod, zok, h1, h2]
    refine ⟨by positivity, ?_, by positivity, ?_⟩ <;> linarith
  · simp only [opUmod, zsl]; exact h.setv T1 (by decide) _
  · simp +decide only [opUmod, zsl, ZS.setv_v, if_false, hF1]
  · simp +decide only [opUmod, zsl, ZS.setv_v, if_true, h1, h2]
    rw [BitVec.toNat_umod]; push_cast; rfl

end ops

theorem case_ar {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {I : OInstr} (hI : Pg.getD pc (.base .halt) = I) {i j k : ℤ} (hi : InGr K.wa i)
    (hj : InGr K.wa j) (hk : InGr K.wa k)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) (hF3 : Zs.v F3 = k) (op : HS) (v : BitVec K.wg)
    (hop : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
      Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
      Low op ∧ zok K.wh op Zs1 ∧ IState K Pg g (zsl op Zs1) pc mg (-1) ∧
        (zsl op Zs1).v F1 = i ∧ (zsl op Zs1).v T1 = (v.toNat : ℤ) ∧ zcost op ≤ 3) {c : ℕ}
    (hst : ostepI K.Ng K.fg K.ωc I pc g mg = some (pc + 1, g, upd mg i v)) :
    ARun K.E K.wh (cAr K op) Zs c (Kc K) (StepPost K Pg c pc g mg) :=
  (cAr_run K h hpc hi hj hk hF1 hF2 hF3 op v hop).mono (by unfold Kc; omega)
    (fun _ _ hh => StepPost_some K hI hst hh.1 hh.2)

theorem case_halt {Zs : ZS} (h : IState K Pg g Zs pc mg (-1))
    (hI : Pg.getD pc (.base .halt) = .base .halt) {c : ℕ} :
    ARun K.E K.wh cHalt Zs c (Kc K) (StepPost K Pg c pc g mg) :=
  (cHalt_run K h).mono (by unfold Kc; omega) (fun _ _ hh => StepPost_none K hI rfl hh.1 hh.2)

theorem case_one {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.one i)) (hi : InGr K.wa i)
    (hF1 : Zs.v F1 = i) {c : ℕ} :
    ARun K.E K.wh (cOne K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cOne
  have h1 := h.setv T1 (by decide) 1
  have hv : (1 : BitVec K.wg).toNat = 1 := by have := K.hwg; simp; omega
  refine ARun.slseq (s := .setc T1 1) trivial trivial
    ((fin_wr K h1 hpc (by decide) (by decide) hi
      (by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact hF1) 1
      (by rw [hv]; simp +decide only [ZS.setv_v, if_true])).mono le_rfl
      (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)) (by simp [zcost, cC_1, Kc]; omega)

theorem case_load {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.load i j)) (hi : InGr K.wa i)
    (hj : InGr K.wa j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cLoad K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cLoad
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ h.hM hj hF2) ?_ (k2 := 2 * K.cT + 15)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (K.img Zs j)
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg j)
    (by simp +decide only [ZS.setv_v, if_true]; exact h.hG j hj)) ?_ (k2 := 2 * K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (K.img Zs j)).v T1 -
    (Zs.setv T1 (K.img Zs j)).v MH)).setv T2 (by decide) (mg j).toInt
  refine ARun.seq' (rd_run K (x := T3) (by decide) h2.hJ h2.hM (InGr_mono K.hwa (InGr_toInt (mg j)))
    (by simp +decide only [ZS.setv_v, if_true, if_false])) ?_ (k2 := K.cT + 4) (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  refine (fin_wr K (h2.setv T3 (by decide) _) hpc (by decide) (by decide) hi
    (by simp +decide only [ZS.setv_v, if_false]; exact hF1) (mg (mg j).toInt)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; simp +decide only [ICtx.img_setv_hi]; exact h.hG _ (InGr_mono K.hwa (InGr_toInt _)))).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)

theorem case_store {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.store i j)) (hi : InGr K.wa i)
    (hj : InGr K.wa j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cStore K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cStore
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ h.hM hi hF1) ?_ (k2 := 2 * K.cT + 15)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (K.img Zs i)
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg i)
    (by simp +decide only [ZS.setv_v, if_true]; exact h.hG i hi)) ?_ (k2 := 2 * K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (K.img Zs i)).v T1 -
    (Zs.setv T1 (K.img Zs i)).v MH)).setv T2 (by decide) (mg i).toInt
  refine ARun.seq' (rd_run K (x := T3) (by decide) h2.hJ h2.hM hj
    (by simp +decide only [ZS.setv_v, if_false]; exact hF2)) ?_ (k2 := K.cT + 4) (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  refine (fin_wr K (h2.setv T3 (by decide) _) hpc (by decide) (by decide) (InGr_mono K.hwa (InGr_toInt (mg i)))
    (by simp +decide only [ZS.setv_v, if_false, if_true]) (mg j)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; simp +decide only [ICtx.img_setv_hi]; exact h.hG _ hj)).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)

theorem case_bltz {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i : ℤ} {l : ℕ} (hI : Pg.getD pc (.base .halt) = .base (.bltz i l)) (hi : InGr K.wa i)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = ((min l Pg.length : ℕ) : ℤ)) {c : ℕ} :
    ARun K.E K.wh (cBltz K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cBltz
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ h.hM hi hF1) ?_ (k2 := 8)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have hn := h.hG i hi
  have hb := bv_lt (mg i); have h2 := mh2 K; have hH := MH_bnd K
  have hsp := toInt_split K.hwg (mg i)
  refine ARun.slseq (s := .sub D T1 MH) ⟨by decide, by decide⟩ trivial ?_ (k := 7)
    (by simp [zcost])
  set Zs1 := Zs.setv T1 (K.img Zs i) with hZs1
  have h1 := h.setv T1 (by decide) (K.img Zs i)
  have hD : (zsl (.sub D T1 MH) Zs1).v D = ((mg i).toNat : ℤ) - 2 ^ (K.wg - 1) := by
    simp +decide only [zsl, Zs1, ZS.setv_v, if_true, if_false, hn, h.hMh]
  have h1' := h1.setv D (by decide) (Zs1.v T1 - Zs1.v MH)
  refine ARun.ite (by decide) ?_ (fun hlt => ?_) (fun hlt => ?_) (ka := 1) (kb := 2) (by omega)
  · rw [hD]; apply toInt_iv' (by have := K.hW; omega) <;> nlinarith
  · refine ARun.sl (s := adv) ⟨by decide, by decide⟩ trivial ?_
    have e : (Zs1.setv D (Zs1.v T1 - Zs1.v MH)).v PC + (Zs1.setv D (Zs1.v T1 - Zs1.v MH)).v ONE
        = ((min (pc + 1) Pg.length : ℕ) : ℤ) := by
      rw [h1'.hpc, h1'.hone]; push_cast; omega
    simp only [zsl, adv]; rw [e]
    refine StepPost_some K hI ?_ (h1'.setPC (pc + 1)) rfl
    rw [hD] at hlt
    simp only [ostepI]; rw [if_neg (by rw [hsp, if_pos (by linarith)]; exact not_lt.mpr (by positivity))]
  · refine ARun.sl (s := .mov PC F2) (show (F2 : ℕ) < 56 by decide) trivial ?_
    have e : (Zs1.setv D (Zs1.v T1 - Zs1.v MH)).v F2 = ((min l Pg.length : ℕ) : ℤ) := by
      simp +decide only [Zs1, ZS.setv_v, if_false]; exact hF2
    simp only [zsl]; rw [e]
    refine StepPost_some K hI ?_ (h1'.setPC l) rfl
    rw [hD] at hlt
    simp only [ostepI]; rw [if_pos (by rw [hsp, if_neg (by linarith)]; linarith)]

theorem case_coin {Zs : ZS} (h : IState K Pg g Zs pc mg (-1))
    (hpc : pc < Pg.length) {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.coin i j))
    (hi : InGr K.wa i) (hj : InGr K.wa j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j)
    (hgb : (g : ℤ) < 2 ^ (K.wh - 2)) {c : ℕ} :
    ARun K.E K.wh (cCoin K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cCoin
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ h.hM hj hF2) ?_
    (k2 := K.cT + K.cN + 9) (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have hn := h.hG j hj
  have h1 := h.setv T1 (by decide) (K.img Zs j)
  refine ARun.seq' (cnc_run K h1.hJ (mg j).isLt hgb
    (by simp +decide only [ZS.setv_v, if_true]; exact hn) h1.hgc) ?_ (k2 := K.cT + 5) (by omega)
  rintro Zs3 _ ⟨rfl, hout, hv, ha, he, hJ3⟩
  have h3 : IState K Pg g Zs3 pc mg (-1) :=
    h1.frame (fun y a b => hv y a (by omega) (by rintro rfl; exact absurd b (by decide)))
      (fun f => ha _ (by simp [CA])) he hJ3
  refine ARun.slseq (s := .add GC GC ONE) ⟨by decide, by decide⟩ trivial ?_ (k := K.cT + 4)
    (by simp only [zcost]; omega)
  simp only [zsl]
  have e : Zs3.v GC + Zs3.v ONE = ((g + 1 : ℕ) : ℤ) := by rw [h3.hgc, h3.hone]; push_cast; ring
  rw [e]
  have h4 := h3.setGC (g + 1)
  have hd := draw_le (K.ωc g) (mg j).toNat
  have hv' : (BitVec.ofNat K.wg (draw (K.ωc g) (mg j).toNat)).toNat =
      draw (K.ωc g) (mg j).toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hd (mg j).isLt)
  refine (fin_wr K h4 hpc (by decide) (by decide) hi ?_
    (BitVec.ofNat K.wg (draw (K.ωc g) (mg j).toNat)) ?_).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)
  · simp only [ZS.setv_v]; rw [if_neg (by decide), hv F1 (by decide) (by decide) (by decide)]
    simp +decide only [ZS.setv_v, if_false]; exact hF1
  · rw [hv']; simp only [ZS.setv_v]; rw [if_neg (by decide), hout]

theorem case_eval {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .eval i j) (hi : InGr K.wa i)
    (hj : InGr K.wa j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cEval K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cEval
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ h.hM hj hF2) ?_ (k2 := 2 * K.cT + K.cE + 14)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (K.img Zs j)
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg j)
    (by simp +decide only [ZS.setv_v, if_true]; exact h.hG j hj)) ?_ (k2 := K.cT + K.cE + 6)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (K.img Zs j)).v T1 -
    (Zs.setv T1 (K.img Zs j)).v MH)).setv T2 (by decide) (mg j).toInt
  refine ARun.seq' (evc_run K h2.hJ (InGr_toInt (mg j)) (by simp +decide only [ZS.setv_v, if_true, if_false]) h2.hM)
    ?_ (k2 := K.cT + 4) (by omega)
  rintro Zs3 _ ⟨rfl, hout, hv, ha, he, hJ3⟩
  have h3 : IState K Pg g Zs3 pc mg (-1) :=
    h2.frame (fun y h1 h2 => hv y h1 (by omega) (by rintro rfl; exact absurd h2 (by decide)))
      (fun f => ha _ (by simp [CA])) he hJ3
  refine (fin_wr K h3 hpc (by decide) (by decide) hi ?_
    (BitVec.ofNat K.wg (evalV K.Ng K.fg (mg j).toInt)) ?_).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)
  · rw [hv F1 (by decide) (by decide) (by decide)]
    simp +decide only [ZS.setv_v, if_false]; exact hF1
  · rw [hout, BitVec.toNat_ofNat]

end

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def fetch : HS :=
  .seq (.aget OP (CA 0) PC) (.seq (.aget F1 (CA 1) PC) (.seq (.aget F2 (CA 2) PC)
    (.aget F3 (CA 3) PC)))

def icases (K : Blk) : List HS :=
  [cHalt, cOne K, cAr K opAdd, cAr K opSub, cAr K opMul, cAr K opUdiv, cAr K opUmod, cLoad K,
    cStore K, cBltz K, cCoin K, cEval K]

def body (K : Blk) : HS :=
  .seq (.sub D PC LEN) (.ite D (.seq fetch (chain OP (icases K))) cHalt)

section
variable (K : ICtx) {Pg : List OInstr} {g : ℕ} {pc : ℕ} {mg : ℤ → BitVec K.wg}

theorem Win_bnd {w L : ℕ} (h : Win w L) : (132 + 32 * L : ℤ) ≤ 2 ^ (w - 1) := by
  unfold Win at h; exact_mod_cast (by omega : 132 + 32 * L ≤ 2 ^ (w - 1))

theorem dispatch_run {Zs : ZS} {c : ℕ} {Q : ZS → ℕ → Prop}
    (h : IState K Pg g Zs pc mg (-1))
    (hw : (16:ℤ) < 2 ^ (K.wh - 1)) (j : ℕ) (hj : j < 12) (hop : Zs.v OP = j)
    (hcase : ∀ Zs', IState K Pg g Zs' pc mg (-1) → Zs'.v F1 = Zs.v F1 → Zs'.v F2 = Zs.v F2 →
      Zs'.v F3 = Zs.v F3 → ARun K.E K.wh ((icases K).getD j .skip) Zs' c (Kc K) Q) :
    ARun K.E K.wh (chain OP (icases K)) Zs c (72 + Kc K) Q := by
  refine (chain_run OP (by decide) (by decide) hw (icases K) j Zs c (Kc K) Q
    (by simp [icases]; omega) (by simp [icases]) hop h.hone ?_).mono
    (by simp [icases]) (fun _ _ h => h)
  intro Zs' h1 h2 h3
  refine hcase Zs' (h.frame (fun y a b => h1 y (by rintro rfl; exact absurd b (by decide)))
    (fun f => by rw [h2]) (fun z _ => by
      rw [K.img_fr Zs Zs' (fun y hy => h1 y (by rintro rfl; exact absurd hy (by decide))) h3])
      (K.jframe Zs Zs' h.hJ
      (fun y hy => h1 y (by rintro rfl; exact absurd hy (by decide))) (fun t _ => by rw [h2]) h3)) (h1 F1 (by decide)) (h1 F2 (by decide)) (h1 F3 (by decide))

theorem body_run (hops : ∀ I ∈ Pg, OpsOK K.wa I)
    (hwin : Win K.wh Pg.length) {Zs : ZS} {c : ℕ}
    (h : IState K Pg g Zs pc mg (-1)) (hgb : (g : ℤ) < 2 ^ (K.wh - 2)) :
    ARun K.E K.wh (body K) Zs c (Kc K + 200) (StepPost K Pg c pc g mg) := by
  have hH := Win_bnd hwin
  unfold body
  refine ARun.slseq (s := .sub D PC LEN) ⟨by decide, by decide⟩ trivial ?_ (k := Kc K + 199)
    (by simp only [zcost]; omega)
  simp only [zsl]
  have hD : (Zs.setv D (Zs.v PC - Zs.v LEN)).v D =
      ((min pc Pg.length : ℕ) : ℤ) - Pg.length := by
    simp [h.hpc, h.hlen]
  have h1 := h.setv D (by decide) (Zs.v PC - Zs.v LEN)
  refine ARun.ite (by decide) ?_ (fun hlt => ?_) (fun hlt => ?_) (ka := 194 + Kc K) (kb := 2)
    (by omega)
  · rw [hD]; apply toInt_iv' (by have := K.hW; omega) <;> push_cast <;> omega
  · 
    have hpc : pc < Pg.length := by rw [hD] at hlt; omega
    set Zs1 := Zs.setv D (Zs.v PC - Zs.v LEN) with hZs1
    have hpcv : Zs1.v PC = (pc : ℤ) := by rw [h1.hpc]; push_cast; omega
    have hpc0 : Zs.v PC = (pc : ℤ) := by rw [h.hpc]; push_cast; omega
    have hwp : Win K.wh pc := by unfold Win at hwin ⊢; omega
    have hz : zok K.wh fetch Zs1 := by
      simp +decide only [fetch, zok, zsl, ZS.setv_v, if_false, hpcv, Int.toNat_natCast]
      have : (pc : ℤ) < 2 ^ (K.wh - 1) := by omega
      exact ⟨⟨by positivity, this, hwp⟩, ⟨by positivity, this, hwp⟩, ⟨by positivity, this, hwp⟩,
        ⟨by positivity, this, hwp⟩⟩
    have hcost : zcost fetch ≤ 120 := by
      simp only [zcost, fetch]
      have := cA_le (CA 0); have := cA_le (CA 1); have := cA_le (CA 2); have := cA_le (CA 3)
      omega
    refine ARun.slseq (s := fetch) ⟨(by decide : (PC : ℕ) < 56), (by decide : (PC : ℕ) < 56),
      (by decide : (PC : ℕ) < 56), (by decide : (PC : ℕ) < 56)⟩ hz ?_
      (k := 72 + Kc K) (by omega)
    obtain ⟨I, hI⟩ : ∃ I, Pg.getD pc (.base .halt) = I := ⟨_, rfl⟩
    have hIm : I ∈ Pg := by rw [← hI, List.getD_eq_getElem _ _ hpc]; exact List.getElem_mem hpc
    have hok := hops I hIm
    have hc := fun f => h.hcode pc hpc f
    rw [hI] at hc
    have h2 : IState K Pg g (zsl fetch Zs1) pc mg (-1) := by
      simp only [fetch, zsl]
      exact (((h1.setv OP (by decide) _).setv F1 (by decide) _).setv F2 (by decide) _).setv F3
        (by decide) _
    have hF0 : (zsl fetch Zs1).v OP = encF Pg.length I 0 := by
      simp +decide only [fetch, zsl, ZS.setv_v, if_false, if_true, hpc0, Int.toNat_natCast,
        ZS.setv_a, Zs1]; exact hc 0
    have hF1 : (zsl fetch Zs1).v F1 = encF Pg.length I 1 := by
      simp +decide only [fetch, zsl, ZS.setv_v, if_false, if_true, hpc0, Int.toNat_natCast,
        ZS.setv_a, Zs1]; exact hc 1
    have hF2 : (zsl fetch Zs1).v F2 = encF Pg.length I 2 := by
      simp +decide only [fetch, zsl, ZS.setv_v, if_false, if_true, hpc0, Int.toNat_natCast,
        ZS.setv_a, Zs1]; exact hc 2
    have hF3 : (zsl fetch Zs1).v F3 = encF Pg.length I 3 := by
      simp +decide only [fetch, zsl, ZS.setv_v, if_false, if_true, hpc0, Int.toNat_natCast,
        ZS.setv_a, Zs1]; exact hc 3
    have hw16 : (16:ℤ) < 2 ^ (K.wh - 1) := by omega
    rcases I with I | ⟨i, j⟩
    · cases I with
      | halt =>
        exact dispatch_run K h2 hw16 0 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' _ _ _ => case_halt K h' hI)
      | one i =>
        exact dispatch_run K h2 hw16 1 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 _ _ => case_one K h' hpc hI hok (by rw [e1, hF1]; rfl))
      | add i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K h2 hw16 2 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opAdd (mg j + mg k) (op_add K) rfl)
      | sub i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K h2 hw16 3 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opSub (mg j - mg k) (op_sub K) rfl)
      | mul i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K h2 hw16 4 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opMul (mg j * mg k) (op_mul K) rfl)
      | udiv i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K h2 hw16 5 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opUdiv (mg j / mg k) (op_udiv K) rfl)
      | umod i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K h2 hw16 6 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opUmod (mg j % mg k) (op_umod K) rfl)
      | load i j =>
        obtain ⟨hi, hj⟩ := hok
        exact dispatch_run K h2 hw16 7 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_load K h' hpc hI hi hj (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl))
      | store i j =>
        obtain ⟨hi, hj⟩ := hok
        exact dispatch_run K h2 hw16 8 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_store K h' hpc hI hi hj (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl))
      | bltz i l =>
        exact dispatch_run K h2 hw16 9 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_bltz K h' hpc hI hok (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl))
      | coin i j =>
        obtain ⟨hi, hj⟩ := hok
        exact dispatch_run K h2 hw16 10 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_coin K h' hpc hI hi hj (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) hgb)
    · obtain ⟨hi, hj⟩ := hok
      exact dispatch_run K h2 hw16 11 (by norm_num) (by rw [hF0]; rfl)
        (fun Zs' h' e1 e2 _ => case_eval K h' hpc hI hi hj (by rw [e1, hF1]; rfl)
          (by rw [e2, hF2]; rfl))
  · 
    have hpc : Pg.length ≤ pc := by rw [hD] at hlt; omega
    have hI : Pg.getD pc (.base .halt) = .base .halt := List.getD_eq_default _ _ hpc
    exact (cHalt_run K h1).mono (by omega) (fun _ _ hh => StepPost_none K hI rfl hh.1 hh.2)

end

theorem ZRC.seq {E : Env} {w : ℕ} {a b : HS} {Z : ZS} {c k1 k2 : ℕ} {P1 P2 : ZS → ℕ → Prop}
    (h1 : ZRC E w a Z c k1 P1) (h2 : ∀ Z1 c1, P1 Z1 c1 → ZRC E w b Z1 c1 k2 P2) :
    ZRC E w (.seq a b) Z c (k1 + k2) P2 := by
  refine Runs.seq h1 ?_
  rintro A1 c1 ⟨Z1, rfl, hp⟩
  exact h2 Z1 c1 hp

theorem ZRC.mono {E : Env} {w : ℕ} {s : HS} {Z : ZS} {c k k' : ℕ} {P P' : ZS → ℕ → Prop}
    (h : ZRC E w s Z c k P) (hk : k ≤ k') (hP : ∀ Z' c', P Z' c' → P' Z' c') :
    ZRC E w s Z c k' P' := by
  refine Runs.mono h hk ?_
  rintro A c' ⟨Z', rfl, hp⟩
  exact ⟨Z', rfl, hP _ _ hp⟩

def interpLoop (K : Blk) : HS := .loop RUN (body K)

theorem toInt_run {w : ℕ} (hw : 2 ≤ w) (r : ℤ) (hr : r = -1 ∨ r = 0) :
    (iv w r).toInt = r := by
  apply toInt_iv' (by omega)
  · have : (1:ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
    rcases hr with rfl | rfl <;> omega
  · have : (1:ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
    rcases hr with rfl | rfl <;> omega

theorem loop_run (K : ICtx) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wa I)
    (hwin : Win K.wh Pg.length) :
    ∀ (t pc g : ℕ) (mg mg' : ℤ → BitVec K.wg) (gf : ℕ) (Zs : ZS) (c : ℕ),
      (g : ℤ) + t ≤ 2 ^ (K.wh - 2) →
      IState K Pg g Zs pc mg (-1) → oexecC K.Ng K.fg K.ωc Pg t pc g mg = some (mg', gf) →
      ZRC K.E K.wh (interpLoop K) Zs c (t * (Kc K + 205) + 5)
        (fun Z' c' => ∃ pcf, IState K Pg gf Z' pcf mg' 0 ∧ c' = c) := by
  have hw2 : 2 ≤ K.wh := by have := K.hW; have := K.hwg; omega
  intro t
  induction t with
  | zero => intro pc g mg mg' gf Zs c _ _ hex; simp [oexecC] at hex
  | succ t ih =>
    intro pc g mg mg' gf Zs c hgb h hex
    have hb := body_run K hops hwin (c := c) h (by push_cast at hgb; omega) Zs (Agr.refl _)
    have hneg : ((Zs.emb K.wh).v RUN).toInt < 0 := by
      show (iv K.wh (Zs.v RUN)).toInt < 0
      rw [h.hrun, toInt_run hw2 _ (Or.inl rfl)]; norm_num
    obtain ⟨t1, A1, c1, E1, ⟨Z1, rfl, Zs1, hP, hA⟩, ht1⟩ := hb
    simp only [oexecC] at hex
    unfold StepPost at hP
    rcases hs : ostep K.Ng K.fg K.ωc Pg pc g mg with _ | ⟨pc', g2, mg2⟩
    · rw [hs] at hex hP
      obtain ⟨rfl, rfl⟩ : mg = mg' ∧ g = gf := by simpa using hex
      obtain ⟨h1, rfl⟩ := hP
      have h1' := h1.agr hA
      have hnn : ¬ ((Z1.emb K.wh).v RUN).toInt < 0 := by
        show ¬ (iv K.wh (Z1.v RUN)).toInt < 0
        rw [h1'.hrun, toInt_run hw2 _ (Or.inr rfl)]; norm_num
      refine ⟨t1 + 5 + 5, _, _, HExec.loopT _ _ _ _ _ _ _ _ _ _ hneg E1 (HExec.loopF _ _ _ _ hnn),
        ⟨Z1, rfl, pc, h1', rfl⟩, ?_⟩
      have : t1 + 5 + 5 ≤ (Kc K + 205) + 5 := by omega
      calc t1 + 5 + 5 ≤ (Kc K + 205) + 5 := this
        _ ≤ (t + 1) * (Kc K + 205) + 5 := by nlinarith
    · rw [hs] at hex hP
      obtain ⟨h1, rfl⟩ := hP
      have hle := ostepI_le _ _ _ _ _ _ _ hs
      obtain ⟨t2, A2, c3, E2, hp2, ht2⟩ :=
        ih pc' g2 mg2 mg' gf Z1 c1 (by push_cast at hgb; omega) (h1.agr hA) hex
      refine ⟨t1 + 5 + t2, A2, c3, HExec.loopT _ _ _ _ _ _ _ _ _ _ hneg E1 E2, hp2, ?_⟩
      have : (t + 1) * (Kc K + 205) + 5 = (Kc K + 205) + (t * (Kc K + 205) + 5) := by ring
      omega

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def interpA (B : Blk) (Pg : List OInstr) : HS := .seq (setupN Pg) (interpLoop B)

theorem setupA_run (K : ICtx) (Pg : List OInstr) (hwin : Win K.wh Pg.length) {Zs : ZS}
    {mg : ℤ → BitVec K.wg} (hJ : K.J Zs)
    (hG : ∀ z, InGr K.wa z → K.img Zs z = ((mg z).toNat : ℤ)) (hWG : Zs.v WGV = K.wg)
    {c : ℕ} :
    ZRC K.E K.wh (setupN Pg) Zs c (setupNCost K.wg Pg)
      (fun Z' c' => IState K Pg 0 Z' 0 mg (-1) ∧ c' = c) := by
  have hH := MH_bnd K
  have hM2 := M_ge K
  have hwg := K.hwg
  have hwgl : (K.wg : ℤ) < 2 ^ (K.wh - 1) := by
    have : (K.wg : ℤ) < 2 ^ K.wg := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  set rest : HS := .seq (.setc T1 2) (.seq (.udiv MH MV T1) (.seq (.setc ONE 1)
    (.seq (.setc LEN Pg.length) (.seq (.setc PC 0) (.seq (.setc RUN (-1)) (.setc GC 0)))))) with hrest
  have hsr : setupRestN Pg.length = .seq (.setc MV 1) (.seq (forLoop IX WGV D ONE
      (.add MV MV MV)) rest) := rfl
  have hc2 : cC 2 ≤ 9 := by decide
  have hrc : zcost rest = cC 2 + 1 + cC 1 + cC Pg.length + cC 0 + cC (-1) + cC 0 := by
    simp only [hrest, zcost]; omega
  unfold setupN setupNCost
  rw [hsr]
  have H1 := wcode_run (E := K.E) Pg.length hwin Pg 0 Zs c (by omega) Zs (Agr.refl _)
  refine (ZRC.seq H1 (k2 := zcost (.setc MV 1 : HS) + ((K.wg * (1 + 7) + 12) + zcost rest))
    ?_).mono (by simp only [zcost, hrc, hc2, cC_1, cC_0, cC_m1]; omega) (fun _ _ h => h)
  rintro Z1 c1 ⟨Zs1, ⟨rfl, he, hv, ha, hca⟩, hA⟩

  have e1 : Z1.e = Zs.e := hA.2.1.trans he
  have a1 : Z1.a = Zs1.a := hA.1
  have v1 : ∀ y : Fin NV, (y : ℕ) < 56 → y ≠ T1 → y ≠ IX → Z1.v y = Zs.v y :=
    fun y hy h1 h2 => (hA.2.2 y hy).trans (hv y h1 h2)

  set Z2 := Z1.setv MV 1 with hZ2

  let Inv : ℕ → ZS → Prop := fun k Z => Z.v MV = 2 ^ k ∧ Z.a = Z2.a ∧ Z.e = Z2.e ∧
    ∀ y : Fin NV, y ≠ MV → y ≠ IX → y ≠ D → y ≠ ONE → Z.v y = Z2.v y
  have hL := zfor (E := K.E) (w := K.wh) IX WGV D ONE (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (.add MV MV MV) K.wg 1 hwgl Inv
    (by
      rintro k Z x u hx ⟨h1, h2, h3, h4⟩
      have hxm : MV ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
      refine ⟨by simp [hxm, h1], h2, h3, fun y a b d o => ?_⟩
      simp only [ZS.setv_v]
      rw [if_neg (by rcases hx with rfl | rfl | rfl <;> assumption)]
      exact h4 y a b d o)
    (by
      rintro k _ Z ⟨h1, h2, h3, h4⟩ _ _ _
      refine zsl_runs (.add MV MV MV) Z trivial ⟨⟨?_, h2, h3, fun y a b d o => ?_⟩, ?_, ?_, ?_⟩
      · simp only [zsl, ZS.setv_v, if_true, h1]; ring
      · simp only [zsl, ZS.setv_v, if_neg a]; exact h4 y a b d o
      · simp +decide only [zsl, ZS.setv_v, if_false]
      · simp +decide only [zsl, ZS.setv_v, if_false]
      · simp +decide only [zsl, ZS.setv_v, if_false])
    Z2 ⟨by simp [hZ2], rfl, rfl, fun _ _ _ _ _ => rfl⟩
    (by simp only [hZ2, ZS.setv_v, if_neg (by decide : WGV ≠ MV)]
        rw [v1 WGV (by decide) (by decide) (by decide), hWG])
  refine ZRC.seq (ZRuns.toZRC (zsl_runs (E := K.E) (w := K.wh) (.setc MV 1) Z1 trivial
    (P := fun Z => Z = Z2) rfl) c1) ?_
  rintro _ _ ⟨rfl, h⟩
  rw [h]
  refine ZRC.seq (ZRuns.toZRC hL c1) ?_
  rintro Z3 _ ⟨⟨⟨hM3, ha3, he3, hv3⟩, -⟩, h⟩
  rw [h]
  have hz : zok K.wh rest Z3 := by
    simp +decide only [hrest, zok, zsl, ZS.setv_v, if_true, if_false, hM3]
    exact ⟨trivial, ⟨by positivity, by linarith, trivial, by linarith⟩, trivial⟩
  refine (ZRuns.toZRC (zsl_runs (E := K.E) (w := K.wh) rest Z3 hz
    (P := fun Z => IState K Pg 0 Z 0 mg (-1)) ?_) c1).mono (le_refl _) (fun _ _ h => h)
  have hdiv : (2:ℤ) ^ K.wg / 2 = 2 ^ (K.wg - 1) := by
    rw [← mh2 K]; simp
  have hvar : ∀ y : Fin NV, (y : ℕ) < 40 → (zsl rest Z3).v y = Zs.v y := by
    intro y hy
    · have hs : ∀ x : Fin NV, 40 ≤ (x : ℕ) → y ≠ x := fun x hx e => by subst e; omega
      simp only [hrest, zsl, ZS.setv_v]
      rw [if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)),
        if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)),
        hv3 y (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)),
        hZ2, ZS.setv_v, if_neg (hs _ (by decide))]
      exact v1 y (by omega) (hs _ (by decide)) (hs _ (by decide))
  have hee : (zsl rest Z3).e = Zs.e := by
    simp only [hrest, zsl, ZS.setv_e]; rw [he3, hZ2, ZS.setv_e, e1]
  have hJ4 : K.J (zsl rest Z3) := by
    refine K.jframe Zs _ hJ hvar (fun t ht => ?_) hee
    simp only [hrest, zsl, ZS.setv_a]; rw [ha3, hZ2, ZS.setv_a, a1, ha t ht]
  constructor
  · simp +decide [hrest, zsl]
  · simp +decide [hrest, zsl]
  · simp +decide [hrest, zsl, hM3]
  · simp +decide [hrest, zsl, hM3, hdiv]
  · simp +decide [hrest, zsl]
  · simp +decide [hrest, zsl]
  · simp +decide [hrest, zsl]
  · intro p hp f
    simp only [hrest, zsl, ZS.setv_a]
    rw [ha3, hZ2, ZS.setv_a, a1, hca f p, if_pos ⟨by omega, by omega⟩]; simp
  · intro z hz
    rw [K.img_fr Zs _ hvar hee]; exact hG z hz
  · exact hJ4

theorem interpA_run (K : ICtx) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wa I)
    (hwin : Win K.wh Pg.length) {t : ℕ} (htb : (t : ℤ) ≤ 2 ^ (K.wh - 2))
    {mg mg' : ℤ → BitVec K.wg} (hrun : oexec K.Ng K.fg Pg K.ωc t 0 0 mg = some mg') {Zs : ZS}
    (hJ : K.J Zs) (hG : ∀ z, InGr K.wa z → K.img Zs z = ((mg z).toNat : ℤ))
    (hWG : Zs.v WGV = K.wg) (c : ℕ) :
    ∃ gf, oexecC K.Ng K.fg K.ωc Pg t 0 0 mg = some (mg', gf) ∧
      ZRC K.E K.wh (interpA K Pg) Zs c
        (setupNCost K.wg Pg + (t * (3 * K.cT + K.cE + K.cN + 245) + 5))
        (fun Z' c' => c' = c ∧ Z'.v GC = gf ∧
          (∀ z, InGr K.wa z → K.img Z' z = ((mg' z).toNat : ℤ)) ∧ K.J Z') := by
  obtain ⟨gf, hcx⟩ := oexecC_of_oexec K.Ng K.fg K.ωc Pg t 0 0 mg mg' hrun
  refine ⟨gf, hcx, ?_⟩
  have hk : Kc K + 205 = 3 * K.cT + K.cE + K.cN + 245 := by unfold Kc; omega
  rw [← hk]
  refine ZRC.seq (setupA_run K Pg hwin hJ hG hWG (c := c)) ?_
  rintro Z1 c1 ⟨h1, rfl⟩
  refine (loop_run K Pg hops hwin t 0 0 mg mg' gf Z1 c1 (by push_cast; omega) h1 hcx).mono
    le_rfl ?_
  rintro Z' c' ⟨pcf, hI, rfl⟩
  exact ⟨rfl, hI.hgc, hI.hG, hI.hJ⟩

theorem setupA_cost (wg wa : ℕ) (hwa : wg ≤ wa) (Pg : List OInstr)
    (hops : ∀ I ∈ Pg, OpsOK wa I) :
    setupNCost wg Pg ≤ (Pg.length + 1) * (10 * (wa + Pg.length) + 200) := by
  have := setupN_cost wa Pg hops
  unfold setupNCost at this ⊢
  omega

theorem interpA_coinFree (B : Blk) (Pg : List OInstr) (hrd : B.rdB.CoinFree)
    (hwr : B.wrB.CoinFree) (hev : B.evB.CoinFree) (hcn : B.cnB.CoinFree) :
    (interpA B Pg).CoinFree := by
  have hw := (wcode_free Pg.length Pg 0).1
  simp [interpA, setupN, setupRestN, forLoop, interpLoop, body, icases, chain, fetch,
    cHalt, cOne, cAr, opAdd, opSub, opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cCoin, cEval, rd,
    wr, evc, cnc, sgn, adv, HS.CoinFree, hrd, hwr, hev, hcn, hw]

theorem interpA_evalFree (B : Blk) (Pg : List OInstr) (hrd : B.rdB.EvalFree)
    (hwr : B.wrB.EvalFree) (hev : B.evB.EvalFree) (hcn : B.cnB.EvalFree) :
    (interpA B Pg).EvalFree := by
  have hw := (wcode_free Pg.length Pg 0).2
  simp [interpA, setupN, setupRestN, forLoop, interpLoop, body, icases, chain, fetch,
    cHalt, cOne, cAr, opAdd, opSub, opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cCoin, cEval, rd,
    wr, evc, cnc, sgn, adv, HS.EvalFree, hrd, hwr, hev, hcn, hw]

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

theorem zumodM {E : Env} {w wg : ℕ} (hw : wg < w) (x y m : Fin NV) (Z : ZS)
    (hM : Z.v m = 2 ^ wg) : ZRuns E w (.umod x y m) Z 1 (fun Z' => Z' = Z.setv x (Z.v y % 2 ^ wg)) := by
  intro c
  refine ⟨1, _, c, HExec.umod x y m (Z.emb w) c, ⟨rfl, Z.setv x (Z.v y % 2 ^ wg), ?_, rfl⟩, le_rfl⟩
  rw [ZS.emb_setv]
  congr 1
  show iv w (Z.v y) % iv w (Z.v m) = _
  rw [hM, iv_umod_pow hw]

def rdT (trB : HS) : HS := .seq trB (.eget TOUT TOUT)
def wrT (trB : HS) : HS := .seq trB (.eset TOUT TV)

section tau
variable {E : Env} {wh wg wa : ℕ} {trB : HS} {cTr : ℕ} {τ : ℤ → ℕ} {J : ZS → Prop}

theorem rdT_spec
    (htr : ∀ Z z, J Z → InGr wa z → Z.v TIN = z →
      ZRuns E wh trB Z cTr (fun Z' => Z'.v TOUT = (τ z : ℤ) ∧ Agr Z Z' ∧ Z'.v TV = Z.v TV))
    (hbnd : ∀ z, InGr wa z → (τ z : ℤ) < 2 ^ (wh - 1)) :
    ∀ Z z, J Z → InGr wa z → Z.v TIN = z → Z.v MV = 2 ^ wg →
      ZRuns E wh (rdT trB) Z (cTr + 1) (fun Z' => Z'.v TOUT = Z.e (τ z) ∧ Agr Z Z') := by
  intro Z z hJ hz hin _
  refine ZRuns.seq (htr Z z hJ hz hin) (fun Z1 ⟨h1, hA, _⟩ => ?_)
  refine zsl_runs (.eget TOUT TOUT) Z1 ⟨by rw [h1]; positivity, by rw [h1]; exact hbnd z hz⟩ ?_
  refine ⟨?_, hA.setv_hi TOUT (by decide) _⟩
  simp only [zsl, ZS.setv_v, if_true, h1, Int.toNat_natCast]; rw [hA.2.1]

theorem wrT_spec
    (htr : ∀ Z z, J Z → InGr wa z → Z.v TIN = z →
      ZRuns E wh trB Z cTr (fun Z' => Z'.v TOUT = (τ z : ℤ) ∧ Agr Z Z' ∧ Z'.v TV = Z.v TV))
    (hbnd : ∀ z, InGr wa z → (τ z : ℤ) < 2 ^ (wh - 1))
    (hinj : ∀ z z', InGr wa z → InGr wa z' → τ z = τ z' → z = z')
    (hJf : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) → Z'.a = Z.a →
      Z'.e = Z.e → J Z')
    (hJw : ∀ Z z (u : ℤ), J Z → InGr wa z → J (Z.sete (τ z) u)) :
    ∀ Z z (x : ℕ), J Z → InGr wa z → x < 2 ^ wg → Z.v TIN = z → Z.v TV = x →
      Z.v MV = 2 ^ wg →
      ZRuns E wh (wrT trB) Z (cTr + 1) (fun Z' => (∀ y : Fin NV, (y : ℕ) < 56 → Z'.v y = Z.v y) ∧
        Z'.a = Z.a ∧ (∀ z', InGr wa z' → Z'.e (τ z') = if z' = z then (x : ℤ) else Z.e (τ z')) ∧
        J Z') := by
  intro Z z x hJ hz _ hin hTV _
  refine ZRuns.seq (htr Z z hJ hz hin) (fun Z1 ⟨h1, hA, hV⟩ => ?_)
  refine zsl_runs (.eset TOUT TV) Z1 ⟨by rw [h1]; positivity, by rw [h1]; exact hbnd z hz⟩ ?_
  simp only [zsl, h1, Int.toNat_natCast, hV, hTV]
  refine ⟨fun y hy => hA.2.2 y hy, hA.1, fun z' hz' => ?_, ?_⟩
  · simp only [ZS.sete_e]
    by_cases e : z' = z
    · subst e; simp
    · rw [if_neg (fun h => e (hinj z' z hz' hz h)), if_neg e, hA.2.1]
  · exact hJw Z1 z x (hJf Z Z1 hJ (fun y hy => hA.2.2 y (by omega)) hA.1 hA.2.1) hz

end tau

theorem trPW_spec' {E : Env} {wh wa : ℕ} (hW : 2 * wa + 2 ≤ wh) (hwa : 1 ≤ wa)
    {px ps pl py pb pu : Fin NV}
    (hp : (px : ℕ) < 56 ∧ (ps : ℕ) < 56 ∧ (pl : ℕ) < 56 ∧ (py : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧
      (pu : ℕ) < 56)
    {X0 S0 LN Y0 B0 U : ℕ} (hLN : (LN : ℤ) < 2 ^ (wa - 1)) (Z : ZS) (z : ℤ)
    (hx : Z.v px = X0) (hs : Z.v ps = S0) (hl : Z.v pl = LN) (hy : Z.v py = Y0)
    (hb : Z.v pb = B0) (hu : Z.v pu = U) (hz : InGr wa z) (hin : Z.v TIN = z) :
    ZRuns E wh (trPW px ps pl py pb pu) Z 40
      (fun Z' => Z'.v TOUT = (τPW X0 S0 LN Y0 B0 U z : ℤ) ∧ Agr Z Z' ∧ Z'.v TV = Z.v TV) := by
  have hne : ∀ q : Fin NV, (q : ℕ) < 56 → q ≠ S60 ∧ q ≠ S61 ∧ q ≠ S62 ∧ q ≠ TOUT := by
    intro q hq
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hq (by decide))
  obtain ⟨hx1, hx2, hx3, hx4⟩ := hne px hp.1
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hne ps hp.2.1
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hne pl hp.2.2.1
  obtain ⟨hy1, hy2, hy3, hy4⟩ := hne py hp.2.2.2.1
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hne pb hp.2.2.2.2.1
  obtain ⟨hu1, hu2, hu3, hu4⟩ := hne pu hp.2.2.2.2.2
  obtain ⟨hz1, hz2⟩ := hz
  have hp1 : (2:ℤ) ^ (wa - 1) ≤ 2 ^ (wh - 1) - 2 ^ (wa - 1) - 2 := by
    have : (2:ℤ) ^ (wa - 1) * 8 ≤ 2 ^ (wh - 1) := by
      calc (2:ℤ) ^ (wa - 1) * 8 = 2 ^ (wa - 1 + 3) := by ring
        _ ≤ 2 ^ (wh - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (1:ℤ) ≤ 2 ^ (wa - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hw0 : 0 < wh := by omega
  have hr : ∀ x : ℤ, -(2 ^ (wh - 1) : ℤ) ≤ x → x < 2 ^ (wh - 1) → (iv wh x).toInt = x :=
    fun x h1 h2 => toInt_iv' hw0 h1 h2
  have hLN0 : (0:ℤ) ≤ LN := by positivity
  refine (zsl_runs _ Z ?_ ⟨?_, zsl_agr_hi _ (trPW_hi px ps pl py pb pu) Z, ?_⟩).mono
    (trPW_cost px ps pl py pb pu) (fun _ h => h)
  · simp +decide only [trPW, zok, zsl, ZS.setv_v, if_true, if_false, hin, hx1, hx2, hx3, hx4,
      hs1, hs2, hs3, hs4, hl1, hl2, hl3, hl4, hy1, hy2, hy3, hy4, hb1, hb2, hb3, hb4, hu1, hu2,
      hu3, hu4, hl, true_and]
    have r0 := hr z (by linarith) (by linarith)
    have r1 := hr (z - 1) (by linarith) (by linarith)
    have r2 := hr ((LN : ℤ) - z) (by linarith) (by linarith)
    have r3 := hr ((LN : ℤ) - z + 1) (by linarith) (by linarith)
    simp [r0, r1, r2, r3]
  · simp +decide only [trPW, zsl, ZS.setv_v, if_true, if_false, hin, hx1, hx2, hx3, hx4,
      hs1, hs2, hs3, hs4, hl1, hl2, hl3, hl4, hy1, hy2, hy3, hy4, hb1, hb2, hb3, hb4, hu1, hu2,
      hu3, hu4, hl, hx, hs, hy, hb, hu]
    split_ifs with h1 h2 h3 h4 <;> simp +decide only [ZS.setv_v, if_true] <;>
      first
      | (rw [τPW_neg h1]; ring)
      | (rw [τPW_zero (by omega)])
      | (rw [τPW_big (by omega)]; ring)
      | (rw [τPW_top (by omega)])
      | (rw [τPW_mid (by omega) (by omega)])
  · simp +decide only [trPW, zsl, ZS.setv_v, if_true, if_false]
    split_ifs <;> simp +decide only [ZS.setv_v, if_false]

def cnZero : HS := .setc COUT 0

theorem cnZero_free : cnZero.CoinFree ∧ cnZero.EvalFree := by
  simp [cnZero, HS.CoinFree, HS.EvalFree]

theorem cnZero_cn {E : Env} {wh wg wa : ℕ} (img : ZS → ℤ → ℤ) (J : ZS → Prop)
    (himg : ∀ Z Z', (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) → Z'.e = Z.e → img Z' = img Z)
    (hJf : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) → Z'.a = Z.a →
      Z'.e = Z.e → J Z') :
    ∀ Z (m k : ℕ), J Z → m < 2 ^ wg → (k : ℤ) < 2 ^ (wh - 2) → Z.v CIN = m → Z.v CIX = k →
      ZRuns E wh cnZero Z 2 (fun Z' => Z'.v COUT = (draw ((fun _ => 0 : Coins) k) m : ℤ) ∧
        (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Z'.v y = Z.v y) ∧
        (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
        (∀ z, InGr wa z → img Z' z = img Z z) ∧ J Z') := by
  intro Z m k hJ _ _ _ _
  have hfr : ∀ y : Fin NV, (y : ℕ) < 40 → (Z.setv COUT 0).v y = Z.v y := fun y hy => by
    simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))]
  refine (zsl_runs cnZero Z trivial ⟨?_, fun y _ _ hy => ?_, fun t _ => rfl,
    fun z _ => by simp only [cnZero, zsl]; rw [himg Z _ hfr rfl], ?_⟩).mono (by simp [cnZero, zcost, cC_0])
    (fun _ h => h)
  · simp [cnZero, zsl, draw_zero]
  · simp only [cnZero, zsl, ZS.setv_v]; rw [if_neg hy]
  · exact hJf Z _ hJ hfr rfl rfl

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def cowS (B0 U : ℕ) (z : ℤ) : ℕ := B0 + U * zig z

def cowImg (wg S0 LN B0 U : ℕ) (Z : ZS) (z : ℤ) : ℤ :=
  (if 1 ≤ z ∧ z ≤ LN then
     (if Z.e (cowS B0 U z) % 2 ^ (wg + 1) = 0 then Z.e (S0 + z.toNat - 1)
      else Z.e (cowS B0 U z) % 2 ^ (wg + 1) - 1)
   else Z.e (cowS B0 U z)) % 2 ^ wg

def zigA (pb pu : Fin NV) : HS :=
  .seq (.ite TIN
      (.seq (.setc CS2 0) (.seq (.sub CS1 CS2 TIN) (.seq (.add CS1 CS1 CS1) (.seq (.setc CS2 1)
        (.sub CS1 CS1 CS2)))))
      (.add CS1 TIN TIN))
    (.seq (.mul CS1 pu CS1) (.add CS1 CS1 pb))

def cowPre (pb pu : Fin NV) : HS := .seq (zigA pb pu) (.seq (.eget TOUT CS1) (.add CS2 MV MV))

def cowStored (ps : Fin NV) : HS := .seq (.add CS3 ps TIN) (.seq (.sub CS3 CS3 CS2) (.eget TOUT CS3))

def cowSel (ps : Fin NV) : HS :=
  .seq (.setc CS3 0) (.seq (.sub CS3 CS3 TOUT) (.ite CS3 (.sub TOUT TOUT CS2) (cowStored ps)))

def cowMid (ps pl : Fin NV) : HS :=
  .seq (.setc CS2 1) (.seq (.sub CS3 TIN CS2)
    (.ite CS3 .skip (.seq (.sub CS3 pl TIN) (.ite CS3 .skip (cowSel ps)))))

def cowR (ps pl pb pu : Fin NV) : HS :=
  .seq (cowPre pb pu) (.seq (.umod TOUT TOUT CS2) (.seq (cowMid ps pl) (.umod TOUT TOUT MV)))

def cowW (pl pb pu : Fin NV) : HS :=
  .seq (zigA pb pu) (.seq (.setc CS2 1) (.seq (.sub CS3 TIN CS2)
    (.ite CS3 (.eset CS1 TV) (.seq (.sub CS3 pl TIN) (.ite CS3 (.eset CS1 TV)
      (.seq (.add CS3 TV CS2) (.eset CS1 CS3)))))))

theorem cowR_cost (ps pl pb pu : Fin NV) : zcost (cowPre pb pu) + (1 + (zcost (cowMid ps pl) + 1)) ≤ 47 := by
  simp only [cowPre, cowMid, cowSel, cowStored, zigA, zcost, cC_0, cC_1]; decide

theorem cowW_cost (pl pb pu : Fin NV) : zcost (cowW pl pb pu) ≤ 47 := by
  simp only [cowW, zigA, zcost, cC_0, cC_1]; decide

theorem cow_free (ps pl pb pu : Fin NV) : (cowR ps pl pb pu).CoinFree ∧ (cowR ps pl pb pu).EvalFree ∧
    (cowW pl pb pu).CoinFree ∧ (cowW pl pb pu).EvalFree := by
  simp [cowR, cowW, cowPre, cowMid, cowSel, cowStored, zigA, HS.CoinFree, HS.EvalFree]

theorem zig_int {z : ℤ} : (zig z : ℤ) = if 0 ≤ z then 2 * z else -2 * z - 1 := by
  unfold zig; split_ifs <;> omega

theorem zig_le {wa : ℕ} (hwa : 1 ≤ wa) {z : ℤ} (hz : InGr wa z) : (zig z : ℤ) ≤ 2 ^ wa := by
  obtain ⟨h1, h2⟩ := hz
  have e : (2:ℤ) ^ wa = 2 * 2 ^ (wa - 1) := by rw [← pow_succ']; congr 1; omega
  rw [zig_int]; split_ifs <;> omega

theorem zig_inj {a b : ℤ} (h : zig a = zig b) : a = b := by
  unfold zig at h; split_ifs at h <;> omega

theorem cowS_inj {B0 U : ℕ} (hU : 1 ≤ U) {a b : ℤ} (h : cowS B0 U a = cowS B0 U b) : a = b :=
  zig_inj (Nat.eq_of_mul_eq_mul_left (show 0 < U by omega) (by unfold cowS at h; omega))

section cow
variable {E : Env} {wh wg wa : ℕ} {ps pl pb pu : Fin NV} {S0 LN B0 U : ℕ}

theorem cow_hne {q : Fin NV} (hq : (q : ℕ) < 56) :
    q ≠ CS1 ∧ q ≠ CS2 ∧ q ≠ CS3 ∧ q ≠ TIN ∧ q ≠ TOUT ∧ q ≠ TV := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hq (by decide))

theorem cowMid_spec {A : ℤ} (hp : (ps : ℕ) < 56 ∧ (pl : ℕ) < 56) (hw0 : 0 < wh)
    (hA8 : A * 8 ≤ 2 ^ (wh - 1)) (hLN : (LN : ℤ) < A) (hSL : (S0 : ℤ) + LN ≤ 2 ^ (wh - 1))
    (Z : ZS) (z t : ℤ) (hz1 : -A ≤ z) (hz2 : z < A) (ht0 : 0 ≤ t) (ht1 : t < 4 * A)
    (hin : Z.v TIN = z) (ht : Z.v TOUT = t) (hs : Z.v ps = S0) (hl : Z.v pl = LN) :
    ZRuns E wh (cowMid ps pl) Z (zcost (cowMid ps pl)) (fun Z' => Z'.v TOUT =
      (if 1 ≤ z ∧ z ≤ LN then (if t = 0 then Z.e (S0 + z.toNat - 1) else t - 1) else t) ∧
      Agr Z Z') := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := cow_hne hp.1
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := cow_hne hp.2
  have hr : ∀ x : ℤ, -(2 ^ (wh - 1) : ℤ) ≤ x → x < 2 ^ (wh - 1) → (iv wh x).toInt = x :=
    fun x h1 h2 => toInt_iv' hw0 h1 h2
  have hagr := zsl_agr_hi (cowMid ps pl) (by simp only [cowMid, cowSel, cowStored, HiW]; decide) Z
  have hA0 : 0 ≤ A := by omega
  refine zsl_runs _ Z ?_ ⟨?_, hagr⟩
  · simp +decide only [cowMid, cowSel, cowStored, zok, zsl, ZS.setv_v, if_true, if_false, hin, ht,
      hs, hl, s1, s2, s3, s4, s5, s6, l1, l2, l3, l4, l5, l6, true_and, and_true]
    split_ifs <;> (repeat' apply And.intro) <;>
      first | exact hr _ (by omega) (by omega) | trivial | omega
  · by_cases c1 : z - 1 < 0
    · simp +decide only [cowMid, cowSel, cowStored, zsl, ZS.setv_v, if_true, if_false, hin, ht,
        c1]
      rw [if_neg (by omega)]
    by_cases c2 : (LN : ℤ) - z < 0
    · simp +decide only [cowMid, cowSel, cowStored, zsl, ZS.setv_v, if_true, if_false, hin, ht,
        hl, l1, l2, l3, l4, l5, l6, c1, c2]
      rw [if_neg (by omega)]
    rw [if_pos (by omega)]
    by_cases c3 : 0 - t < 0
    · simp +decide only [cowMid, cowSel, cowStored, zsl, ZS.setv_v, if_true, if_false, hin, ht,
        hl, l1, l2, l3, l4, l5, l6, c1, c2, c3]
      rw [if_neg (by omega)]
    · simp +decide only [cowMid, cowSel, cowStored, zsl, ZS.setv_v, if_true, if_false, hin, ht,
        hl, hs, l1, l2, l3, l4, l5, l6, s1, s2, s3, s4, s5, s6, c1, c2, c3, ZS.setv_e]
      rw [if_pos (by omega)]
      congr 1
      omega

theorem cowR_spec (hwg : 1 ≤ wg) (hW : 2 * wa + 2 ≤ wh) (hwa : wg ≤ wa)
    (hp : (ps : ℕ) < 56 ∧ (pl : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧ (pu : ℕ) < 56)
    (hLN : (LN : ℤ) < 2 ^ (wa - 1)) (hSB : S0 + LN ≤ B0)
    (hA : (B0 : ℤ) + U * 2 ^ wa < 2 ^ (wh - 1)) (Z : ZS) (z : ℤ) (hz : InGr wa z)
    (hin : Z.v TIN = z) (hM : Z.v MV = 2 ^ wg) (hs : Z.v ps = S0) (hl : Z.v pl = LN)
    (hb : Z.v pb = B0) (hu : Z.v pu = U) :
    ZRuns E wh (cowR ps pl pb pu) Z 47
      (fun Z' => Z'.v TOUT = cowImg wg S0 LN B0 U Z z ∧ Agr Z Z') := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := cow_hne hp.2.2.1
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := cow_hne hp.2.2.2
  have hwa1 : 1 ≤ wa := by omega
  have hzig := zig_le hwa1 hz
  obtain ⟨hz1, hz2⟩ := hz
  have hp1 : (2:ℤ) ^ (wa - 1) * 8 ≤ 2 ^ (wh - 1) := by
    calc (2:ℤ) ^ (wa - 1) * 8 = 2 ^ (wa - 1 + 3) := by ring
      _ ≤ 2 ^ (wh - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hg1 : (2:ℤ) ^ (wg + 1) ≤ 4 * 2 ^ (wa - 1) := by
    calc (2:ℤ) ^ (wg + 1) ≤ 2 ^ (wa - 1 + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 4 * 2 ^ (wa - 1) := by ring
  have hw0 : 0 < wh := by omega
  have hr : ∀ x : ℤ, -(2 ^ (wh - 1) : ℤ) ≤ x → x < 2 ^ (wh - 1) → (iv wh x).toInt = x :=
    fun x h1 h2 => toInt_iv' hw0 h1 h2
  have hU0 : (0:ℤ) ≤ U := by positivity
  have hzig0 : (0:ℤ) ≤ zig z := by positivity
  have hUz : (U : ℤ) * zig z ≤ U * 2 ^ wa := mul_le_mul_of_nonneg_left hzig hU0
  have hUz0 : (0 : ℤ) ≤ U * zig z := mul_nonneg hU0 hzig0
  have hcs : ((cowS B0 U z : ℕ) : ℤ) = B0 + U * zig z := by unfold cowS; push_cast; ring
  have hagr := zsl_agr_hi (cowPre pb pu) (by simp only [cowPre, zigA, HiW]; decide) Z
  have hpre : ZRuns E wh (cowPre pb pu) Z (zcost (cowPre pb pu)) (fun Z1 =>
      Z1.v TOUT = Z.e (cowS B0 U z) ∧ Z1.v CS2 = 2 ^ (wg + 1) ∧ Agr Z Z1 ∧ Z1.v TIN = z) := by
    by_cases h0 : z < 0
    · have hz' : (zig z : ℤ) = -2 * z - 1 := by rw [zig_int, if_neg (by omega)]
      rw [hz'] at hUz hUz0
      refine zsl_runs _ Z ?_ ⟨?_, ?_, hagr, ?_⟩ <;>
        simp +decide only [cowPre, zigA, zok, zsl, ZS.setv_v, if_true, if_false, hin, h0, b1, b2,
          b3, b4, b5, u1, u2, u3, u4, u5, hb, hu, hM, true_and, and_true, ZS.setv_e]
      · exact ⟨hr z (by omega) (by omega), by linarith, by linarith⟩
      · congr 1
        rw [← Int.toNat_natCast (cowS B0 U z), hcs, hz']
        congr 1; ring
      · ring
    · have hz' : (zig z : ℤ) = 2 * z := by rw [zig_int, if_pos (by omega)]
      rw [hz'] at hUz hUz0
      refine zsl_runs _ Z ?_ ⟨?_, ?_, hagr, ?_⟩ <;>
        simp +decide only [cowPre, zigA, zok, zsl, ZS.setv_v, if_true, if_false, hin, h0, b1, b2,
          b3, b4, b5, u1, u2, u3, u4, u5, hb, hu, hM, true_and, and_true, ZS.setv_e]
      · exact ⟨hr z (by omega) (by omega), by linarith, by linarith⟩
      · congr 1
        rw [← Int.toNat_natCast (cowS B0 U z), hcs, hz']
        congr 1; ring
      · ring
  refine ZRuns.seq' hpre (fun Z1 ⟨h1, h2, hA1, hT1⟩ => ?_) (cowR_cost ps pl pb pu)
  refine ZRuns.seq (zumodM (by omega) TOUT TOUT CS2 Z1 h2) (fun Z2 hZ2 => ?_)
  subst hZ2
  have hA2 : Agr Z (Z1.setv TOUT (Z1.v TOUT % 2 ^ (wg + 1))) := hA1.setv_hi TOUT (by decide) _
  have ht0 : (0:ℤ) ≤ Z1.v TOUT % 2 ^ (wg + 1) := Int.emod_nonneg _ (by positivity)
  have ht1 : Z1.v TOUT % 2 ^ (wg + 1) < 2 ^ (wg + 1) := Int.emod_lt_of_pos _ (by positivity)
  have hSL : (S0 : ℤ) + LN ≤ 2 ^ (wh - 1) := by
    have h0 : (0:ℤ) ≤ U * 2 ^ wa := by positivity
    have : ((S0 + LN : ℕ) : ℤ) ≤ B0 := by exact_mod_cast hSB
    push_cast at this; linarith
  refine ZRuns.seq (cowMid_spec (A := 2 ^ (wa - 1)) ⟨hp.1, hp.2.1⟩ hw0 hp1 hLN hSL _ z
    (Z1.v TOUT % 2 ^ (wg + 1)) hz1 hz2 ht0 (by omega) (by simp only [ZS.setv_v]; rw [if_neg (by decide), hT1])
    (by simp only [ZS.setv_v, if_true]) (by rw [hA2.2.2 ps hp.1, hs]) (by rw [hA2.2.2 pl hp.2.1, hl]))
    (fun Z3 ⟨h3, hA3⟩ => ?_)
  have hA4 := hA2.trans hA3
  refine (zumodM (wg := wg) (by omega) TOUT TOUT MV Z3 (by rw [hA4.2.2 MV (by decide), hM])).mono le_rfl ?_
  rintro Z4 rfl
  refine ⟨?_, hA4.setv_hi TOUT (by decide) _⟩
  simp only [ZS.setv_v, if_true, h3, ZS.setv_e, hA1.2.1, h1]
  unfold cowImg
  split_ifs <;> first | rfl | exact Int.emod_emod_of_dvd _ (pow_dvd_pow 2 (by omega))

theorem cowW_spec (hW : 2 * wa + 2 ≤ wh) (hwa1 : 1 ≤ wa)
    (hp : (pl : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧ (pu : ℕ) < 56)
    (hLN : (LN : ℤ) < 2 ^ (wa - 1))
    (hA : (B0 : ℤ) + U * 2 ^ wa < 2 ^ (wh - 1)) (Z : ZS) (z : ℤ) (x : ℤ) (hz : InGr wa z)
    (hin : Z.v TIN = z) (hx : Z.v TV = x) (hl : Z.v pl = LN) (hb : Z.v pb = B0) (hu : Z.v pu = U) :
    ZRuns E wh (cowW pl pb pu) Z 47 (fun Z' => (∀ y : Fin NV, (y : ℕ) < 56 → Z'.v y = Z.v y) ∧
      Z'.a = Z.a ∧ ∀ p, Z'.e p = if p = cowS B0 U z then
        (if 1 ≤ z ∧ z ≤ LN then x + 1 else x) else Z.e p) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := cow_hne hp.1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := cow_hne hp.2.1
  obtain ⟨u1, u2, u3, u4, u5, u6⟩ := cow_hne hp.2.2
  have hzig := zig_le hwa1 hz
  obtain ⟨hz1, hz2⟩ := hz
  have hp1 : (2:ℤ) ^ (wa - 1) * 8 ≤ 2 ^ (wh - 1) := by
    calc (2:ℤ) ^ (wa - 1) * 8 = 2 ^ (wa - 1 + 3) := by ring
      _ ≤ 2 ^ (wh - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hw0 : 0 < wh := by omega
  have hr : ∀ x : ℤ, -(2 ^ (wh - 1) : ℤ) ≤ x → x < 2 ^ (wh - 1) → (iv wh x).toInt = x :=
    fun x h1 h2 => toInt_iv' hw0 h1 h2
  have hU0 : (0:ℤ) ≤ U := by positivity
  have hzig0 : (0:ℤ) ≤ zig z := by positivity
  have hUz : (U : ℤ) * zig z ≤ U * 2 ^ wa := mul_le_mul_of_nonneg_left hzig hU0
  have hUz0 : (0 : ℤ) ≤ U * zig z := mul_nonneg hU0 hzig0
  have hcs : ((cowS B0 U z : ℕ) : ℤ) = B0 + U * zig z := by unfold cowS; push_cast; ring
  have hcs' : ∀ q : ℤ, q = B0 + U * zig z → q.toNat = cowS B0 U z := by
    intro q hq; rw [← Int.toNat_natCast (cowS B0 U z), hcs, hq]
  have hc : zcost (cowW pl pb pu) ≤ 47 := cowW_cost pl pb pu
  have key : ∀ (P : ZS → Prop), P (zsl (cowW pl pb pu) Z) → zok wh (cowW pl pb pu) Z →
      ZRuns E wh (cowW pl pb pu) Z 47 P := fun P hP hok => (zsl_runs _ Z hok hP).mono hc (fun _ h => h)
  by_cases h0 : z < 0
  · have hz' : (zig z : ℤ) = -2 * z - 1 := by rw [zig_int, if_neg (by omega)]
    rw [hz'] at hUz hUz0 hcs'
    have c1 : z - 1 < 0 := by omega
    · refine key _ ⟨fun y hy => ?_, ?_, fun q => ?_⟩ ?_
      · obtain ⟨e1, e2, e3, -, -, -⟩ := cow_hne hy
        simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, e1, e2, e3]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1]
        rw [hcs' _ (by ring)]; split_ifs <;> first | rfl | omega
      · simp +decide only [cowW, zigA, zok, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx,
          b1, b2, b3, u1, u2, u3, l1, l2, l3, h0, c1, true_and, and_true]
        (repeat' apply And.intro) <;>
          first | exact hr _ (by omega) (by omega) | linarith | omega | trivial

  · have hz' : (zig z : ℤ) = 2 * z := by rw [zig_int, if_pos (by omega)]
    rw [hz'] at hUz hUz0 hcs'
    by_cases c1 : z - 1 < 0
    · refine key _ ⟨fun y hy => ?_, ?_, fun q => ?_⟩ ?_
      · obtain ⟨e1, e2, e3, -, -, -⟩ := cow_hne hy
        simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, e1, e2, e3]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1]
        rw [hcs' _ (by ring)]; split_ifs <;> first | rfl | omega
      · simp +decide only [cowW, zigA, zok, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx,
          b1, b2, b3, u1, u2, u3, l1, l2, l3, h0, c1, true_and, and_true]
        (repeat' apply And.intro) <;>
          first | exact hr _ (by omega) (by omega) | linarith | omega | trivial

    by_cases c2 : (LN : ℤ) - z < 0
    · refine key _ ⟨fun y hy => ?_, ?_, fun q => ?_⟩ ?_
      · obtain ⟨e1, e2, e3, -, -, -⟩ := cow_hne hy
        simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, c2, e1, e2, e3]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, c2]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, c2]
        rw [hcs' _ (by ring)]; split_ifs <;> first | rfl | omega
      · simp +decide only [cowW, zigA, zok, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx,
          b1, b2, b3, u1, u2, u3, l1, l2, l3, h0, c1, c2, true_and, and_true]
        (repeat' apply And.intro) <;>
          first | exact hr _ (by omega) (by omega) | linarith | omega | trivial

    · refine key _ ⟨fun y hy => ?_, ?_, fun q => ?_⟩ ?_
      · obtain ⟨e1, e2, e3, -, -, -⟩ := cow_hne hy
        simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, c2, e1, e2, e3]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, c2]
      · simp +decide only [cowW, zigA, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx, b1, b2, b3, u1, u2, u3, l1, l2, l3, ZS.sete_v, ZS.sete_a, ZS.setv_a, ZS.setv_e, ZS.sete_e, h0, c1, c2]
        rw [hcs' _ (by ring)]; split_ifs <;> first | rfl | omega
      · simp +decide only [cowW, zigA, zok, zsl, ZS.setv_v, if_true, if_false, hin, hl, hb, hu, hx,
          b1, b2, b3, u1, u2, u3, l1, l2, l3, h0, c1, c2, true_and, and_true]
        exact ⟨hr _ (by omega) (by omega), hr _ (by omega) (by omega), hr _ (by omega) (by omega),
          by linarith, by linarith⟩

end cow

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

section cow
variable {E : Env} {wh wg wa : ℕ} {ps pl pb pu : Fin NV} {S0 LN B0 U : ℕ}

theorem cowImg_fr (wg S0 LN B0 U : ℕ) (Z Z' : ZS) (he : Z'.e = Z.e) :
    cowImg wg S0 LN B0 U Z' = cowImg wg S0 LN B0 U Z := by
  funext z; simp only [cowImg, he]

theorem cowImg_write (hwg : 1 ≤ wg) (hU : 1 ≤ U) (hSB : S0 + LN ≤ B0) {Z Z' : ZS} {z : ℤ}
    {x : ℕ} (hx : x < 2 ^ wg)
    (he : ∀ p, Z'.e p = if p = cowS B0 U z then
      (if 1 ≤ z ∧ z ≤ LN then (x : ℤ) + 1 else x) else Z.e p) (z' : ℤ) :
    cowImg wg S0 LN B0 U Z' z' = if z' = z then (x : ℤ) else cowImg wg S0 LN B0 U Z z' := by
  have hx' : (x : ℤ) < 2 ^ wg := by exact_mod_cast hx
  have hp2 : (2:ℤ) ^ (wg + 1) = 2 * 2 ^ wg := by ring
  have hxm : (x : ℤ) % 2 ^ wg = x := Int.emod_eq_of_lt (by positivity) hx'
  by_cases hzz : z' = z
  · subst hzz
    rw [if_pos rfl]
    unfold cowImg
    rw [he, if_pos rfl]
    by_cases h1 : 1 ≤ z' ∧ z' ≤ LN
    · rw [if_pos h1, if_pos h1]
      have hm : ((x : ℤ) + 1) % 2 ^ (wg + 1) = x + 1 := Int.emod_eq_of_lt (by positivity) (by omega)
      rw [hm, if_neg (by omega), add_sub_cancel_right, hxm]
    · rw [if_neg h1, if_neg h1, hxm]
  · rw [if_neg hzz]
    have e1 : Z'.e (cowS B0 U z') = Z.e (cowS B0 U z') := by
      rw [he, if_neg (fun h => hzz (cowS_inj hU h))]
    unfold cowImg
    by_cases h1 : 1 ≤ z' ∧ z' ≤ LN
    · have e2 : Z'.e (S0 + z'.toNat - 1) = Z.e (S0 + z'.toNat - 1) := by
        rw [he, if_neg]; unfold cowS; omega
      rw [if_pos h1, if_pos h1, e1, e2]
    · rw [if_neg h1, if_neg h1, e1]

theorem cow_below_B0 {Z Z' : ZS} {z : ℤ} {u : ℤ}
    (he : ∀ p, Z'.e p = if p = cowS B0 U z then u else Z.e p) (n : ℕ) (hn : n < B0) :
    Z'.e n = Z.e n := by
  rw [he, if_neg]; unfold cowS; omega

theorem cowR_rd {J : ZS → Prop} (hwg : 1 ≤ wg) (hW : 2 * wa + 2 ≤ wh) (hwa : wg ≤ wa)
    (hp : (ps : ℕ) < 56 ∧ (pl : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧ (pu : ℕ) < 56)
    (hLN : (LN : ℤ) < 2 ^ (wa - 1)) (hSB : S0 + LN ≤ B0)
    (hA : (B0 : ℤ) + U * 2 ^ wa < 2 ^ (wh - 1))
    (hJp : ∀ Z, J Z → Z.v ps = S0 ∧ Z.v pl = LN ∧ Z.v pb = B0 ∧ Z.v pu = U) :
    ∀ Z z, J Z → InGr wa z → Z.v TIN = z → Z.v MV = 2 ^ wg →
      ZRuns E wh (cowR ps pl pb pu) Z (48 - 1)
        (fun Z' => Z'.v TOUT = cowImg wg S0 LN B0 U Z z ∧ Agr Z Z') := by
  intro Z z hJ hz hin hM
  obtain ⟨h1, h2, h3, h4⟩ := hJp Z hJ
  exact cowR_spec hwg hW hwa hp hLN hSB hA Z z hz hin hM h1 h2 h3 h4

theorem cowW_wr {J : ZS → Prop} (hwg : 1 ≤ wg) (hW : 2 * wa + 2 ≤ wh) (hwa : wg ≤ wa) (hU : 1 ≤ U)
    (hp : (pl : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧ (pu : ℕ) < 56)
    (hLN : (LN : ℤ) < 2 ^ (wa - 1)) (hSB : S0 + LN ≤ B0)
    (hA : (B0 : ℤ) + U * 2 ^ wa < 2 ^ (wh - 1))
    (hJp : ∀ Z, J Z → Z.v pl = LN ∧ Z.v pb = B0 ∧ Z.v pu = U)
    (hJw : ∀ Z Z' z (u : ℤ), J Z → InGr wa z → (∀ y : Fin NV, (y : ℕ) < 56 → Z'.v y = Z.v y) →
      Z'.a = Z.a → (∀ p, Z'.e p = if p = cowS B0 U z then u else Z.e p) → J Z') :
    ∀ Z z (x : ℕ), J Z → InGr wa z → x < 2 ^ wg → Z.v TIN = z → Z.v TV = x →
      Z.v MV = 2 ^ wg →
      ZRuns E wh (cowW pl pb pu) Z (48 - 1) (fun Z' => (∀ y : Fin NV, (y : ℕ) < 56 → Z'.v y = Z.v y) ∧
        Z'.a = Z.a ∧ (∀ z', InGr wa z' → cowImg wg S0 LN B0 U Z' z' =
          if z' = z then (x : ℤ) else cowImg wg S0 LN B0 U Z z') ∧ J Z') := by
  intro Z z x hJ hz hx hin hTV _
  obtain ⟨h2, h3, h4⟩ := hJp Z hJ
  refine (cowW_spec hW (by omega) hp hLN hA Z z x hz hin hTV h2 h3 h4).mono le_rfl ?_
  rintro Z' ⟨hv, ha, he⟩
  exact ⟨hv, ha, fun z' _ => cowImg_write hwg hU hSB hx he z', hJw Z Z' z _ hJ hz hv ha he⟩

def cowCtx (E : Env) (wh wg wa : ℕ) (J : ZS → Prop) (ps pl pb pu : Fin NV) (S0 LN B0 U : ℕ)
    (evB : HS) (cE : ℕ) (cnB : HS) (cN : ℕ) (ωc : Coins) (Ng : ℕ) (fg : ℕ → ℕ)
    (hwg : 1 ≤ wg) (hwa : wg ≤ wa) (hW : 2 * wa + 2 ≤ wh) (hU : 1 ≤ U)
    (hp : (ps : ℕ) < 56 ∧ (pl : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧ (pu : ℕ) < 56)
    (hLN : (LN : ℤ) < 2 ^ (wa - 1)) (hSB : S0 + LN ≤ B0)
    (hA : (B0 : ℤ) + U * 2 ^ wa < 2 ^ (wh - 1))
    (hJp : ∀ Z, J Z → Z.v ps = S0 ∧ Z.v pl = LN ∧ Z.v pb = B0 ∧ Z.v pu = U)
    (jframe : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
      (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) → Z'.e = Z.e → J Z')
    (hJw : ∀ Z Z' z (u : ℤ), J Z → InGr wa z → (∀ y : Fin NV, (y : ℕ) < 56 → Z'.v y = Z.v y) →
      Z'.a = Z.a → (∀ p, Z'.e p = if p = cowS B0 U z then u else Z.e p) → J Z')
    (ev : ∀ Z x, J Z → InGr wg x → Z.v EIN = x → Z.v MV = 2 ^ wg →
      ZRuns E wh evB Z cE (fun Z' => Z'.v EOUT = ((evalV Ng fg x % 2 ^ wg : ℕ) : ℤ) ∧
        (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧
        (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
        (∀ z, InGr wa z → cowImg wg S0 LN B0 U Z' z = cowImg wg S0 LN B0 U Z z) ∧ J Z'))
    (cn : ∀ Z (m k : ℕ), J Z → m < 2 ^ wg → (k : ℤ) < 2 ^ (wh - 2) → Z.v CIN = m → Z.v CIX = k →
      ZRuns E wh cnB Z cN (fun Z' => Z'.v COUT = (draw (ωc k) m : ℤ) ∧
        (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Z'.v y = Z.v y) ∧
        (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
        (∀ z, InGr wa z → cowImg wg S0 LN B0 U Z' z = cowImg wg S0 LN B0 U Z z) ∧ J Z')) :
    ICtx where
  E := E
  wh := wh
  wg := wg
  wa := wa
  J := J
  img := cowImg wg S0 LN B0 U
  rdB := cowR ps pl pb pu
  wrB := cowW pl pb pu
  cT := 48
  evB := evB
  cE := cE
  cnB := cnB
  cN := cN
  ωc := ωc
  Ng := Ng
  fg := fg
  hwg := hwg
  hwa := hwa
  hW := by omega
  hcT := by decide
  img_fr := fun Z Z' _ he => cowImg_fr wg S0 LN B0 U Z Z' he
  jframe := jframe
  rd := cowR_rd hwg hW hwa hp hLN hSB hA hJp
  wr := cowW_wr hwg hW hwa hU ⟨hp.2.1, hp.2.2.1, hp.2.2.2⟩ hLN hSB hA
    (fun Z hJ => (hJp Z hJ).2) hJw
  ev := ev
  cn := cn

theorem stored_hJw (st : ℕ → ℤ) {Z Z' : ZS} {z u : ℤ} (hst : ∀ n < B0, Z.e n = st n)
    (he : ∀ p, Z'.e p = if p = cowS B0 U z then u else Z.e p) : ∀ n < B0, Z'.e n = st n :=
  fun n hn => (cow_below_B0 he n hn).trans (hst n hn)

theorem interpCow_run (K : ICtx) {S0 LN B0 U : ℕ} (hKi : K.img = cowImg K.wg S0 LN B0 U)
    (st : ℕ → ℤ) (hst : ∀ Z, K.J Z → ∀ n < B0, Z.e n = st n)
    (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wa I)
    (hwin : Win K.wh Pg.length) {t : ℕ} (htb : (t : ℤ) ≤ 2 ^ (K.wh - 2))
    {mg mg' : ℤ → BitVec K.wg} (hrun : oexec K.Ng K.fg Pg K.ωc t 0 0 mg = some mg') {Zs : ZS}
    (hJ : K.J Zs) (hG : ∀ z, InGr K.wa z → cowImg K.wg S0 LN B0 U Zs z = ((mg z).toNat : ℤ))
    (hWG : Zs.v WGV = K.wg) (c : ℕ) :
    ∃ gf, oexecC K.Ng K.fg K.ωc Pg t 0 0 mg = some (mg', gf) ∧
      ZRC K.E K.wh (interpA K Pg) Zs c
        (setupNCost K.wg Pg + (t * (3 * K.cT + K.cE + K.cN + 245) + 5))
        (fun Z' c' => c' = c ∧ Z'.v GC = gf ∧
          (∀ z, InGr K.wa z → cowImg K.wg S0 LN B0 U Z' z = ((mg' z).toNat : ℤ)) ∧ K.J Z' ∧
          ∀ n < B0, Z'.e n = st n) := by
  obtain ⟨gf, h1, h2⟩ := interpA_run K Pg hops hwin htb hrun hJ (by rw [hKi]; exact hG) hWG c
  refine ⟨gf, h1, h2.mono le_rfl ?_⟩
  rintro Z' c' ⟨hc, hg, hi, hJ'⟩
  exact ⟨hc, hg, by rw [← hKi]; exact hi, hJ', hst Z' hJ'⟩

theorem cowCtx_img (E : Env) (wh wg wa : ℕ) (J : ZS → Prop) (ps pl pb pu : Fin NV) (S0 LN B0 U : ℕ)
    (evB : HS) (cE : ℕ) (cnB : HS) (cN : ℕ) (ωc : Coins) (Ng : ℕ) (fg : ℕ → ℕ) (hwg hwa hW hU hp hLN
    hSB hA hJp jframe hJw ev cn) :
    (cowCtx E wh wg wa J ps pl pb pu S0 LN B0 U evB cE cnB cN ωc Ng fg hwg hwa hW hU hp hLN hSB hA
      hJp jframe hJw ev cn).img = cowImg wg S0 LN B0 U := rfl

end cow

end RS3_RR.N.A
end

section
set_option autoImplicit false

namespace RS3_RR.N.A

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

theorem τPW_bnd {wh wa X0 S0 LN Y0 B0 U : ℕ} (hwa : 1 ≤ wa) (hX : X0 < S0) (hS : S0 + LN ≤ Y0)
    (hY : Y0 < B0) (hA : (B0 : ℤ) + U * 2 ^ wa < 2 ^ (wh - 1)) (z : ℤ) (hz : InGr wa z) :
    (τPW X0 S0 LN Y0 B0 U z : ℤ) < 2 ^ (wh - 1) := by
  have h := τPW_le (X0 := X0) (S0 := S0) (LN := LN) (Y0 := Y0) (B0 := B0) (U := U) hwa
    (by omega) hS (by omega) hz
  have h' : (τPW X0 S0 LN Y0 B0 U z : ℤ) ≤ B0 + U * 2 ^ wa := by exact_mod_cast h
  linarith

def pwCtx (E : Env) (wh wg wa : ℕ) (J : ZS → Prop) (px ps pl py pb pu : Fin NV)
    (X0 S0 LN Y0 B0 U : ℕ)
    (evB : HS) (cE : ℕ) (cnB : HS) (cN : ℕ) (ωc : Coins) (Ng : ℕ) (fg : ℕ → ℕ)
    (hwg : 1 ≤ wg) (hwa : wg ≤ wa) (hW : 2 * wa + 2 ≤ wh) (hU : 1 ≤ U)
    (hp : (px : ℕ) < 56 ∧ (ps : ℕ) < 56 ∧ (pl : ℕ) < 56 ∧ (py : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧
      (pu : ℕ) < 56)
    (hLN : (LN : ℤ) < 2 ^ (wa - 1)) (hX : X0 < S0) (hS : S0 + LN ≤ Y0) (hY : Y0 < B0)
    (hA : (B0 : ℤ) + U * 2 ^ wa < 2 ^ (wh - 1))
    (hJp : ∀ Z, J Z → Z.v px = X0 ∧ Z.v ps = S0 ∧ Z.v pl = LN ∧ Z.v py = Y0 ∧ Z.v pb = B0 ∧
      Z.v pu = U)
    (jframe : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
      (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) → Z'.e = Z.e → J Z')
    (hJw : ∀ Z z (u : ℤ), J Z → InGr wa z → J (Z.sete (τPW X0 S0 LN Y0 B0 U z) u))
    (ev : ∀ Z x, J Z → InGr wg x → Z.v EIN = x → Z.v MV = 2 ^ wg →
      ZRuns E wh evB Z cE (fun Z' => Z'.v EOUT = ((evalV Ng fg x % 2 ^ wg : ℕ) : ℤ) ∧
        (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧
        (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
        (∀ z, InGr wa z → Z'.e (τPW X0 S0 LN Y0 B0 U z) = Z.e (τPW X0 S0 LN Y0 B0 U z)) ∧ J Z'))
    (cn : ∀ Z (m k : ℕ), J Z → m < 2 ^ wg → (k : ℤ) < 2 ^ (wh - 2) → Z.v CIN = m → Z.v CIX = k →
      ZRuns E wh cnB Z cN (fun Z' => Z'.v COUT = (draw (ωc k) m : ℤ) ∧
        (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Z'.v y = Z.v y) ∧
        (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
        (∀ z, InGr wa z → Z'.e (τPW X0 S0 LN Y0 B0 U z) = Z.e (τPW X0 S0 LN Y0 B0 U z)) ∧ J Z')) :
    ICtx where
  E := E
  wh := wh
  wg := wg
  wa := wa
  J := J
  img := fun Z z => Z.e (τPW X0 S0 LN Y0 B0 U z)
  rdB := rdT (trPW px ps pl py pb pu)
  wrB := wrT (trPW px ps pl py pb pu)
  cT := 42
  evB := evB
  cE := cE
  cnB := cnB
  cN := cN
  ωc := ωc
  Ng := Ng
  fg := fg
  hwg := hwg
  hwa := hwa
  hW := by omega
  hcT := by decide
  img_fr := fun Z Z' _ he => by simp only [he]
  jframe := jframe
  rd := rdT_spec (fun Z z hJ hz hin => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJp Z hJ
      exact trPW_spec' hW (by omega) hp hLN Z z h1 h2 h3 h4 h5 h6 hz hin)
    (τPW_bnd (by omega) hX hS hY hA)
  wr := wrT_spec (fun Z z hJ hz hin => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJp Z hJ
      exact trPW_spec' hW (by omega) hp hLN Z z h1 h2 h3 h4 h5 h6 hz hin)
    (τPW_bnd (by omega) hX hS hY hA)
    (fun z z' _ _ h => τPW_injective hX hS hY hU h)
    (fun Z Z' hJ hv ha he => jframe Z Z' hJ hv (fun t _ => by rw [ha]) he) hJw
  ev := ev
  cn := cn

end RS3_RR.N.A
end


