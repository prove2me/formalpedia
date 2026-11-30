-- Prove2me | Definitions.hex_3c.hex_17.Def_RecoveryStorage3SUM_I1U2
-- name    : RecoveryStorage3SUM_I1U2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:10:54.126332+00:00
-- url     : https://prove2.me/theorems/3c170db9-0016-503a-aed6-8d23995fdbaf
-- title:
--   Guest interpreter with host-served coins and normalized reads
-- statement:
--   An extension of the verified guest interpreter in which the guest's coin instructions are served by a host parameter block instead of host coins, with a guest coin counter. A ready-made coin block serves the guest coin with index $k$ from a host table of values $v_k<P$ as the coin $v_k/P\in[0,1]$, so that a guest drawing with bound $P$ obtains exactly $v_k$. Guest memory is related to host memory modulo $2^{w_g}$ (normalized reads), which allows a guest to read host words that store signed values.
--
--   The main theorem simulates a halting guest run with cost linear in the number of guest steps; the host's own coin index is unchanged, so the interpreter is coin-free whenever its parameter blocks are.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_b7.hex_3d.Def_RecoveryStorage3SUM_I1U1

section
set_option autoImplicit false

namespace RS3_RR.N

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def GC : Fin NV := 54

def CIN : Fin NV := 59

def CIX : Fin NV := 60

def COUT : Fin NV := 53

theorem setv_setv (Z : ZS) (x : Fin NV) (a b : ℤ) : (Z.setv x a).setv x b = Z.setv x b := by
  simp only [ZS.setv]; congr 1; funext y; simp only [Function.update_apply]; split_ifs <;> rfl

theorem iv_umod_pow {w wg : ℕ} (hw : wg < w) (a : ℤ) :
    iv w a % iv w ((2:ℤ) ^ wg) = iv w (a % 2 ^ wg) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod]
  simp only [iv, BitVec.toNat_ofInt]
  have hp : (0:ℤ) < 2 ^ wg := by positivity
  have hlt : (2:ℤ) ^ wg < 2 ^ w := pow_lt_pow_right₀ (by norm_num) hw
  have hd : (2:ℤ) ^ wg ∣ 2 ^ w := pow_dvd_pow 2 hw.le
  push_cast
  rw [Int.emod_eq_of_lt hp.le hlt]
  rw [Int.emod_eq_of_lt (Int.emod_nonneg _ hp.ne') (lt_of_lt_of_le (Int.emod_lt_of_pos _ hp) hlt.le)]
  have h1 : 0 ≤ a % 2 ^ w := Int.emod_nonneg _ (by positivity)
  rw [← Int.toNat_emod h1 hp.le, Int.emod_emod_of_dvd a hd]

theorem ARun.umodM {E : Env} {w wg : ℕ} (hw : wg < w) {x y m : Fin NV} (hy : (y : ℕ) < 56)
    (hm : (m : ℕ) < 56) {Zs : ZS} {c : ℕ} (hM : Zs.v m = 2 ^ wg) :
    ARun E w (.umod x y m) Zs c 1 (fun Z c' => Z = Zs.setv x (Zs.v y % 2 ^ wg) ∧ c' = c) := by
  intro Z hZ
  have e : Z.v y = Zs.v y := hZ.2.2 y hy
  have em : Z.v m = 2 ^ wg := (hZ.2.2 m hm).trans hM
  refine ⟨1, _, c, HExec.umod x y m (Z.emb w) c, ⟨Z.setv x (Zs.v y % 2 ^ wg), ?_, _, ⟨rfl, rfl⟩,
    hZ.setv _ _⟩, le_rfl⟩
  rw [ZS.emb_setv]
  congr 1
  show iv w (Z.v y) % iv w (Z.v m) = _
  rw [e, em, iv_umod_pow hw]

structure ICtx where
  E : Env
  wh : ℕ
  wg : ℕ
  J : ZS → Prop
  τ : ℤ → ℕ
  trB : HS
  cT : ℕ
  evB : HS
  cE : ℕ
  cnB : HS
  cN : ℕ
  ωc : Coins
  ex : Bool
  Ng : ℕ
  fg : ℕ → ℕ
  hwg : 1 ≤ wg
  hW : 2 * wg + 2 ≤ wh
  hcT : 1 ≤ cT
  inj : ∀ z z', InGr wg z → InGr wg z' → τ z = τ z' → z = z'
  bnd : ∀ z, InGr wg z → (τ z : ℤ) < 2 ^ (wh - 1)
  jframe : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
    (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) →
    (∀ n, (∀ z, InGr wg z → n ≠ τ z) → Z'.e n = Z.e n) → J Z'
  tr : ∀ Z z, J Z → InGr wg z → Z.v TIN = z →
    ZRuns E wh trB Z (cT - 1) (fun Z' => Z'.v TOUT = (τ z : ℤ) ∧ Agr Z Z')
  ev : ∀ Z x, J Z → InGr wg x → Z.v EIN = x → Z.v MV = 2 ^ wg →
    ZRuns E wh evB Z cE (fun Z' => Z'.v EOUT = ((evalV Ng fg x % 2 ^ wg : ℕ) : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
      (∀ z, InGr wg z → Z'.e (τ z) = Z.e (τ z)) ∧ J Z')

  cn : ∀ Z (m k : ℕ), J Z → m < 2 ^ wg → (k : ℤ) < 2 ^ (wh - 2) → Z.v CIN = m → Z.v CIX = k →
    ZRuns E wh cnB Z cN (fun Z' => Z'.v COUT = (draw (ωc k) m : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Z'.v y = Z.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
      (∀ z, InGr wg z → Z'.e (τ z) = Z.e (τ z)) ∧ J Z')

def GRel (ex : Bool) (wg : ℕ) (h : ℤ) (g : ℕ) : Prop :=
  h % 2 ^ wg = (g : ℤ) ∧ (ex = true → h = (g : ℤ))

theorem GRel.of_eq {ex : Bool} {wg g : ℕ} (hg : g < 2 ^ wg) : GRel ex wg (g : ℤ) g := by
  refine ⟨Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hg), fun _ => rfl⟩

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
  hG : ∀ z, InGr K.wg z → GRel K.ex K.wg (Zs.e (K.τ z)) (mg z).toNat
  hJ : K.J Zs

section
variable {K : ICtx} {Pg : List OInstr} {g : ℕ} {pc : ℕ} {mg : ℤ → BitVec K.wg} {r : ℤ}

theorem IState.frame {Zs Zs' : ZS} (h : IState K Pg g Zs pc mg r)
    (hv : ∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 46 ∨ (y : ℕ) = 54 → Zs'.v y = Zs.v y)
    (ha : ∀ f, Zs'.a (CA f) = Zs.a (CA f))
    (he : ∀ z, InGr K.wg z → Zs'.e (K.τ z) = Zs.e (K.τ z)) (hJ : K.J Zs') :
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
  K.jframe Zs Z hJ (fun y hy => h.2.2 y (by omega)) (fun t _ => by rw [h.1])
    (fun n _ => by rw [h.2.1])

theorem IState.agr {Zs Z : ZS} (h : IState K Pg g Zs pc mg r) (hA : Agr Zs Z) :
    IState K Pg g Z pc mg r :=
  h.frame (fun y _ hy => hA.2.2 y (by omega)) (fun f => by rw [hA.1])
    (fun z _ => by rw [hA.2.1]) (jframe_agr h.hJ hA)

theorem IState.setv {Zs : ZS} (h : IState K Pg g Zs pc mg r) (x : Fin NV)
    (hx : 46 ≤ (x : ℕ) ∧ (x : ℕ) ≠ 54) (u : ℤ) : IState K Pg g (Zs.setv x u) pc mg r :=
  h.frame (fun y _ hy => by simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; omega)])
    (fun _ => rfl) (fun _ _ => rfl)
    (K.jframe Zs _ h.hJ (fun y hy => by simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; omega)])
      (fun _ _ => rfl) (fun _ _ => rfl))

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
  hG := h.hG
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) (fun _ _ => rfl)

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
  hG := h.hG
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) (fun _ _ => rfl)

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
  hG := h.hG
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem IState.write {Zs : ZS} (h : IState K Pg g Zs pc mg r) {i : ℤ} (hi : InGr K.wg i)
    (v : BitVec K.wg) :
    IState K Pg g (Zs.sete (K.τ i) (v.toNat : ℤ)) pc (upd mg i v) r where
  hpc := h.hpc
  hlen := h.hlen
  hM := h.hM
  hMh := h.hMh
  hrun := h.hrun
  hone := h.hone
  hgc := h.hgc
  hcode := h.hcode
  hG := fun z hz => by
    simp only [ZS.sete_e, upd_eq]
    by_cases hzi : z = i
    · subst hzi; simp only [if_true]; exact GRel.of_eq v.isLt
    · rw [if_neg (fun e => hzi (K.inj z i hz hi e)), if_neg hzi]; exact h.hG z hz
  hJ := K.jframe Zs _ h.hJ (fun _ _ => rfl) (fun _ _ => rfl) (fun n hn => by
    simp only [ZS.sete_e]; rw [if_neg (hn i hi)])

end

structure Blk where
  trB : HS
  evB : HS
  cnB : HS

def ICtx.blk (K : ICtx) : Blk := ⟨K.trB, K.evB, K.cnB⟩

instance : Coe ICtx Blk := ⟨ICtx.blk⟩

@[simp] theorem ICtx.blk_trB (K : ICtx) : K.blk.trB = K.trB := rfl
@[simp] theorem ICtx.blk_evB (K : ICtx) : K.blk.evB = K.evB := rfl
@[simp] theorem ICtx.blk_cnB (K : ICtx) : K.blk.cnB = K.cnB := rfl

def rd (K : Blk) (x a : Fin NV) : HS :=
  .seq (.mov TIN a) (.seq K.trB (.seq (.eget x TOUT) (.umod x x MV)))

def wr (K : Blk) (a x : Fin NV) : HS := .seq (.mov TIN a) (.seq K.trB (.eset TOUT x))

def evc (K : Blk) : HS := .seq (.mov EIN T2) K.evB

def cnc (K : Blk) : HS := .seq (.mov CIN T1) (.seq (.mov CIX GC) K.cnB)

section
variable (K : ICtx)

theorem toInt_tout {Z2 : ZS} {z : ℤ} (hz : InGr K.wg z) (hout : Z2.v TOUT = (K.τ z : ℤ)) :
    ((Z2.emb K.wh).v TOUT).toInt = K.τ z := by
  show (iv K.wh (Z2.v TOUT)).toInt = _
  rw [hout]; exact toInt_iv_nat (by positivity) (K.bnd z hz)

theorem trB_run {Z : ZS} {Zs : ZS} {a : Fin NV} (ha : (a : ℕ) < 56) {c : ℕ} {z : ℤ}
    (hJ : K.J Zs) (hz : InGr K.wg z) (haz : Zs.v a = z) (hZ : Agr Zs Z) {s : HS} {k : ℕ}
    {P : St K.wh → ℕ → Prop}
    (hs : ∀ Z2, Z2.v TOUT = (K.τ z : ℤ) → Agr Zs Z2 → Runs K.E s (Z2.emb K.wh) c k P) :
    Runs K.E (.seq (.mov TIN a) (.seq K.trB s)) (Z.emb K.wh) c (2 + (K.cT - 1 + k)) P := by
  have e1 : Z.v a = z := (hZ.2.2 a ha).trans haz
  set Z1 := Z.setv TIN z with hZ1
  have hA1 : Agr Zs Z1 := hZ.setv_hi TIN (by decide) z
  have hJ1 : K.J Z1 := jframe_agr hJ hA1
  have hT := K.tr Z1 z hJ1 hz (by simp [Z1]) c
  have hm : HExec K.E (.mov TIN a) (Z.emb K.wh) c 2 (Z1.emb K.wh) c := by
    have := HExec.mov (E := K.E) TIN a (Z.emb K.wh) c
    rw [hZ1, ZS.emb_setv, ← e1]; exact this
  refine Runs.step hm (Runs.seq hT ?_)
  rintro A2 c2 ⟨rfl, Z2, rfl, hout, hA2⟩
  exact hs Z2 hout (hA1.trans hA2)

theorem rd_run {x a : Fin NV} (ha : (a : ℕ) < 56) (hx' : 46 ≤ (x : ℕ) ∧ (x : ℕ) < 56) {Zs : ZS} {c : ℕ} {z : ℤ}
    (hJ : K.J Zs) (hM : Zs.v MV = 2 ^ K.wg) (hz : InGr K.wg z) (haz : Zs.v a = z) :
    ARun K.E K.wh (rd K x a) Zs c (K.cT + 3)
      (fun Zs' c' => Zs' = Zs.setv x (Zs.e (K.τ z) % 2 ^ K.wg) ∧ c' = c) := by
  have hw : K.wg < K.wh := by have := K.hW; omega
  have hcT := K.hcT
  have hx : (x : ℕ) < 56 := hx'.2
  intro Z hZ
  refine (trB_run K ha hJ hz haz hZ (k := 2) (fun Z2 hout hA2 => ?_)).mono (by omega)
    (fun _ _ h => h)
  have h0 := toInt_tout K hz hout
  have hM2 : (Z2.setv x (Z2.e (K.τ z))).v MV = 2 ^ K.wg := by
    by_cases hxm : x = MV
    · subst hxm; exact absurd hx'.1 (by decide)
    · simp only [ZS.setv_v]; rw [if_neg (Ne.symm hxm), hA2.2.2 MV (by decide), hM]
  have hU := ARun.umodM (E := K.E) (x := x) (y := x) hw hx (by decide) hM2 (c := c)
    (Z2.setv x (Z2.e (K.τ z))) (Agr.refl _)
  have hE : HExec K.E (.eget x TOUT) (Z2.emb K.wh) c 1 ((Z2.setv x (Z2.e (K.τ z))).emb K.wh) c := by
    have := HExec.eget (E := K.E) x TOUT (Z2.emb K.wh) c (by rw [h0]; positivity)
    convert this using 1
    rw [ZS.emb_setv]; unfold St.nat; rw [h0]; simp [ZS.emb]
  refine Runs.step hE (hU.mono le_rfl ?_)
  rintro A' c' ⟨Zs', ⟨rfl, rfl⟩, hA'⟩
  refine ⟨_, ⟨rfl, rfl⟩, ?_⟩
  have e2 : (Z2.setv x (Z2.e (K.τ z))).v x = Z2.e (K.τ z) := by simp
  rw [e2, setv_setv, hA2.2.1] at hA'
  exact (hA2.setv x _).trans hA'

theorem wr_run {a x : Fin NV} (ha : (a : ℕ) < 56) (hx : (x : ℕ) < 56) {Zs : ZS} {c : ℕ}
    {z : ℤ} (hJ : K.J Zs) (hz : InGr K.wg z) (haz : Zs.v a = z) :
    ARun K.E K.wh (wr K a x) Zs c (K.cT + 3)
      (fun Zs' c' => Zs' = Zs.sete (K.τ z) (Zs.v x) ∧ c' = c) := by
  have hcT := K.hcT
  intro Z hZ
  refine (trB_run K ha hJ hz haz hZ (k := 1) (fun Z2 hout hA2 => ?_)).mono (by omega)
    (fun _ _ h => h)
  have h0 := toInt_tout K hz hout
  refine ⟨1, _, c, HExec.eset TOUT x _ c (by rw [h0]; positivity),
    ⟨Z2.sete (K.τ z) (Z2.v x), ?_, _, ⟨rfl, rfl⟩, ?_⟩, le_rfl⟩
  · rw [ZS.emb_sete]; unfold St.nat; rw [h0]; simp [ZS.emb]
  · rw [hA2.2.2 x hx]; exact hA2.sete _ _

theorem evc_run {Zs : ZS} {c : ℕ} {x : ℤ} (hJ : K.J Zs) (hx : InGr K.wg x)
    (h2 : Zs.v T2 = x) (hM : Zs.v MV = 2 ^ K.wg) :
    ARun K.E K.wh (evc K) Zs c (K.cE + 2) (fun Zs' c' => c' = c ∧
      Zs'.v EOUT = ((evalV K.Ng K.fg x % 2 ^ K.wg : ℕ) : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Zs'.v y = Zs.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Zs'.a t = Zs.a t) ∧
      (∀ z, InGr K.wg z → Zs'.e (K.τ z) = Zs.e (K.τ z)) ∧ K.J Zs') := by
  intro Z hZ
  have e1 : Z.v T2 = x := (hZ.2.2 T2 (by decide)).trans h2
  set Z1 := Z.setv EIN x with hZ1
  have hA1 : Agr Zs Z1 := hZ.setv_hi EIN (by decide) x
  have hJ1 : K.J Z1 := jframe_agr hJ hA1
  have hT := K.ev Z1 x hJ1 hx (by simp [Z1])
    (by rw [hZ1, ZS.setv_v, if_neg (by decide), hZ.2.2 MV (by decide), hM]) c
  have hm : HExec K.E (.mov EIN T2) (Z.emb K.wh) c 2 (Z1.emb K.wh) c := by
    have := HExec.mov (E := K.E) EIN T2 (Z.emb K.wh) c
    rw [hZ1, ZS.emb_setv, ← e1]; exact this
  refine (Runs.step hm (hT.mono le_rfl ?_)).mono (by omega) (fun _ _ h => h)
  rintro A2 c2 ⟨rfl, Z2, rfl, hout, hv, ha, he, hJ2⟩
  refine ⟨Z2, rfl, Z2, ⟨rfl, hout, fun y h1 h2 h3 => ?_, fun t ht => ?_, fun z hz => ?_, hJ2⟩,
    Agr.refl _⟩
  · rw [hv y h1 h2 h3]; exact hA1.2.2 y h2
  · rw [ha t ht, hA1.1]
  · rw [he z hz, hA1.2.1]

theorem cnc_run {Zs : ZS} {c : ℕ} {m k : ℕ} (hJ : K.J Zs) (hm : m < 2 ^ K.wg)
    (hk : (k : ℤ) < 2 ^ (K.wh - 2)) (h1 : Zs.v T1 = m) (hg : Zs.v GC = k) :
    ARun K.E K.wh (cnc K) Zs c (K.cN + 4) (fun Zs' c' => c' = c ∧
      Zs'.v COUT = (draw (K.ωc k) m : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Zs'.v y = Zs.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Zs'.a t = Zs.a t) ∧
      (∀ z, InGr K.wg z → Zs'.e (K.τ z) = Zs.e (K.τ z)) ∧ K.J Zs') := by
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
  have hm1 : HExec K.E (.mov CIN T1) (Z.emb K.wh) c 2 (Z1.emb K.wh) c := by
    have := HExec.mov (E := K.E) CIN T1 (Z.emb K.wh) c
    rw [hZ1, ZS.emb_setv, ← e1]; exact this
  have hm2 : HExec K.E (.mov CIX GC) (Z1.emb K.wh) c 2 (Z2.emb K.wh) c := by
    have e2 : Z1.v GC = k := by rw [hZ1, ZS.setv_v, if_neg (by decide), eg]
    have := HExec.mov (E := K.E) CIX GC (Z1.emb K.wh) c
    convert this using 1
    rw [hZ2, ZS.emb_setv]; congr 1; show iv K.wh (k : ℤ) = iv K.wh (Z1.v GC); rw [e2]
  refine (Runs.step hm1 (Runs.step hm2 (hT.mono le_rfl ?_))).mono (by omega) (fun _ _ h => h)
  rintro A3 c3 ⟨rfl, Z3, rfl, hout, hv, ha, he, hJ3⟩
  refine ⟨Z3, rfl, Z3, ⟨rfl, hout, fun y h1 h2 h3 => ?_, fun t ht => ?_, fun z hz => ?_, hJ3⟩,
    Agr.refl _⟩
  · rw [hv y h1 h2 h3]; exact hA2.2.2 y h2
  · rw [ha t ht, hA2.1]
  · rw [he z hz, hA2.2.1]

end

end RS3_RR.N
end

section
set_option autoImplicit false

namespace RS3_RR.N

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
    {A X : Fin NV} (hA : (A : ℕ) < 56) (hX : (X : ℕ) < 56) {i : ℤ} (hi : InGr K.wg i)
    (hAi : Zs.v A = i) (v : BitVec K.wg) (hXv : Zs.v X = (v.toNat : ℤ)) {c : ℕ} :
    ARun K.E K.wh (.seq (wr K A X) adv) Zs c (K.cT + 4)
      (fun Zs' c' => IState K Pg g Zs' (pc + 1) (upd mg i v) (-1) ∧ c' = c) := by
  refine ARun.seqEq (wr_run K hA hX h.hJ hi hAi)
    (ARun.sl (s := adv) ⟨by decide, by decide⟩ trivial ⟨?_, rfl⟩) (by simp [zcost, adv])
  have e : Zs.v PC + Zs.v ONE = ((min (pc + 1) Pg.length : ℕ) : ℤ) := by
    rw [h.hpc, h.hone]; push_cast; omega
  simp only [zsl, adv, ZS.sete_v, e, hXv]
  exact (h.write hi v).setPC (pc + 1)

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
    {i j k : ℤ} (hi : InGr K.wg i) (hj : InGr K.wg j) (hk : InGr K.wg k)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) (hF3 : Zs.v F3 = k) (op : HS) (v : BitVec K.wg)
    (hop : ∀ Zs1 : ZS, IState K Pg g Zs1 pc mg (-1) → Zs1.v F1 = i →
      Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
      Low op ∧ zok K.wh op Zs1 ∧ IState K Pg g (zsl op Zs1) pc mg (-1) ∧
        (zsl op Zs1).v F1 = i ∧ (zsl op Zs1).v T1 = (v.toNat : ℤ) ∧ zcost op ≤ 3) {c : ℕ} :
    ARun K.E K.wh (cAr K op) Zs c (3 * K.cT + 13)
      (fun Zs' c' => IState K Pg g Zs' (pc + 1) (upd mg i v) (-1) ∧ c' = c) := by
  unfold cAr
  refine ARun.seq' (rd_run K (x := T1) (by decide) (by decide) h.hJ h.hM hj hF2) ?_ (k2 := 2 * K.cT + 10)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ j) % 2 ^ K.wg)
  refine ARun.seq' (rd_run K (x := T2) (by decide) (by decide) h1.hJ h1.hM hk
    (by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact hF3)) ?_ (k2 := K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := h1.setv T2 (by decide) ((Zs.setv T1 (Zs.e (K.τ j) % 2 ^ K.wg)).e (K.τ k) % 2 ^ K.wg)
  obtain ⟨hl, hz, h3, h3F, h3T, hc⟩ := hop _ h2
    (by simp only [ZS.setv_v]; rw [if_neg (by decide), if_neg (by decide)]; exact hF1)
    (by simp +decide only [ZS.setv_v, if_true, if_false]; exact (h.hG j hj).1)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; exact (h.hG k hk).1)
  exact ARun.slseq hl hz (fin_wr K h3 hpc (by decide) (by decide) hi h3F v h3T) (by omega)

end

end RS3_RR.N
end

section
set_option autoImplicit false

namespace RS3_RR.N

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
    {I : OInstr} (hI : Pg.getD pc (.base .halt) = I) {i j k : ℤ} (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hk : InGr K.wg k)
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
    {i : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.one i)) (hi : InGr K.wg i)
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
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.load i j)) (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cLoad K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cLoad
  refine ARun.seq' (rd_run K (x := T1) (by decide) (by decide) h.hJ h.hM hj hF2) ?_ (k2 := 2 * K.cT + 15)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ j) % 2 ^ K.wg)
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg j)
    (by simp +decide only [ZS.setv_v, if_true]; exact (h.hG j hj).1)) ?_ (k2 := 2 * K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (Zs.e (K.τ j) % 2 ^ K.wg)).v T1 -
    (Zs.setv T1 (Zs.e (K.τ j) % 2 ^ K.wg)).v MH)).setv T2 (by decide) (mg j).toInt
  refine ARun.seq' (rd_run K (x := T3) (by decide) (by decide) h2.hJ h2.hM (InGr_toInt (mg j))
    (by simp +decide only [ZS.setv_v, if_true, if_false])) ?_ (k2 := K.cT + 4) (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  refine (fin_wr K (h2.setv T3 (by decide) _) hpc (by decide) (by decide) hi
    (by simp +decide only [ZS.setv_v, if_false]; exact hF1) (mg (mg j).toInt)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; exact (h.hG _ (InGr_toInt _)).1)).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)

theorem case_store {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.store i j)) (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cStore K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cStore
  refine ARun.seq' (rd_run K (x := T1) (by decide) (by decide) h.hJ h.hM hi hF1) ?_ (k2 := 2 * K.cT + 15)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ i) % 2 ^ K.wg)
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg i)
    (by simp +decide only [ZS.setv_v, if_true]; exact (h.hG i hi).1)) ?_ (k2 := 2 * K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (Zs.e (K.τ i) % 2 ^ K.wg)).v T1 -
    (Zs.setv T1 (Zs.e (K.τ i) % 2 ^ K.wg)).v MH)).setv T2 (by decide) (mg i).toInt
  refine ARun.seq' (rd_run K (x := T3) (by decide) (by decide) h2.hJ h2.hM hj
    (by simp +decide only [ZS.setv_v, if_false]; exact hF2)) ?_ (k2 := K.cT + 4) (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  refine (fin_wr K (h2.setv T3 (by decide) _) hpc (by decide) (by decide) (InGr_toInt (mg i))
    (by simp +decide only [ZS.setv_v, if_false, if_true]) (mg j)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; exact (h.hG _ hj).1)).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)

theorem case_bltz {Zs : ZS} (h : IState K Pg g Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i : ℤ} {l : ℕ} (hI : Pg.getD pc (.base .halt) = .base (.bltz i l)) (hi : InGr K.wg i)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = ((min l Pg.length : ℕ) : ℤ)) {c : ℕ} :
    ARun K.E K.wh (cBltz K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cBltz
  refine ARun.seq' (rd_run K (x := T1) (by decide) (by decide) h.hJ h.hM hi hF1) ?_ (k2 := 8)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have hn := (h.hG i hi).1
  have hb := bv_lt (mg i); have h2 := mh2 K; have hH := MH_bnd K
  have hsp := toInt_split K.hwg (mg i)
  refine ARun.slseq (s := .sub D T1 MH) ⟨by decide, by decide⟩ trivial ?_ (k := 7)
    (by simp [zcost])
  set Zs1 := Zs.setv T1 (Zs.e (K.τ i) % 2 ^ K.wg) with hZs1
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ i) % 2 ^ K.wg)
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
    (hi : InGr K.wg i) (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j)
    (hgb : (g : ℤ) < 2 ^ (K.wh - 2)) {c : ℕ} :
    ARun K.E K.wh (cCoin K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cCoin
  refine ARun.seq' (rd_run K (x := T1) (by decide) (by decide) h.hJ h.hM hj hF2) ?_
    (k2 := K.cT + K.cN + 9) (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have hn := (h.hG j hj).1
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ j) % 2 ^ K.wg)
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
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .eval i j) (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cEval K) Zs c (Kc K) (StepPost K Pg c pc g mg) := by
  unfold cEval
  refine ARun.seq' (rd_run K (x := T1) (by decide) (by decide) h.hJ h.hM hj hF2) ?_ (k2 := 2 * K.cT + K.cE + 14)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ j) % 2 ^ K.wg)
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg j)
    (by simp +decide only [ZS.setv_v, if_true]; exact (h.hG j hj).1)) ?_ (k2 := K.cT + K.cE + 6)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (Zs.e (K.τ j) % 2 ^ K.wg)).v T1 -
    (Zs.setv T1 (Zs.e (K.τ j) % 2 ^ K.wg)).v MH)).setv T2 (by decide) (mg j).toInt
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

end RS3_RR.N
end

section
set_option autoImplicit false

namespace RS3_RR.N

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
    (fun f => by rw [h2]) (fun z _ => by rw [h3]) (K.jframe Zs Zs' h.hJ
      (fun y hy => h1 y (by rintro rfl; exact absurd hy (by decide))) (fun t _ => by rw [h2])
      (fun n _ => by rw [h3]))) (h1 F1 (by decide)) (h1 F2 (by decide)) (h1 F3 (by decide))

theorem body_run (hops : ∀ I ∈ Pg, OpsOK K.wg I)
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

theorem ostepI_le {w : ℕ} (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (I : OInstr) (pc c : ℕ)
    (m : ℤ → BitVec w) {pc' c' : ℕ} {m' : ℤ → BitVec w}
    (h : ostepI N f ω I pc c m = some (pc', c', m')) : c' ≤ c + 1 := by
  rcases I with I | ⟨i, j⟩
  · cases I <;> simp only [ostepI, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h <;>
      omega
  · simp only [ostepI, Option.some.injEq, Prod.mk.injEq] at h; omega

theorem loop_run (K : ICtx) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wg I)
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

end RS3_RR.N
end

section
set_option autoImplicit false

namespace RS3_RR.N

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def setupRestN (L : ℕ) : HS :=
  .seq (.setc MV 1) (.seq (forLoop IX WGV D ONE (.add MV MV MV))
    (.seq (.setc T1 2) (.seq (.udiv MH MV T1) (.seq (.setc ONE 1) (.seq (.setc LEN L)
      (.seq (.setc PC 0) (.seq (.setc RUN (-1)) (.setc GC 0))))))))

def setupN (Pg : List OInstr) : HS := .seq (wcode Pg.length 0 Pg) (setupRestN Pg.length)

def interpN (B : Blk) (Pg : List OInstr) : HS := .seq (setupN Pg) (interpLoop B)

def setupNCost (wg : ℕ) (Pg : List OInstr) : ℕ :=
  zcost (wcode Pg.length 0 Pg) + 8 * wg + 62 + cC Pg.length

theorem setupN_run (K : ICtx) (Pg : List OInstr) (hwin : Win K.wh Pg.length) {Zs : ZS}
    {mg : ℤ → BitVec K.wg} (hJ : K.J Zs)
    (hG : ∀ z, InGr K.wg z → GRel K.ex K.wg (Zs.e (K.τ z)) (mg z).toNat) (hWG : Zs.v WGV = K.wg)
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
  have hJ4 : K.J (zsl rest Z3) := by
    refine K.jframe Zs _ hJ (fun y hy => ?_) (fun t ht => ?_) (fun n _ => ?_)
    · have hs : ∀ x : Fin NV, 40 ≤ (x : ℕ) → y ≠ x := fun x hx e => by subst e; omega
      simp only [hrest, zsl, ZS.setv_v]
      rw [if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)),
        if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)),
        hv3 y (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)) (hs _ (by decide)),
        hZ2, ZS.setv_v, if_neg (hs _ (by decide))]
      exact v1 y (by omega) (hs _ (by decide)) (hs _ (by decide))
    · simp only [hrest, zsl, ZS.setv_a]; rw [ha3, hZ2, ZS.setv_a, a1, ha t ht]
    · simp only [hrest, zsl, ZS.setv_e]; rw [he3, hZ2, ZS.setv_e, e1]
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
    simp only [hrest, zsl, ZS.setv_e]; rw [he3, hZ2, ZS.setv_e, e1]; exact hG z hz
  · exact hJ4

theorem interpN_run (K : ICtx) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK K.wg I)
    (hwin : Win K.wh Pg.length) {t : ℕ} (htb : (t : ℤ) ≤ 2 ^ (K.wh - 2))
    {mg mg' : ℤ → BitVec K.wg} (hrun : oexec K.Ng K.fg Pg K.ωc t 0 0 mg = some mg') {Zs : ZS}
    (hJ : K.J Zs) (hG : ∀ z, InGr K.wg z → GRel K.ex K.wg (Zs.e (K.τ z)) (mg z).toNat)
    (hWG : Zs.v WGV = K.wg) (c : ℕ) :
    ∃ gf, oexecC K.Ng K.fg K.ωc Pg t 0 0 mg = some (mg', gf) ∧
      ZRC K.E K.wh (interpN K Pg) Zs c
        (setupNCost K.wg Pg + (t * (3 * K.cT + K.cE + K.cN + 245) + 5))
        (fun Z' c' => c' = c ∧ Z'.v GC = gf ∧
          (∀ z, InGr K.wg z → GRel K.ex K.wg (Z'.e (K.τ z)) (mg' z).toNat) ∧ K.J Z') := by
  obtain ⟨gf, hcx⟩ := oexecC_of_oexec K.Ng K.fg K.ωc Pg t 0 0 mg mg' hrun
  refine ⟨gf, hcx, ?_⟩
  have hk : Kc K + 205 = 3 * K.cT + K.cE + K.cN + 245 := by unfold Kc; omega
  rw [← hk]
  refine ZRC.seq (setupN_run K Pg hwin hJ hG hWG (c := c)) ?_
  rintro Z1 c1 ⟨h1, rfl⟩
  refine (loop_run K Pg hops hwin t 0 0 mg mg' gf Z1 c1 (by push_cast; omega) h1 hcx).mono
    le_rfl ?_
  rintro Z' c' ⟨pcf, hI, rfl⟩
  exact ⟨rfl, hI.hgc, hI.hG, hI.hJ⟩

theorem setupN_cost (wg : ℕ) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK wg I) :
    setupNCost wg Pg ≤ (Pg.length + 1) * (10 * (wg + Pg.length) + 200) := by
  have h1 := wcode_cost wg Pg.length Pg 0 hops (by omega)
  have hL : ((Pg.length : ℤ)).natAbs < 2 ^ (wg + Pg.length + 4) := by
    have : Pg.length < 2 ^ (wg + Pg.length + 4) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    simpa using this
  have c1 := cC_le_pow _ _ hL
  unfold setupNCost
  nlinarith

theorem interpN_coinFree (B : Blk) (Pg : List OInstr) (htr : B.trB.CoinFree)
    (hev : B.evB.CoinFree) (hcn : B.cnB.CoinFree) : (interpN B Pg).CoinFree := by
  have hw := (wcode_free Pg.length Pg 0).1
  simp [interpN, setupN, setupRestN, forLoop, interpLoop, body, icases, chain, fetch,
    cHalt, cOne, cAr, opAdd, opSub, opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cCoin, cEval, rd,
    wr, evc, cnc, sgn, adv, HS.CoinFree, htr, hev, hcn, hw]

theorem interpN_evalFree (B : Blk) (Pg : List OInstr) (htr : B.trB.EvalFree)
    (hev : B.evB.EvalFree) (hcn : B.cnB.EvalFree) : (interpN B Pg).EvalFree := by
  have hw := (wcode_free Pg.length Pg 0).2
  simp [interpN, setupN, setupRestN, forLoop, interpLoop, body, icases, chain, fetch,
    cHalt, cOne, cAr, opAdd, opSub, opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cCoin, cEval, rd,
    wr, evc, cnc, sgn, adv, HS.EvalFree, htr, hev, hcn, hw]

end RS3_RR.N
end

section
set_option autoImplicit false

namespace RS3_RR.N

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

noncomputable def ratU (v P : ℕ) : unitInterval := Set.projIcc 0 1 zero_le_one ((v : ℝ) / P)

theorem ratU_val {v P : ℕ} (h : v ≤ P) : ((ratU v P : unitInterval) : ℝ) = (v : ℝ) / P := by
  unfold ratU
  rw [Set.projIcc_of_mem]
  exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast h) (by positivity)⟩

theorem draw_ratU {v P : ℕ} (h : v ≤ P) (m : ℕ) :
    draw (ratU v P) m = min (v * m / P) (m - 1) := by
  unfold draw
  rw [ratU_val h]
  congr 1
  have : (v : ℝ) / P * m = ((v * m : ℕ) : ℝ) / (P : ℕ) := by push_cast; ring
  rw [this, Nat.floor_div_eq_div]

theorem draw_ratU_self {v P : ℕ} (h : v < P) : draw (ratU v P) P = v := by
  rw [draw_ratU h.le, Nat.mul_div_cancel v (by omega)]; omega

theorem draw_zero (m : ℕ) : draw 0 m = 0 := by
  unfold draw; simp

noncomputable def arrCoins (P NC : ℕ) (v : ℕ → ℕ) : Coins :=
  fun k => if k < NC then ratU (v k) P else 0

theorem draw_arrCoins {P NC : ℕ} {v : ℕ → ℕ} (hv : ∀ k < NC, v k < P) (k m : ℕ) :
    draw (arrCoins P NC v k) m = if k < NC then min (v k * m / P) (m - 1) else 0 := by
  unfold arrCoins
  split_ifs with hk
  · exact draw_ratU (hv k hk).le m
  · exact draw_zero m

theorem draw_arrCoins_self {P NC : ℕ} {v : ℕ → ℕ} (hv : ∀ k < NC, v k < P) {k : ℕ}
    (hk : k < NC) : draw (arrCoins P NC v k) P = v k := by
  unfold arrCoins; rw [if_pos hk]; exact draw_ratU_self (hv k hk)

def CS1 : Fin NV := 61
def CS2 : Fin NV := 62
def CS3 : Fin NV := 63

def cnArr (t : Fin NA) (pP pN : Fin NV) : HS :=
  .seq (.setc COUT 0) (.seq (.sub CS1 CIX pN) (.ite CS1
    (.seq (.setc CS2 0) (.seq (.sub CS2 CS2 CIN) (.ite CS2
      (.seq (.aget CS1 t CIX) (.seq (.mul CS1 CS1 CIN) (.seq (.udiv CS1 CS1 pP)
        (.seq (.setc CS3 1) (.seq (.sub CS3 CIN CS3) (.seq (.sub CS2 CS1 CS3)
          (.ite CS2 (.mov COUT CS1) (.mov COUT CS3))))))))
      .skip)))
    .skip))

theorem cnArr_cost (t : Fin NA) (pP pN : Fin NV) : zcost (cnArr t pP pN) ≤ 61 := by
  have := cA_le t
  have h2 : cC 0 = 2 := cC_0
  simp only [cnArr, zcost, cC_0, cC_1]
  omega

theorem cnArr_free (t : Fin NA) (pP pN : Fin NV) :
    (cnArr t pP pN).CoinFree ∧ (cnArr t pP pN).EvalFree := by
  simp [cnArr, HS.CoinFree, HS.EvalFree]

theorem cnArr_spec {E : Env} {wh wg : ℕ} (hwg : 1 ≤ wg) (hW : 2 * wg + 2 ≤ wh) (t : Fin NA)
    {pP pN : Fin NV} (hpP : (pP : ℕ) < 56) (hpN : (pN : ℕ) < 56) (hpP' : pP ≠ COUT)
    (hpN' : pN ≠ COUT) {P NC : ℕ} {v : ℕ → ℕ} (hv : ∀ k < NC, v k < P)
    (hPw : (P : ℤ) * 2 ^ wg ≤ 2 ^ (wh - 2)) (hNC : Win wh NC)
    (Z : ZS) (m k : ℕ) (hm : m < 2 ^ wg) (hk : (k : ℤ) < 2 ^ (wh - 2))
    (hZP : Z.v pP = P) (hZN : Z.v pN = NC) (hZa : ∀ k < NC, Z.a t k = v k)
    (hin : Z.v CIN = m) (hix : Z.v CIX = k) :
    ZRuns E wh (cnArr t pP pN) Z 61 (fun Z' => Z'.v COUT = (draw (arrCoins P NC v k) m : ℤ) ∧
      (∀ y : Fin NV, (y : ℕ) < 56 → y ≠ COUT → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  have hne : ∀ q : Fin NV, (q : ℕ) < 56 → q ≠ CS1 ∧ q ≠ CS2 ∧ q ≠ CS3 ∧ q ≠ CIN ∧ q ≠ CIX := by
    intro q hq; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rintro rfl; exact absurd hq (by decide))
  obtain ⟨p1, p2, p3, p4, p5⟩ := hne pP hpP
  obtain ⟨n1, n2, n3, n4, n5⟩ := hne pN hpN
  have hH : (2:ℤ) ^ (wh - 1) = 2 * 2 ^ (wh - 2) := by rw [← pow_succ']; congr 1; omega
  have hMw : (2:ℤ) ^ wg ≤ 2 ^ (wh - 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hNCb := Win_bnd hNC
  have hm' : (m : ℤ) < 2 ^ wg := by exact_mod_cast hm
  have hM1 : (1 : ℤ) ≤ 2 ^ wg := one_le_pow₀ (by norm_num)
  have hvm : ∀ k < NC, 0 ≤ (v k : ℤ) * m ∧ (v k : ℤ) * m < 2 ^ (wh - 2) := by
    intro k hk
    have h1 : (v k : ℤ) < P := by exact_mod_cast hv k hk
    have h0 : (0 : ℤ) ≤ v k := by positivity
    have hm0 : (0 : ℤ) ≤ m := by positivity
    constructor
    · positivity
    · nlinarith
  have hPpos : ∀ k < NC, (0 : ℤ) < P := by
    intro k hk; have := hv k hk; exact_mod_cast (show 0 < P by omega)
  have hPb : (P : ℤ) < 2 ^ (wh - 1) := by
    have : (P : ℤ) ≤ P * 2 ^ wg := le_mul_of_one_le_right (by positivity) hM1
    have : (0 : ℤ) < 2 ^ (wh - 2) := by positivity
    linarith
  rw [draw_arrCoins hv]
  refine (zsl_runs (cnArr t pP pN) Z ?_ ?_).mono (cnArr_cost t pP pN) (fun _ h => h)
  · simp +decide only [cnArr, zok, zsl, ZS.setv_v, ZS.setv_a, if_true, if_false, p1, p2, p3, p4,
      p5, n1, n2, n3, n4, n5, hin, hix, hZN, hZP, hpP', hpN', Int.toNat_natCast]
    refine ⟨trivial, trivial, toInt_iv' (by omega) (by omega) (by omega), ?_⟩
    by_cases h1 : (k : ℤ) - NC < 0
    · rw [if_pos h1]
      have hkN : k < NC := by omega
      rw [hZa k hkN]
      obtain ⟨hv0, hv1⟩ := hvm k hkN
      have hP0 := hPpos k hkN
      have hq0 : 0 ≤ (v k : ℤ) * m / P := Int.ediv_nonneg hv0 hP0.le
      have hq1 : (v k : ℤ) * m / P ≤ (v k : ℤ) * m := Int.ediv_le_self _ hv0
      generalize (v k : ℤ) * m / P = Q at hq0 hq1 ⊢
      refine ⟨trivial, trivial, toInt_iv' (by omega) (by omega) (by omega), ?_⟩
      by_cases h2 : (0 : ℤ) - m < 0
      · rw [if_pos h2]
        refine ⟨⟨by omega, by omega, ?_⟩, trivial, ⟨hv0, by omega, by omega, hPb⟩, trivial, trivial,
          trivial, toInt_iv' (by omega) (by omega) (by omega), ?_⟩
        · unfold Win at hNC ⊢; omega
        · split_ifs <;> trivial
      · rw [if_neg h2]; trivial
    · rw [if_neg h1]; trivial
  · simp +decide only [cnArr, zsl, if_true, if_false, p1, p2, p3, p4,
      p5, n1, n2, n3, n4, n5, hin, hix, hZN, hZP, hpP', hpN', Int.toNat_natCast, ZS.setv_v,
      ZS.setv_a, ZS.setv_e]
    by_cases h1 : (k : ℤ) - NC < 0
    · have hkN : k < NC := by omega
      simp only [if_pos h1, hZa k hkN]
      by_cases h2 : (0 : ℤ) - m < 0
      · have hm1 : 1 ≤ m := by omega
        simp only [if_pos h2]
        have hq : (((v k * m / P : ℕ)) : ℤ) = ((v k : ℤ) * m) / P := by push_cast; rfl
        rw [← hq]
        by_cases h3 : (((v k * m / P : ℕ)) : ℤ) - (m - 1) < 0
        · simp only [if_pos h3]
          refine ⟨?_, fun y hy hyc => ?_, rfl, rfl⟩
          · simp +decide only [ZS.setv_v, if_true, if_pos hkN]
            push_cast [hm1]; omega
          · obtain ⟨y1, y2, y3, y4, y5⟩ := hne y hy
            simp only [ZS.setv_v, y1, y2, y3, hyc, if_false]
        · simp only [if_neg h3]
          refine ⟨?_, fun y hy hyc => ?_, rfl, rfl⟩
          · simp +decide only [ZS.setv_v, if_true, if_pos hkN]
            push_cast [hm1]; omega
          · obtain ⟨y1, y2, y3, y4, y5⟩ := hne y hy
            simp only [ZS.setv_v, y1, y2, y3, hyc, if_false]
      · have hm0 : m = 0 := by omega
        simp only [if_neg h2]
        refine ⟨?_, fun y hy hyc => ?_, rfl, rfl⟩
        · simp +decide only [ZS.setv_v, if_true, if_false, if_pos hkN, hm0]; try simp
        · obtain ⟨y1, y2, y3, y4, y5⟩ := hne y hy
          simp only [ZS.setv_v, y1, y2, y3, hyc, if_false]
    · have hkN : ¬ k < NC := by omega
      simp only [if_neg h1]
      refine ⟨?_, fun y hy hyc => ?_, rfl, rfl⟩
      · simp +decide only [ZS.setv_v, if_true, if_false, if_neg hkN]; try simp
      · obtain ⟨y1, y2, y3, y4, y5⟩ := hne y hy
        simp only [ZS.setv_v, y1, y2, y3, hyc, if_false]

theorem cnArr_cn {E : Env} {wh wg : ℕ} (hwg : 1 ≤ wg) (hW : 2 * wg + 2 ≤ wh) (t : Fin NA)
    {pP pN : Fin NV} (hpP : (pP : ℕ) < 40) (hpN : (pN : ℕ) < 40) {P NC : ℕ} {v : ℕ → ℕ}
    (hv : ∀ k < NC, v k < P) (hPw : (P : ℤ) * 2 ^ wg ≤ 2 ^ (wh - 2)) (hNC : Win wh NC)
    (τ : ℤ → ℕ) (J : ZS → Prop)
    (hJP : ∀ Z, J Z → Z.v pP = P ∧ Z.v pN = NC ∧ ∀ k < NC, Z.a t k = v k)
    (hJf : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) → Z'.a = Z.a →
      Z'.e = Z.e → J Z') :
    ∀ Z (m k : ℕ), J Z → m < 2 ^ wg → (k : ℤ) < 2 ^ (wh - 2) → Z.v CIN = m → Z.v CIX = k →
      ZRuns E wh (cnArr t pP pN) Z 61 (fun Z' => Z'.v COUT = (draw (arrCoins P NC v k) m : ℤ) ∧
        (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ COUT → Z'.v y = Z.v y) ∧
        (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
        (∀ z, InGr wg z → Z'.e (τ z) = Z.e (τ z)) ∧ J Z') := by
  intro Z m k hJ hm hk hin hix
  obtain ⟨hZP, hZN, hZa⟩ := hJP Z hJ
  refine (cnArr_spec hwg hW t (by omega) (by omega)
    (by rintro rfl; exact absurd hpP (by decide)) (by rintro rfl; exact absurd hpN (by decide))
    hv hPw hNC Z m k hm hk hZP hZN hZa hin hix).mono le_rfl ?_
  rintro Z' ⟨h1, h2, h3, h4⟩
  exact ⟨h1, fun y _ hy hyc => h2 y hy hyc, fun t _ => by rw [h3], fun z _ => by rw [h4],
    hJf Z Z' hJ (fun y hy => h2 y (by omega) (by rintro rfl; exact absurd hy (by decide))) h3 h4⟩

theorem GRel_ofInt (wg : ℕ) (v : ℤ) : GRel false wg v (BitVec.ofInt wg v).toNat := by
  refine ⟨?_, fun h => absurd h (by decide)⟩
  rw [BitVec.toNat_ofInt]
  push_cast
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]

end RS3_RR.N
end


