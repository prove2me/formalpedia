-- Prove2me | Definitions.hex_b7.hex_3d.Def_RecoveryStorage3SUM_I1U1
-- name    : RecoveryStorage3SUM_I1U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:39:32.496584+00:00
-- url     : https://prove2.me/theorems/b73dcc98-466d-4eef-bf57-e517c505eeef
-- title:
--   A verified interpreter for oracle word-RAM programs inside a host program
-- statement:
--   A verified interpreter, written in the structured programming layer over the word RAM, that runs a *guest* oracle word-RAM program inside a *host* program. The guest code is stored as data in host arrays and decoded instruction by instruction. Guest words of width $w_g$ are emulated on host words of width $w_h\ge 2w_g+2$ by reducing arithmetic modulo $2^{w_g}$, and guest memory cells are mapped to host cells by an injective address translation given as a parameter block. Oracle calls of the guest are served by a parameter block of the host.
--
--   The main theorem states that if the guest halts within $t$ steps from a memory $m_g$, then the host interpreter halts within $O(1)$ setup cost plus $t\cdot(3c_T+c_E+245)+5$ steps, where $c_T$ and $c_E$ are the costs of the translation and evaluation blocks, and the host image of the final guest memory is the final guest memory. This unit also contains a variant in which the guest word width is read at run time, so that one fixed host program can run guests of varying width.
--
--   The interpreter lets a data-structure program use previously verified programs (such as the Fiat–Naor inverter of Lemma 2.3 and the FFT of Lemma 2.1) as black boxes.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_80.hex_ae.Def_RecoveryStorage3SUM_W2A1

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

section guest
variable {w : ℕ}

def evalV (N : ℕ) (f : ℕ → ℕ) (x : ℤ) : ℕ := if 0 ≤ x ∧ x < N then f x.toNat else 0

noncomputable def ostepI (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (I : OInstr) (pc c : ℕ)
    (m : ℤ → BitVec w) : Option (ℕ × ℕ × (ℤ → BitVec w)) :=
  match I with
  | .eval i j => some (pc + 1, c, upd m i (BitVec.ofNat w (evalV N f (m j).toInt)))
  | .base (.one i) => some (pc + 1, c, upd m i 1)
  | .base (.add i j k) => some (pc + 1, c, upd m i (m j + m k))
  | .base (.sub i j k) => some (pc + 1, c, upd m i (m j - m k))
  | .base (.mul i j k) => some (pc + 1, c, upd m i (m j * m k))
  | .base (.udiv i j k) => some (pc + 1, c, upd m i (m j / m k))
  | .base (.umod i j k) => some (pc + 1, c, upd m i (m j % m k))
  | .base (.load i j) => some (pc + 1, c, upd m i (m (m j).toInt))
  | .base (.store i j) => some (pc + 1, c, upd m (m i).toInt (m j))
  | .base (.bltz i l) => some (if (m i).toInt < 0 then l else pc + 1, c, m)
  | .base (.coin i j) =>
      some (pc + 1, c + 1, upd m i (BitVec.ofNat w (draw (ω c) (m j).toNat)))
  | .base .halt => none

noncomputable def ostep (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (P : List OInstr) (pc c : ℕ)
    (m : ℤ → BitVec w) : Option (ℕ × ℕ × (ℤ → BitVec w)) :=
  ostepI N f ω (P.getD pc (.base .halt)) pc c m

theorem oexec_succ (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (P : List OInstr) (t pc c : ℕ)
    (m : ℤ → BitVec w) :
    oexec N f P ω (t + 1) pc c m = match ostep N f ω P pc c m with
      | none => some m
      | some (pc', c', m') => oexec N f P ω t pc' c' m' := by
  unfold ostep
  simp only [oexec]
  generalize P.getD pc (.base .halt) = I
  rcases I with I | ⟨i, j⟩
  · cases I <;> rfl
  · rfl

noncomputable def oexecC (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (P : List OInstr) :
    ℕ → ℕ → ℕ → (ℤ → BitVec w) → Option ((ℤ → BitVec w) × ℕ)
  | 0, _, _, _ => none
  | t + 1, pc, c, m => match ostep N f ω P pc c m with
    | none => some (m, c)
    | some (pc', c', m') => oexecC N f ω P t pc' c' m'

theorem oexec_eq_oexecC (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (P : List OInstr) :
    ∀ (t pc c : ℕ) (m : ℤ → BitVec w),
      oexec N f P ω t pc c m = (oexecC N f ω P t pc c m).map Prod.fst := by
  intro t
  induction t with
  | zero => intro pc c m; rfl
  | succ t ih =>
    intro pc c m
    rw [oexec_succ, oexecC]
    rcases ostep N f ω P pc c m with _ | ⟨pc', c', m'⟩
    · rfl
    · exact ih _ _ _

theorem oexecC_of_oexec (N : ℕ) (f : ℕ → ℕ) (ω : Coins) (P : List OInstr) (t pc c : ℕ)
    (m m' : ℤ → BitVec w) (h : oexec N f P ω t pc c m = some m') :
    ∃ c', oexecC N f ω P t pc c m = some (m', c') := by
  rw [oexec_eq_oexecC] at h
  rcases h' : oexecC N f ω P t pc c m with _ | ⟨m1, c1⟩
  · rw [h'] at h; simp at h
  · rw [h'] at h; simp at h; subst h; exact ⟨c1, rfl⟩

end guest

def ZRC (E : Env) (w : ℕ) (s : HS) (Z : ZS) (c k : ℕ) (P : ZS → ℕ → Prop) : Prop :=
  Runs E s (Z.emb w) c k (fun A' c' => ∃ Z', A' = Z'.emb w ∧ P Z' c')

def ZS.ofSt {w : ℕ} (A : St w) : ZS :=
  ⟨fun x => (A.v x).toInt, fun t k => (A.a t k).toInt, fun n => (A.e n).toInt⟩

theorem ZS.ofSt_emb {w : ℕ} (A : St w) : (ZS.ofSt A).emb w = A := by
  cases A; simp [ZS.ofSt, ZS.emb]

def Agr (Zs Z : ZS) : Prop :=
  Z.a = Zs.a ∧ Z.e = Zs.e ∧ ∀ y : Fin NV, (y : ℕ) < 56 → Z.v y = Zs.v y

theorem Agr.refl (Z : ZS) : Agr Z Z := ⟨rfl, rfl, fun _ _ => rfl⟩

theorem Agr.trans {Z1 Z2 Z3 : ZS} (h1 : Agr Z1 Z2) (h2 : Agr Z2 Z3) : Agr Z1 Z3 :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, fun y hy => (h2.2.2 y hy).trans (h1.2.2 y hy)⟩

theorem Agr.symm {Z1 Z2 : ZS} (h : Agr Z1 Z2) : Agr Z2 Z1 :=
  ⟨h.1.symm, h.2.1.symm, fun y hy => (h.2.2 y hy).symm⟩

theorem Agr.setv {Zs Z : ZS} (h : Agr Zs Z) (x : Fin NV) (u : ℤ) :
    Agr (Zs.setv x u) (Z.setv x u) := by
  refine ⟨h.1, h.2.1, fun y hy => ?_⟩
  simp only [ZS.setv_v]; split_ifs
  · rfl
  · exact h.2.2 y hy

theorem Agr.sete {Zs Z : ZS} (h : Agr Zs Z) (n : ℕ) (u : ℤ) :
    Agr (Zs.sete n u) (Z.sete n u) := by
  refine ⟨h.1, ?_, h.2.2⟩
  funext p; simp only [ZS.sete_e]; rw [h.2.1]

theorem Agr.seta {Zs Z : ZS} (h : Agr Zs Z) (t : Fin NA) (k : ℕ) (u : ℤ) :
    Agr (Zs.seta t k u) (Z.seta t k u) := by
  refine ⟨?_, h.2.1, h.2.2⟩
  funext s l; simp only [ZS.seta_a]; rw [h.1]

theorem Agr.setv_hi {Zs Z : ZS} (h : Agr Zs Z) (x : Fin NV) (hx : 56 ≤ (x : ℕ)) (u : ℤ) :
    Agr Zs (Z.setv x u) := by
  refine ⟨h.1, h.2.1, fun y hy => ?_⟩
  simp only [ZS.setv_v]
  rw [if_neg (by rintro rfl; omega)]; exact h.2.2 y hy

def Low : HS → Prop
  | .skip => True
  | .setc _ _ => True
  | .mov _ y => (y : ℕ) < 56
  | .add _ y z => (y : ℕ) < 56 ∧ (z : ℕ) < 56
  | .sub _ y z => (y : ℕ) < 56 ∧ (z : ℕ) < 56
  | .mul _ y z => (y : ℕ) < 56 ∧ (z : ℕ) < 56
  | .udiv _ y z => (y : ℕ) < 56 ∧ (z : ℕ) < 56
  | .umod _ y z => (y : ℕ) < 56 ∧ (z : ℕ) < 56
  | .aget _ _ i => (i : ℕ) < 56
  | .aset _ i y => (i : ℕ) < 56 ∧ (y : ℕ) < 56
  | .eget _ p => (p : ℕ) < 56
  | .eset p y => (p : ℕ) < 56 ∧ (y : ℕ) < 56
  | .seq a b => Low a ∧ Low b
  | .ite x a b => (x : ℕ) < 56 ∧ Low a ∧ Low b
  | _ => False

theorem low_agr {w : ℕ} (s : HS) : Low s → ∀ Zs Z, Agr Zs Z →
    (zok w s Zs → zok w s Z) ∧ Agr (zsl s Zs) (zsl s Z) := by
  induction s with
  | skip => intro _ Zs Z h; exact ⟨id, h⟩
  | setc x k => intro _ Zs Z h; exact ⟨id, h.setv x k⟩
  | mov x y =>
    intro hl Zs Z h; simp only [Low] at hl
    refine ⟨fun _ => trivial, ?_⟩
    simp only [zsl]; rw [h.2.2 y hl]; exact h.setv _ _
  | add x y z =>
    intro hl Zs Z h; obtain ⟨h1, h2⟩ := hl
    refine ⟨fun _ => trivial, ?_⟩
    simp only [zsl]; rw [h.2.2 y h1, h.2.2 z h2]; exact h.setv _ _
  | sub x y z =>
    intro hl Zs Z h; obtain ⟨h1, h2⟩ := hl
    refine ⟨fun _ => trivial, ?_⟩
    simp only [zsl]; rw [h.2.2 y h1, h.2.2 z h2]; exact h.setv _ _
  | mul x y z =>
    intro hl Zs Z h; obtain ⟨h1, h2⟩ := hl
    refine ⟨fun _ => trivial, ?_⟩
    simp only [zsl]; rw [h.2.2 y h1, h.2.2 z h2]; exact h.setv _ _
  | udiv x y z =>
    intro hl Zs Z h; obtain ⟨h1, h2⟩ := hl
    refine ⟨fun hz => ?_, ?_⟩
    · simp only [zok] at hz ⊢; rw [h.2.2 y h1, h.2.2 z h2]; exact hz
    · simp only [zsl]; rw [h.2.2 y h1, h.2.2 z h2]; exact h.setv _ _
  | umod x y z =>
    intro hl Zs Z h; obtain ⟨h1, h2⟩ := hl
    refine ⟨fun hz => ?_, ?_⟩
    · simp only [zok] at hz ⊢; rw [h.2.2 y h1, h.2.2 z h2]; exact hz
    · simp only [zsl]; rw [h.2.2 y h1, h.2.2 z h2]; exact h.setv _ _
  | aget x t i =>
    intro hl Zs Z h; simp only [Low] at hl
    refine ⟨fun hz => ?_, ?_⟩
    · simp only [zok] at hz ⊢; rw [h.2.2 i hl]; exact hz
    · simp only [zsl]; rw [h.2.2 i hl, h.1]; exact h.setv _ _
  | aset t i y =>
    intro hl Zs Z h; obtain ⟨h1, h2⟩ := hl
    refine ⟨fun hz => ?_, ?_⟩
    · simp only [zok] at hz ⊢; rw [h.2.2 i h1]; exact hz
    · simp only [zsl]; rw [h.2.2 i h1, h.2.2 y h2]; exact h.seta _ _ _
  | eget x p =>
    intro hl Zs Z h; simp only [Low] at hl
    refine ⟨fun hz => ?_, ?_⟩
    · simp only [zok] at hz ⊢; rw [h.2.2 p hl]; exact hz
    · simp only [zsl]; rw [h.2.2 p hl, h.2.1]; exact h.setv _ _
  | eset p y =>
    intro hl Zs Z h; obtain ⟨h1, h2⟩ := hl
    refine ⟨fun hz => ?_, ?_⟩
    · simp only [zok] at hz ⊢; rw [h.2.2 p h1]; exact hz
    · simp only [zsl]; rw [h.2.2 p h1, h.2.2 y h2]; exact h.sete _ _
  | coin => intro hl; exact hl.elim
  | orc => intro hl; exact hl.elim
  | loop => intro hl; exact hl.elim
  | seq a b iha ihb =>
    intro hl Zs Z h
    obtain ⟨ha1, ha2⟩ := iha hl.1 Zs Z h
    obtain ⟨hb1, hb2⟩ := ihb hl.2 _ _ ha2
    exact ⟨fun hz => ⟨ha1 hz.1, hb1 hz.2⟩, hb2⟩
  | ite x a b iha ihb =>
    intro hl Zs Z h
    obtain ⟨hx, hla, hlb⟩ := hl
    have e : Z.v x = Zs.v x := h.2.2 x hx
    obtain ⟨ha1, ha2⟩ := iha hla Zs Z h
    obtain ⟨hb1, hb2⟩ := ihb hlb Zs Z h
    refine ⟨fun hz => ?_, ?_⟩
    · obtain ⟨hz1, hz2⟩ := hz
      refine ⟨by rw [e]; exact hz1, ?_⟩
      rw [e]; split_ifs at hz2 ⊢
      · exact ha1 hz2
      · exact hb1 hz2
    · simp only [zsl]; rw [e]; split_ifs
      · exact ha2
      · exact hb2

def ARun (E : Env) (w : ℕ) (s : HS) (Zs : ZS) (c k : ℕ) (Q : ZS → ℕ → Prop) : Prop :=
  ∀ Z, Agr Zs Z → ZRC E w s Z c k (fun Z' c' => ∃ Zs', Q Zs' c' ∧ Agr Zs' Z')

section arun
variable {E : Env} {w : ℕ}

theorem ARun.mono {s : HS} {Zs : ZS} {c k k' : ℕ} {Q Q' : ZS → ℕ → Prop}
    (h : ARun E w s Zs c k Q) (hk : k ≤ k') (hQ : ∀ Z c', Q Z c' → Q' Z c') :
    ARun E w s Zs c k' Q' := by
  intro Z hZ
  refine (h Z hZ).mono hk ?_
  rintro A' c' ⟨Z', rfl, Zs', hq, ha⟩
  exact ⟨Z', rfl, Zs', hQ _ _ hq, ha⟩

theorem ARun.seq {a b : HS} {Zs : ZS} {c k1 k2 : ℕ} {Q1 Q2 : ZS → ℕ → Prop}
    (h1 : ARun E w a Zs c k1 Q1) (h2 : ∀ Zs1 c1, Q1 Zs1 c1 → ARun E w b Zs1 c1 k2 Q2) :
    ARun E w (.seq a b) Zs c (k1 + k2) Q2 := by
  intro Z hZ
  refine Runs.seq (h1 Z hZ) ?_
  rintro A1 c1 ⟨Z1, rfl, Zs1, hq, ha⟩
  exact h2 Zs1 c1 hq Z1 ha

theorem ARun.seq' {a b : HS} {Zs : ZS} {c k1 k2 k : ℕ} {Q1 Q2 : ZS → ℕ → Prop}
    (h1 : ARun E w a Zs c k1 Q1) (h2 : ∀ Zs1 c1, Q1 Zs1 c1 → ARun E w b Zs1 c1 k2 Q2)
    (hk : k1 + k2 ≤ k) : ARun E w (.seq a b) Zs c k Q2 :=
  (ARun.seq h1 h2).mono hk (fun _ _ h => h)

theorem ARun.seqEq {a b : HS} {Zs Zs1 : ZS} {c c1 k1 k2 k : ℕ} {Q : ZS → ℕ → Prop}
    (h1 : ARun E w a Zs c k1 (fun Z c' => Z = Zs1 ∧ c' = c1)) (h2 : ARun E w b Zs1 c1 k2 Q)
    (hk : k1 + k2 ≤ k) : ARun E w (.seq a b) Zs c k Q :=
  ARun.seq' h1 (by rintro _ _ ⟨rfl, rfl⟩; exact h2) hk

theorem ARun.sl {s : HS} (hl : Low s) {Zs : ZS} {c : ℕ} {Q : ZS → ℕ → Prop}
    (hz : zok w s Zs) (hQ : Q (zsl s Zs) c) : ARun E w s Zs c (zcost s) Q := by
  intro Z hZ
  obtain ⟨h1, h2⟩ := low_agr (w := w) s hl Zs Z hZ
  obtain ⟨t, ht, E1⟩ := zsl_exec (E := E) s Z (h1 hz) c
  exact ⟨t, _, c, E1, ⟨_, rfl, _, hQ, h2⟩, ht⟩

theorem ARun.slseq {s b : HS} (hl : Low s) {Zs : ZS} {c k k' : ℕ} {Q : ZS → ℕ → Prop}
    (hz : zok w s Zs) (h : ARun E w b (zsl s Zs) c k Q) (hk : zcost s + k ≤ k') :
    ARun E w (.seq s b) Zs c k' Q :=
  ARun.seqEq (ARun.sl hl hz ⟨rfl, rfl⟩) h hk

theorem ARun.done {Zs : ZS} {c : ℕ} {Q : ZS → ℕ → Prop} (h : Q Zs c) :
    ARun E w .skip Zs c 0 Q :=
  ARun.sl (s := .skip) trivial trivial h

theorem ARun.ite {x : Fin NV} {a b : HS} {Zs : ZS} {c ka kb k : ℕ} {Q : ZS → ℕ → Prop}
    (hx : (x : ℕ) < 56) (hr : (iv w (Zs.v x)).toInt = Zs.v x)
    (ha : Zs.v x < 0 → ARun E w a Zs c ka Q) (hb : ¬ Zs.v x < 0 → ARun E w b Zs c kb Q)
    (hk : max ka kb + 5 ≤ k) : ARun E w (.ite x a b) Zs c k Q := by
  intro Z hZ
  have e : Z.v x = Zs.v x := hZ.2.2 x hx
  refine (Runs.ite (fun h => ?_) (fun h => ?_)).mono hk (fun _ _ h => h)
  · change (iv w (Z.v x)).toInt < 0 at h
    rw [e, hr] at h; exact ha h Z hZ
  · change ¬ (iv w (Z.v x)).toInt < 0 at h
    rw [e, hr] at h; exact hb h Z hZ

theorem draw_le (u : unitInterval) (n : ℕ) : draw u n ≤ n := by
  unfold draw; omega

theorem ARun.coin {x y : Fin NV} (hy : (y : ℕ) < 56) {Zs : ZS} {c : ℕ}
    (h0 : 0 ≤ Zs.v y) (h1 : Zs.v y < 2 ^ (w - 1)) :
    ARun E w (.coin x y) Zs c 1
      (fun Z c' => Z = Zs.setv x (draw (E.ω c) (Zs.v y).toNat) ∧ c' = c + 1) := by
  intro Z hZ
  have e : Z.v y = Zs.v y := hZ.2.2 y hy
  have hw : (2:ℤ) ^ (w - 1) ≤ 2 ^ w := pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1)
  refine ⟨1, _, c + 1, HExec.coin x y (Z.emb w) c, ⟨Z.setv x (draw (E.ω c) (Zs.v y).toNat), ?_,
    _, ⟨rfl, rfl⟩, hZ.setv _ _⟩, le_rfl⟩
  rw [ZS.emb_setv]
  congr 1
  show BitVec.ofNat w (draw (E.ω c) (iv w (Z.v y)).toNat) = _
  rw [e, toNat_iv h0 (by linarith)]
  rw [← BitVec.ofInt_natCast]

end arun

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def PC : Fin NV := 40
def LEN : Fin NV := 41
def MV : Fin NV := 42
def MH : Fin NV := 43
def RUN : Fin NV := 44
def ONE : Fin NV := 45
def OP : Fin NV := 46
def F1 : Fin NV := 47
def F2 : Fin NV := 48
def F3 : Fin NV := 49
def T1 : Fin NV := 50
def T2 : Fin NV := 51
def T3 : Fin NV := 52
def T4 : Fin NV := 53
def EOUT : Fin NV := 53
def IX : Fin NV := 54
def D : Fin NV := 55
def TIN : Fin NV := 56
def TOUT : Fin NV := 57
def EIN : Fin NV := 58

def CA (f : Fin 4) : Fin NA := ⟨28 + f, by show 28 + (f : ℕ) < 32; omega⟩

def InGr (wg : ℕ) (z : ℤ) : Prop := -(2 : ℤ) ^ (wg - 1) ≤ z ∧ z < 2 ^ (wg - 1)

def encF (L : ℕ) : OInstr → Fin 4 → ℤ
  | .base .halt => ![0, 0, 0, 0]
  | .base (.one i) => ![1, i, 0, 0]
  | .base (.add i j k) => ![2, i, j, k]
  | .base (.sub i j k) => ![3, i, j, k]
  | .base (.mul i j k) => ![4, i, j, k]
  | .base (.udiv i j k) => ![5, i, j, k]
  | .base (.umod i j k) => ![6, i, j, k]
  | .base (.load i j) => ![7, i, j, 0]
  | .base (.store i j) => ![8, i, j, 0]
  | .base (.bltz i l) => ![9, i, ((min l L : ℕ) : ℤ), 0]
  | .base (.coin i j) => ![10, i, j, 0]
  | .eval i j => ![11, i, j, 0]

def OpsOK (wg : ℕ) : OInstr → Prop
  | .base .halt => True
  | .base (.one i) => InGr wg i
  | .base (.add i j k) => InGr wg i ∧ InGr wg j ∧ InGr wg k
  | .base (.sub i j k) => InGr wg i ∧ InGr wg j ∧ InGr wg k
  | .base (.mul i j k) => InGr wg i ∧ InGr wg j ∧ InGr wg k
  | .base (.udiv i j k) => InGr wg i ∧ InGr wg j ∧ InGr wg k
  | .base (.umod i j k) => InGr wg i ∧ InGr wg j ∧ InGr wg k
  | .base (.load i j) => InGr wg i ∧ InGr wg j
  | .base (.store i j) => InGr wg i ∧ InGr wg j
  | .base (.bltz i _) => InGr wg i
  | .base (.coin i j) => InGr wg i ∧ InGr wg j
  | .eval i j => InGr wg i ∧ InGr wg j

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
  Ng : ℕ
  fg : ℕ → ℕ
  hwg : 1 ≤ wg
  hW : 2 * wg + 2 ≤ wh
  inj : ∀ z z', InGr wg z → InGr wg z' → τ z = τ z' → z = z'
  bnd : ∀ z, InGr wg z → (τ z : ℤ) < 2 ^ (wh - 1)

  jframe : ∀ Z Z', J Z → (∀ y : Fin NV, (y : ℕ) < 40 → Z'.v y = Z.v y) →
    (∀ t : Fin NA, (t : ℕ) < 28 → Z'.a t = Z.a t) →
    (∀ n, (∀ z, InGr wg z → n ≠ τ z) → Z'.e n = Z.e n) → J Z'

  tr : ∀ Z z, J Z → InGr wg z → Z.v TIN = z →
    ZRuns E wh trB Z cT (fun Z' => Z'.v TOUT = (τ z : ℤ) ∧ Agr Z Z')

  ev : ∀ Z x, J Z → InGr wg x → Z.v EIN = x → Z.v MV = 2 ^ wg →
    ZRuns E wh evB Z cE (fun Z' => Z'.v EOUT = ((evalV Ng fg x % 2 ^ wg : ℕ) : ℤ) ∧
      (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧
      (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
      (∀ z, InGr wg z → Z'.e (τ z) = Z.e (τ z)) ∧ J Z')

structure IState (K : ICtx) (Pg : List OInstr) (Zs : ZS) (pc : ℕ) (mg : ℤ → BitVec K.wg)
    (r : ℤ) : Prop where
  hpc : Zs.v PC = ((min pc Pg.length : ℕ) : ℤ)
  hlen : Zs.v LEN = Pg.length
  hM : Zs.v MV = 2 ^ K.wg
  hMh : Zs.v MH = 2 ^ (K.wg - 1)
  hrun : Zs.v RUN = r
  hone : Zs.v ONE = 1
  hcode : ∀ p < Pg.length, ∀ f, Zs.a (CA f) p = encF Pg.length (Pg.getD p (.base .halt)) f
  hG : ∀ z, InGr K.wg z → Zs.e (K.τ z) = ((mg z).toNat : ℤ)
  hJ : K.J Zs

section
variable {K : ICtx} {Pg : List OInstr} {pc : ℕ} {mg : ℤ → BitVec K.wg} {r : ℤ}

theorem IState.frame {Zs Zs' : ZS} (h : IState K Pg Zs pc mg r)
    (hv : ∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 46 → Zs'.v y = Zs.v y)
    (ha : ∀ f, Zs'.a (CA f) = Zs.a (CA f))
    (he : ∀ z, InGr K.wg z → Zs'.e (K.τ z) = Zs.e (K.τ z)) (hJ : K.J Zs') :
    IState K Pg Zs' pc mg r where
  hpc := (hv PC (by decide) (by decide)).trans h.hpc
  hlen := (hv LEN (by decide) (by decide)).trans h.hlen
  hM := (hv MV (by decide) (by decide)).trans h.hM
  hMh := (hv MH (by decide) (by decide)).trans h.hMh
  hrun := (hv RUN (by decide) (by decide)).trans h.hrun
  hone := (hv ONE (by decide) (by decide)).trans h.hone
  hcode p hp f := by rw [ha f]; exact h.hcode p hp f
  hG z hz := by rw [he z hz]; exact h.hG z hz
  hJ := hJ

theorem jframe_agr {Zs Z : ZS} (hJ : K.J Zs) (h : Agr Zs Z) : K.J Z :=
  K.jframe Zs Z hJ (fun y hy => h.2.2 y (by omega)) (fun t _ => by rw [h.1])
    (fun n _ => by rw [h.2.1])

theorem IState.agr {Zs Z : ZS} (h : IState K Pg Zs pc mg r) (hA : Agr Zs Z) :
    IState K Pg Z pc mg r :=
  h.frame (fun y _ hy => hA.2.2 y (by omega)) (fun f => by rw [hA.1])
    (fun z _ => by rw [hA.2.1]) (jframe_agr h.hJ hA)

theorem IState.setv {Zs : ZS} (h : IState K Pg Zs pc mg r) (x : Fin NV) (hx : 46 ≤ (x : ℕ))
    (u : ℤ) : IState K Pg (Zs.setv x u) pc mg r :=
  h.frame (fun y _ hy => by simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; omega)])
    (fun _ => rfl) (fun _ _ => rfl)
    (K.jframe Zs _ h.hJ (fun y hy => by simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; omega)])
      (fun _ _ => rfl) (fun _ _ => rfl))

theorem IState.setPC {Zs : ZS} (h : IState K Pg Zs pc mg r) (pc' : ℕ) :
    IState K Pg (Zs.setv PC ((min pc' Pg.length : ℕ) : ℤ)) pc' mg r where
  hpc := by simp
  hlen := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hlen
  hM := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hM
  hMh := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hMh
  hrun := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hrun
  hone := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hone
  hcode := h.hcode
  hG := h.hG
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem IState.setRun {Zs : ZS} (h : IState K Pg Zs pc mg r) (r' : ℤ) :
    IState K Pg (Zs.setv RUN r') pc mg r' where
  hpc := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hpc
  hlen := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hlen
  hM := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hM
  hMh := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hMh
  hrun := by simp
  hone := by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact h.hone
  hcode := h.hcode
  hG := h.hG
  hJ := K.jframe Zs _ h.hJ (fun y hy => by
      simp only [ZS.setv_v]; rw [if_neg (by rintro rfl; exact absurd hy (by decide))])
    (fun _ _ => rfl) (fun _ _ => rfl)

theorem IState.write {Zs : ZS} (h : IState K Pg Zs pc mg r) {i : ℤ} (hi : InGr K.wg i)
    (v : BitVec K.wg) :
    IState K Pg (Zs.sete (K.τ i) (v.toNat : ℤ)) pc (upd mg i v) r where
  hpc := h.hpc
  hlen := h.hlen
  hM := h.hM
  hMh := h.hMh
  hrun := h.hrun
  hone := h.hone
  hcode := h.hcode
  hG := fun z hz => by
    simp only [ZS.sete_e, upd_eq]
    by_cases hzi : z = i
    · subst hzi; simp
    · rw [if_neg (fun e => hzi (K.inj z i hz hi e)), if_neg hzi]; exact h.hG z hz
  hJ := K.jframe Zs _ h.hJ (fun _ _ => rfl) (fun _ _ => rfl) (fun n hn => by
    simp only [ZS.sete_e]; rw [if_neg (hn i hi)])

end

structure Blk where
  trB : HS
  evB : HS

def ICtx.blk (K : ICtx) : Blk := ⟨K.trB, K.evB⟩

instance : Coe ICtx Blk := ⟨ICtx.blk⟩

@[simp] theorem ICtx.blk_trB (K : ICtx) : K.blk.trB = K.trB := rfl
@[simp] theorem ICtx.blk_evB (K : ICtx) : K.blk.evB = K.evB := rfl

def rd (K : Blk) (x a : Fin NV) : HS := .seq (.mov TIN a) (.seq K.trB (.eget x TOUT))

def wr (K : Blk) (a x : Fin NV) : HS := .seq (.mov TIN a) (.seq K.trB (.eset TOUT x))

def evc (K : Blk) : HS := .seq (.mov EIN T2) K.evB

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
    Runs K.E (.seq (.mov TIN a) (.seq K.trB s)) (Z.emb K.wh) c (2 + (K.cT + k)) P := by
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

theorem rd_run {x a : Fin NV} (ha : (a : ℕ) < 56) {Zs : ZS} {c : ℕ} {z : ℤ}
    (hJ : K.J Zs) (hz : InGr K.wg z) (haz : Zs.v a = z) :
    ARun K.E K.wh (rd K x a) Zs c (K.cT + 3)
      (fun Zs' c' => Zs' = Zs.setv x (Zs.e (K.τ z)) ∧ c' = c) := by
  intro Z hZ
  refine (trB_run K ha hJ hz haz hZ (k := 1) (fun Z2 hout hA2 => ?_)).mono (by omega)
    (fun _ _ h => h)
  have h0 := toInt_tout K hz hout
  refine ⟨1, _, c, HExec.eget x TOUT _ c (by rw [h0]; positivity),
    ⟨Z2.setv x (Z2.e (K.τ z)), ?_, _, ⟨rfl, rfl⟩, ?_⟩, le_rfl⟩
  · rw [ZS.emb_setv]; unfold St.nat; rw [h0]; simp [ZS.emb]
  · rw [hA2.2.1]; exact hA2.setv _ _

theorem wr_run {a x : Fin NV} (ha : (a : ℕ) < 56) (hx : (x : ℕ) < 56) {Zs : ZS} {c : ℕ}
    {z : ℤ} (hJ : K.J Zs) (hz : InGr K.wg z) (haz : Zs.v a = z) :
    ARun K.E K.wh (wr K a x) Zs c (K.cT + 3)
      (fun Zs' c' => Zs' = Zs.sete (K.τ z) (Zs.v x) ∧ c' = c) := by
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

end

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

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
  .seq (rd K T1 F2) (.seq (.coin T2 T1) (.seq (wr K F1 T2) adv))
def cEval (K : Blk) : HS :=
  .seq (rd K T1 F2) (.seq (sgn T2 T1) (.seq (evc K) (.seq (wr K F1 EOUT) adv)))

def StepPost (K : ICtx) (Pg : List OInstr) (ωg : Coins) (off pc c : ℕ) (mg : ℤ → BitVec K.wg)
    (Zs' : ZS) (c' : ℕ) : Prop :=
  match ostep K.Ng K.fg ωg Pg pc c mg with
  | none => IState K Pg Zs' pc mg 0 ∧ c' = off + c
  | some (pc', c2, mg') => IState K Pg Zs' pc' mg' (-1) ∧ c' = off + c2

section
variable (K : ICtx) {Pg : List OInstr} {pc : ℕ} {mg : ℤ → BitVec K.wg}

theorem fin_wr {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {A X : Fin NV} (hA : (A : ℕ) < 56) (hX : (X : ℕ) < 56) {i : ℤ} (hi : InGr K.wg i)
    (hAi : Zs.v A = i) (v : BitVec K.wg) (hXv : Zs.v X = (v.toNat : ℤ)) {c : ℕ} :
    ARun K.E K.wh (.seq (wr K A X) adv) Zs c (K.cT + 4)
      (fun Zs' c' => IState K Pg Zs' (pc + 1) (upd mg i v) (-1) ∧ c' = c) := by
  refine ARun.seqEq (wr_run K hA hX h.hJ hi hAi)
    (ARun.sl (s := adv) ⟨by decide, by decide⟩ trivial ⟨?_, rfl⟩) (by simp [zcost, adv])
  have e : Zs.v PC + Zs.v ONE = ((min (pc + 1) Pg.length : ℕ) : ℤ) := by
    rw [h.hpc, h.hone]; push_cast; omega
  simp only [zsl, adv, ZS.sete_v, e, hXv]
  exact (h.write hi v).setPC (pc + 1)

theorem sgn_run {Zs : ZS} {r : ℤ} (h : IState K Pg Zs pc mg r) {x y : Fin NV}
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

theorem cHalt_run {Zs : ZS} {r : ℤ} (h : IState K Pg Zs pc mg r) {c : ℕ} :
    ARun K.E K.wh cHalt Zs c 2 (fun Zs' c' => IState K Pg Zs' pc mg 0 ∧ c' = c) :=
  ARun.sl (s := .setc RUN 0) trivial trivial ⟨h.setRun 0, rfl⟩

theorem cAr_run {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j k : ℤ} (hi : InGr K.wg i) (hj : InGr K.wg j) (hk : InGr K.wg k)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) (hF3 : Zs.v F3 = k) (op : HS) (v : BitVec K.wg)
    (hop : ∀ Zs1 : ZS, IState K Pg Zs1 pc mg (-1) → Zs1.v F1 = i →
      Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
      Low op ∧ zok K.wh op Zs1 ∧ IState K Pg (zsl op Zs1) pc mg (-1) ∧
        (zsl op Zs1).v F1 = i ∧ (zsl op Zs1).v T1 = (v.toNat : ℤ) ∧ zcost op ≤ 3) {c : ℕ} :
    ARun K.E K.wh (cAr K op) Zs c (3 * K.cT + 13)
      (fun Zs' c' => IState K Pg Zs' (pc + 1) (upd mg i v) (-1) ∧ c' = c) := by
  unfold cAr
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ hj hF2) ?_ (k2 := 2 * K.cT + 10)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ j))
  refine ARun.seq' (rd_run K (x := T2) (by decide) h1.hJ hk
    (by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact hF3)) ?_ (k2 := K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := h1.setv T2 (by decide) ((Zs.setv T1 (Zs.e (K.τ j))).e (K.τ k))
  obtain ⟨hl, hz, h3, h3F, h3T, hc⟩ := hop _ h2
    (by simp only [ZS.setv_v]; rw [if_neg (by decide), if_neg (by decide)]; exact hF1)
    (by simp +decide only [ZS.setv_v, if_true, if_false]; exact h.hG j hj)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; exact h.hG k hk)
  exact ARun.slseq hl hz (fin_wr K h3 hpc (by decide) (by decide) hi h3F v h3T) (by omega)

end

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def Kc (K : ICtx) : ℕ := 3 * K.cT + K.cE + 40

section
variable (K : ICtx) {Pg : List OInstr} {pc : ℕ} {mg : ℤ → BitVec K.wg}

theorem StepPost_some {ωg : Coins} {off c : ℕ} {I : OInstr}
    (hI : Pg.getD pc (.base .halt) = I) {pc' c2 : ℕ} {mg' : ℤ → BitVec K.wg}
    (hst : ostepI K.Ng K.fg ωg I pc c mg = some (pc', c2, mg')) {Zs' : ZS} {c' : ℕ}
    (h1 : IState K Pg Zs' pc' mg' (-1)) (h2 : c' = off + c2) :
    StepPost K Pg ωg off pc c mg Zs' c' := by
  unfold StepPost ostep; rw [hI, hst]; exact ⟨h1, h2⟩

theorem StepPost_none {ωg : Coins} {off c : ℕ} {I : OInstr}
    (hI : Pg.getD pc (.base .halt) = I) (hst : ostepI K.Ng K.fg ωg I pc c mg = none)
    {Zs' : ZS} {c' : ℕ} (h1 : IState K Pg Zs' pc mg 0) (h2 : c' = off + c) :
    StepPost K Pg ωg off pc c mg Zs' c' := by
  unfold StepPost ostep; rw [hI, hst]; exact ⟨h1, h2⟩

section ops
variable {i j k : ℤ}

theorem op_add : ∀ Zs1 : ZS, IState K Pg Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opAdd ∧ zok K.wh opAdd Zs1 ∧ IState K Pg (zsl opAdd Zs1) pc mg (-1) ∧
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

theorem op_sub : ∀ Zs1 : ZS, IState K Pg Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opSub ∧ zok K.wh opSub Zs1 ∧ IState K Pg (zsl opSub Zs1) pc mg (-1) ∧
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

theorem op_mul : ∀ Zs1 : ZS, IState K Pg Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opMul ∧ zok K.wh opMul Zs1 ∧ IState K Pg (zsl opMul Zs1) pc mg (-1) ∧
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

theorem op_udiv : ∀ Zs1 : ZS, IState K Pg Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opUdiv ∧ zok K.wh opUdiv Zs1 ∧ IState K Pg (zsl opUdiv Zs1) pc mg (-1) ∧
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

theorem op_umod : ∀ Zs1 : ZS, IState K Pg Zs1 pc mg (-1) → Zs1.v F1 = i →
    Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
    Low opUmod ∧ zok K.wh opUmod Zs1 ∧ IState K Pg (zsl opUmod Zs1) pc mg (-1) ∧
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

variable (ωg : Coins) (off : ℕ)

theorem case_ar {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {I : OInstr} (hI : Pg.getD pc (.base .halt) = I) {i j k : ℤ} (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hk : InGr K.wg k)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) (hF3 : Zs.v F3 = k) (op : HS) (v : BitVec K.wg)
    (hop : ∀ Zs1 : ZS, IState K Pg Zs1 pc mg (-1) → Zs1.v F1 = i →
      Zs1.v T1 = ((mg j).toNat : ℤ) → Zs1.v T2 = ((mg k).toNat : ℤ) →
      Low op ∧ zok K.wh op Zs1 ∧ IState K Pg (zsl op Zs1) pc mg (-1) ∧
        (zsl op Zs1).v F1 = i ∧ (zsl op Zs1).v T1 = (v.toNat : ℤ) ∧ zcost op ≤ 3) {c : ℕ}
    (hst : ostepI K.Ng K.fg ωg I pc c mg = some (pc + 1, c, upd mg i v)) :
    ARun K.E K.wh (cAr K op) Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) :=
  (cAr_run K h hpc hi hj hk hF1 hF2 hF3 op v hop).mono (by unfold Kc; omega)
    (fun _ _ hh => StepPost_some K hI hst hh.1 hh.2)

theorem case_halt {Zs : ZS} (h : IState K Pg Zs pc mg (-1))
    (hI : Pg.getD pc (.base .halt) = .base .halt) {c : ℕ} :
    ARun K.E K.wh cHalt Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) :=
  (cHalt_run K h).mono (by unfold Kc; omega) (fun _ _ hh => StepPost_none K hI rfl hh.1 hh.2)

theorem case_one {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.one i)) (hi : InGr K.wg i)
    (hF1 : Zs.v F1 = i) {c : ℕ} :
    ARun K.E K.wh (cOne K) Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) := by
  unfold cOne
  have h1 := h.setv T1 (by decide) 1
  have hv : (1 : BitVec K.wg).toNat = 1 := by have := K.hwg; simp; omega
  refine ARun.slseq (s := .setc T1 1) trivial trivial
    ((fin_wr K h1 hpc (by decide) (by decide) hi
      (by simp only [ZS.setv_v]; rw [if_neg (by decide)]; exact hF1) 1
      (by rw [hv]; simp +decide only [ZS.setv_v, if_true])).mono le_rfl
      (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)) (by simp [zcost, cC_1, Kc]; omega)

theorem case_load {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.load i j)) (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cLoad K) Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) := by
  unfold cLoad
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ hj hF2) ?_ (k2 := 2 * K.cT + 15)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ j))
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg j)
    (by simp +decide only [ZS.setv_v, if_true]; exact h.hG j hj)) ?_ (k2 := 2 * K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (Zs.e (K.τ j))).v T1 -
    (Zs.setv T1 (Zs.e (K.τ j))).v MH)).setv T2 (by decide) (mg j).toInt
  refine ARun.seq' (rd_run K (x := T3) (by decide) h2.hJ (InGr_toInt (mg j))
    (by simp +decide only [ZS.setv_v, if_true, if_false])) ?_ (k2 := K.cT + 4) (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  refine (fin_wr K (h2.setv T3 (by decide) _) hpc (by decide) (by decide) hi
    (by simp +decide only [ZS.setv_v, if_false]; exact hF1) (mg (mg j).toInt)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; exact h.hG _ (InGr_toInt _))).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)

theorem case_store {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.store i j)) (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cStore K) Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) := by
  unfold cStore
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ hi hF1) ?_ (k2 := 2 * K.cT + 15)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ i))
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg i)
    (by simp +decide only [ZS.setv_v, if_true]; exact h.hG i hi)) ?_ (k2 := 2 * K.cT + 7)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (Zs.e (K.τ i))).v T1 -
    (Zs.setv T1 (Zs.e (K.τ i))).v MH)).setv T2 (by decide) (mg i).toInt
  refine ARun.seq' (rd_run K (x := T3) (by decide) h2.hJ hj
    (by simp +decide only [ZS.setv_v, if_false]; exact hF2)) ?_ (k2 := K.cT + 4) (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  refine (fin_wr K (h2.setv T3 (by decide) _) hpc (by decide) (by decide) (InGr_toInt (mg i))
    (by simp +decide only [ZS.setv_v, if_false, if_true]) (mg j)
    (by simp +decide only [ZS.setv_v, ZS.setv_e, if_true, if_false]; exact h.hG _ hj)).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)

theorem case_bltz {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i : ℤ} {l : ℕ} (hI : Pg.getD pc (.base .halt) = .base (.bltz i l)) (hi : InGr K.wg i)
    (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = ((min l Pg.length : ℕ) : ℤ)) {c : ℕ} :
    ARun K.E K.wh (cBltz K) Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) := by
  unfold cBltz
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ hi hF1) ?_ (k2 := 8)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have hn := h.hG i hi
  have hb := bv_lt (mg i); have h2 := mh2 K; have hH := MH_bnd K
  have hsp := toInt_split K.hwg (mg i)
  refine ARun.slseq (s := .sub D T1 MH) ⟨by decide, by decide⟩ trivial ?_ (k := 7)
    (by simp [zcost])
  set Zs1 := Zs.setv T1 (Zs.e (K.τ i)) with hZs1
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ i))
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

theorem case_coin (hω : ∀ n, ωg n = K.E.ω (off + n)) {Zs : ZS} (h : IState K Pg Zs pc mg (-1))
    (hpc : pc < Pg.length) {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .base (.coin i j))
    (hi : InGr K.wg i) (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cCoin K) Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) := by
  unfold cCoin
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ hj hF2) ?_ (k2 := K.cT + 5)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have hn := h.hG j hj
  have hb := bv_lt (mg j); have hH := MH_bnd K; have hM2 := M_ge K
  have hT1 : (Zs.setv T1 (Zs.e (K.τ j))).v T1 = ((mg j).toNat : ℤ) := by
    simp +decide only [ZS.setv_v, if_true]; exact hn
  refine ARun.seq' (ARun.coin (x := T2) (y := T1) (by decide) (by rw [hT1]; positivity)
    (by rw [hT1]; linarith)) ?_ (k2 := K.cT + 4) (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := (h.setv T1 (by decide) (Zs.e (K.τ j))).setv T2 (by decide)
    (draw (K.E.ω (off + c)) ((Zs.setv T1 (Zs.e (K.τ j))).v T1).toNat)
  have hd := draw_le (ωg c) (mg j).toNat
  have hv : (BitVec.ofNat K.wg (draw (ωg c) (mg j).toNat)).toNat = draw (ωg c) (mg j).toNat := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (lt_of_le_of_lt hd (mg j).isLt)
  refine (fin_wr K h1 hpc (by decide) (by decide) hi
    (by simp +decide only [ZS.setv_v, if_false]; exact hF1)
    (BitVec.ofNat K.wg (draw (ωg c) (mg j).toNat)) ?_).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 (by rw [hh.2]; omega))
  rw [hv]; simp +decide only [ZS.setv_v, if_true, if_false]; rw [hn, hω c]; simp

theorem case_eval {Zs : ZS} (h : IState K Pg Zs pc mg (-1)) (hpc : pc < Pg.length)
    {i j : ℤ} (hI : Pg.getD pc (.base .halt) = .eval i j) (hi : InGr K.wg i)
    (hj : InGr K.wg j) (hF1 : Zs.v F1 = i) (hF2 : Zs.v F2 = j) {c : ℕ} :
    ARun K.E K.wh (cEval K) Zs (off + c) (Kc K) (StepPost K Pg ωg off pc c mg) := by
  unfold cEval
  refine ARun.seq' (rd_run K (x := T1) (by decide) h.hJ hj hF2) ?_ (k2 := 2 * K.cT + K.cE + 14)
    (by unfold Kc; omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h1 := h.setv T1 (by decide) (Zs.e (K.τ j))
  refine ARun.seq' (sgn_run K h1 (x := T2) (y := T1) (by decide) (by decide) (mg j)
    (by simp +decide only [ZS.setv_v, if_true]; exact h.hG j hj)) ?_ (k2 := K.cT + K.cE + 6)
    (by omega)
  rintro _ _ ⟨rfl, rfl⟩
  have h2 := (h1.setv D (by decide) ((Zs.setv T1 (Zs.e (K.τ j))).v T1 -
    (Zs.setv T1 (Zs.e (K.τ j))).v MH)).setv T2 (by decide) (mg j).toInt
  refine ARun.seq' (evc_run K h2.hJ (InGr_toInt (mg j)) (by simp +decide only [ZS.setv_v, if_true, if_false]) h2.hM)
    ?_ (k2 := K.cT + 4) (by omega)
  rintro Zs3 _ ⟨rfl, hout, hv, ha, he, hJ3⟩
  have h3 : IState K Pg Zs3 pc mg (-1) :=
    h2.frame (fun y h1 h2 => hv y h1 (by omega) (by rintro rfl; exact absurd h2 (by decide)))
      (fun f => ha _ (by simp [CA])) he hJ3
  refine (fin_wr K h3 hpc (by decide) (by decide) hi ?_
    (BitVec.ofNat K.wg (evalV K.Ng K.fg (mg j).toInt)) ?_).mono le_rfl
    (fun _ _ hh => StepPost_some K hI rfl hh.1 hh.2)
  · rw [hv F1 (by decide) (by decide) (by decide)]
    simp +decide only [ZS.setv_v, if_false]; exact hF1
  · rw [hout, BitVec.toNat_ofNat]

end

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def chain (x : Fin NV) : List HS → HS
  | [] => .skip
  | [a] => a
  | a :: b :: r => .seq (.sub x x ONE) (.ite x a (chain x (b :: r)))

theorem chain_run {E : Env} {w : ℕ} (x : Fin NV) (hx : (x : ℕ) < 56) (hxo : x ≠ ONE)
    (hw : (16:ℤ) < 2 ^ (w - 1)) :
    ∀ (cs : List HS) (j : ℕ) (Zs : ZS) (c k : ℕ) (Q : ZS → ℕ → Prop), j < cs.length →
      cs.length ≤ 16 → Zs.v x = j → Zs.v ONE = 1 →
      (∀ Zs' : ZS, (∀ y, y ≠ x → Zs'.v y = Zs.v y) → Zs'.a = Zs.a → Zs'.e = Zs.e →
        ARun E w (cs.getD j .skip) Zs' c k Q) →
      ARun E w (chain x cs) Zs c (6 * cs.length + k) Q := by
  have hw0 : 0 < w := by
    rcases w with _ | w
    · norm_num at hw
    · omega
  intro cs
  induction cs with
  | nil => intro j _ _ _ _ hj; simp at hj
  | cons a rest ih =>
    intro j Zs c k Q hj hlen hxj hone hcase
    cases rest with
    | nil =>
      have : j = 0 := by simp at hj; omega
      subst this
      exact (hcase Zs (fun _ _ => rfl) rfl rfl).mono (by simp) (fun _ _ h => h)
    | cons b r =>
      simp only [List.length_cons] at hj hlen ⊢
      simp only [chain]
      refine ARun.slseq (s := .sub x x ONE) ⟨hx, by decide⟩ trivial ?_
        (k := 6 * (r.length + 1) + k + 5) (by simp [zcost]; omega)
      simp only [zsl]
      rw [hxj, hone]
      have hv : (Zs.setv x ((j : ℤ) - 1)).v x = (j : ℤ) - 1 := by simp
      refine ARun.ite hx ?_ (fun hlt => ?_) (fun hlt => ?_) (ka := k)
        (kb := 6 * (r.length + 1) + k) (by omega)
      · rw [hv]; apply toInt_iv' hw0 <;> omega
      · have : j = 0 := by rw [hv] at hlt; omega
        subst this
        exact hcase _ (fun y hy => by simp [hy]) rfl rfl
      · rw [hv] at hlt
        have hj1 : 1 ≤ j := by omega
        have H := ih (j - 1) (Zs.setv x ((j : ℤ) - 1)) c k Q (by simp; omega) (by simp; omega)
          (by simp; omega)
          (by simp only [ZS.setv_v]; rw [if_neg (Ne.symm hxo)]; exact hone)
          (fun Zs' h1 h2 h3 => by
            have e : (a :: b :: r).getD j HS.skip = (b :: r).getD (j - 1) HS.skip := by
              obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
              simp
            have := hcase Zs' (fun y hy => by rw [h1 y hy]; simp [hy]) h2 h3
            rwa [e] at this)
        simpa using H

def fetch : HS :=
  .seq (.aget OP (CA 0) PC) (.seq (.aget F1 (CA 1) PC) (.seq (.aget F2 (CA 2) PC)
    (.aget F3 (CA 3) PC)))

def cCoinB (K : Blk) (cfr : Bool) : HS := if cfr then cHalt else cCoin K

def icases (K : Blk) (cfr : Bool) : List HS :=
  [cHalt, cOne K, cAr K opAdd, cAr K opSub, cAr K opMul, cAr K opUdiv, cAr K opUmod, cLoad K,
    cStore K, cBltz K, cCoinB K cfr, cEval K]

def body (K : Blk) (cfr : Bool) : HS :=
  .seq (.sub D PC LEN) (.ite D (.seq fetch (chain OP (icases K cfr))) cHalt)

section
variable (K : ICtx) {Pg : List OInstr} {pc : ℕ} {mg : ℤ → BitVec K.wg}

theorem Win_bnd {w L : ℕ} (h : Win w L) : (132 + 32 * L : ℤ) ≤ 2 ^ (w - 1) := by
  unfold Win at h; exact_mod_cast (by omega : 132 + 32 * L ≤ 2 ^ (w - 1))

theorem dispatch_run (cfr : Bool) {Zs : ZS} {c : ℕ} {Q : ZS → ℕ → Prop}
    (h : IState K Pg Zs pc mg (-1))
    (hw : (16:ℤ) < 2 ^ (K.wh - 1)) (j : ℕ) (hj : j < 12) (hop : Zs.v OP = j)
    (hcase : ∀ Zs', IState K Pg Zs' pc mg (-1) → Zs'.v F1 = Zs.v F1 → Zs'.v F2 = Zs.v F2 →
      Zs'.v F3 = Zs.v F3 → ARun K.E K.wh ((icases K cfr).getD j .skip) Zs' c (Kc K) Q) :
    ARun K.E K.wh (chain OP (icases K cfr)) Zs c (72 + Kc K) Q := by
  refine (chain_run OP (by decide) (by decide) hw (icases K cfr) j Zs c (Kc K) Q
    (by simp [icases]; omega) (by simp [icases]) hop h.hone ?_).mono
    (by simp [icases]) (fun _ _ h => h)
  intro Zs' h1 h2 h3
  refine hcase Zs' (h.frame (fun y a b => h1 y (by rintro rfl; exact absurd b (by decide)))
    (fun f => by rw [h2]) (fun z _ => by rw [h3]) (K.jframe Zs Zs' h.hJ
      (fun y hy => h1 y (by rintro rfl; exact absurd hy (by decide))) (fun t _ => by rw [h2])
      (fun n _ => by rw [h3]))) (h1 F1 (by decide)) (h1 F2 (by decide)) (h1 F3 (by decide))

theorem body_run (cfr : Bool) (ωg : Coins) (off : ℕ) (hω : ∀ n, ωg n = K.E.ω (off + n))
    (hops : ∀ I ∈ Pg, OpsOK K.wg I) (hcf : cfr = true → OCoinFree Pg)
    (hwin : Win K.wh Pg.length) {Zs : ZS} {c : ℕ}
    (h : IState K Pg Zs pc mg (-1)) :
    ARun K.E K.wh (body K cfr) Zs (off + c) (Kc K + 200) (StepPost K Pg ωg off pc c mg) := by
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
    have h2 : IState K Pg (zsl fetch Zs1) pc mg (-1) := by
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
        exact dispatch_run K cfr h2 hw16 0 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' _ _ _ => case_halt K ωg off h' hI)
      | one i =>
        exact dispatch_run K cfr h2 hw16 1 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 _ _ => case_one K ωg off h' hpc hI hok (by rw [e1, hF1]; rfl))
      | add i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K cfr h2 hw16 2 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K ωg off h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opAdd (mg j + mg k) (op_add K) rfl)
      | sub i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K cfr h2 hw16 3 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K ωg off h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opSub (mg j - mg k) (op_sub K) rfl)
      | mul i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K cfr h2 hw16 4 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K ωg off h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opMul (mg j * mg k) (op_mul K) rfl)
      | udiv i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K cfr h2 hw16 5 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K ωg off h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opUdiv (mg j / mg k) (op_udiv K) rfl)
      | umod i j k =>
        obtain ⟨hi, hj, hk⟩ := hok
        exact dispatch_run K cfr h2 hw16 6 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 e3 => case_ar K ωg off h' hpc hI hi hj hk (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl) (by rw [e3, hF3]; rfl) opUmod (mg j % mg k) (op_umod K) rfl)
      | load i j =>
        obtain ⟨hi, hj⟩ := hok
        exact dispatch_run K cfr h2 hw16 7 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_load K ωg off h' hpc hI hi hj (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl))
      | store i j =>
        obtain ⟨hi, hj⟩ := hok
        exact dispatch_run K cfr h2 hw16 8 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_store K ωg off h' hpc hI hi hj (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl))
      | bltz i l =>
        exact dispatch_run K cfr h2 hw16 9 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_bltz K ωg off h' hpc hI hok (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl))
      | coin i j =>
        obtain ⟨hi, hj⟩ := hok
        cases cfr with
        | true => exact absurd hIm (hcf rfl i j)
        | false =>
        exact dispatch_run K false h2 hw16 10 (by norm_num) (by rw [hF0]; rfl)
          (fun Zs' h' e1 e2 _ => case_coin K ωg off hω h' hpc hI hi hj (by rw [e1, hF1]; rfl)
            (by rw [e2, hF2]; rfl))
    · obtain ⟨hi, hj⟩ := hok
      exact dispatch_run K cfr h2 hw16 11 (by norm_num) (by rw [hF0]; rfl)
        (fun Zs' h' e1 e2 _ => case_eval K ωg off h' hpc hI hi hj (by rw [e1, hF1]; rfl)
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

def interpLoop (K : Blk) (cfr : Bool) : HS := .loop RUN (body K cfr)

theorem toInt_run {w : ℕ} (hw : 2 ≤ w) (r : ℤ) (hr : r = -1 ∨ r = 0) :
    (iv w r).toInt = r := by
  apply toInt_iv' (by omega)
  · have : (1:ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
    rcases hr with rfl | rfl <;> omega
  · have : (1:ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
    rcases hr with rfl | rfl <;> omega

theorem loop_run (K : ICtx) (cfr : Bool) (Pg : List OInstr) (ωg : Coins) (off : ℕ)
    (hω : ∀ n, ωg n = K.E.ω (off + n)) (hops : ∀ I ∈ Pg, OpsOK K.wg I)
    (hcf : cfr = true → OCoinFree Pg) (hwin : Win K.wh Pg.length) :
    ∀ (t pc c : ℕ) (mg mg' : ℤ → BitVec K.wg) (cf : ℕ) (Zs : ZS),
      IState K Pg Zs pc mg (-1) → oexecC K.Ng K.fg ωg Pg t pc c mg = some (mg', cf) →
      ZRC K.E K.wh (interpLoop K cfr) Zs (off + c) (t * (Kc K + 205) + 5)
        (fun Z' c' => ∃ pcf, IState K Pg Z' pcf mg' 0 ∧ c' = off + cf) := by
  have hw2 : 2 ≤ K.wh := by have := K.hW; have := K.hwg; omega
  intro t
  induction t with
  | zero => intro pc c mg mg' cf Zs _ hex; simp [oexecC] at hex
  | succ t ih =>
    intro pc c mg mg' cf Zs h hex
    have hb := body_run K cfr ωg off hω hops hcf hwin (c := c) h Zs (Agr.refl _)
    have hneg : ((Zs.emb K.wh).v RUN).toInt < 0 := by
      show (iv K.wh (Zs.v RUN)).toInt < 0
      rw [h.hrun, toInt_run hw2 _ (Or.inl rfl)]; norm_num
    obtain ⟨t1, A1, c1, E1, ⟨Z1, rfl, Zs1, hP, hA⟩, ht1⟩ := hb
    simp only [oexecC] at hex
    unfold StepPost at hP
    rcases hs : ostep K.Ng K.fg ωg Pg pc c mg with _ | ⟨pc', c2, mg2⟩
    · rw [hs] at hex hP
      obtain ⟨rfl, rfl⟩ : mg = mg' ∧ c = cf := by simpa using hex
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
      obtain ⟨t2, A2, c3, E2, hp2, ht2⟩ := ih pc' c2 mg2 mg' cf Z1 (h1.agr hA) hex
      refine ⟨t1 + 5 + t2, A2, c3, HExec.loopT _ _ _ _ _ _ _ _ _ _ hneg E1 E2, hp2, ?_⟩
      have : (t + 1) * (Kc K + 205) + 5 = (Kc K + 205) + (t * (Kc K + 205) + 5) := by ring
      omega

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def wcEntry (L p : ℕ) (I : OInstr) : HS :=
  .seq (.setc IX p) (.seq (.setc T1 (encF L I 0)) (.seq (.aset (CA 0) IX T1)
  (.seq (.setc T1 (encF L I 1)) (.seq (.aset (CA 1) IX T1)
  (.seq (.setc T1 (encF L I 2)) (.seq (.aset (CA 2) IX T1)
  (.seq (.setc T1 (encF L I 3)) (.aset (CA 3) IX T1))))))))

def wcode (L : ℕ) : ℕ → List OInstr → HS
  | _, [] => .skip
  | p, I :: r => .seq (wcEntry L p I) (wcode L (p + 1) r)

theorem wcEntry_low (L p : ℕ) (I : OInstr) : Low (wcEntry L p I) := by
  simp only [wcEntry, Low]; decide

theorem wcEntry_facts (L p : ℕ) (I : OInstr) (Zs : ZS) :
    (zsl (wcEntry L p I) Zs).e = Zs.e ∧
    (∀ y : Fin NV, y ≠ T1 → y ≠ IX → (zsl (wcEntry L p I) Zs).v y = Zs.v y) ∧
    (∀ t : Fin NA, (t : ℕ) < 28 → (zsl (wcEntry L p I) Zs).a t = Zs.a t) ∧
    ∀ f q, (zsl (wcEntry L p I) Zs).a (CA f) q = if q = p then encF L I f else Zs.a (CA f) q := by
  refine ⟨by simp [wcEntry, zsl], fun y h1 h2 => by simp [wcEntry, zsl, h1, h2],
    fun t ht => ?_, fun f q => ?_⟩
  · have hne : ∀ f, t ≠ CA f := fun f e => by
      rw [e] at ht; simp [CA] at ht
    funext l
    simp [wcEntry, zsl, hne]
  · fin_cases f <;> simp +decide [wcEntry, zsl]

theorem wcEntry_zok {w : ℕ} (L p : ℕ) (I : OInstr) (Zs : ZS) (h1 : (p : ℤ) < 2 ^ (w - 1))
    (h2 : Win w p) : zok w (wcEntry L p I) Zs := by
  simp +decide [wcEntry, zok, zsl, h1, h2]

theorem wcode_run {E : Env} {w : ℕ} (L : ℕ) (hwin : Win w L) :
    ∀ (r : List OInstr) (p : ℕ) (Zs : ZS) (c : ℕ), p + r.length ≤ L →
      ARun E w (wcode L p r) Zs c (zcost (wcode L p r)) (fun Zs' c' => c' = c ∧
        Zs'.e = Zs.e ∧ (∀ y : Fin NV, y ≠ T1 → y ≠ IX → Zs'.v y = Zs.v y) ∧
        (∀ t : Fin NA, (t : ℕ) < 28 → Zs'.a t = Zs.a t) ∧
        ∀ f q, Zs'.a (CA f) q = if p ≤ q ∧ q < p + r.length then
          encF L (r.getD (q - p) (.base .halt)) f else Zs.a (CA f) q) := by
  have hH := Win_bnd hwin
  intro r
  induction r with
  | nil =>
    intro p Zs c _
    exact ARun.done ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun f q => by
      rw [if_neg (by simp)]⟩
  | cons I r ih =>
    intro p Zs c hlen
    simp only [List.length_cons] at hlen
    simp only [wcode, zcost]
    have hp : (p : ℤ) < (2:ℤ) ^ (w - 1) := by omega
    have hwp : Win w p := Win.mono hwin (by omega)
    refine ARun.seq' (ARun.sl (wcEntry_low L p I) (wcEntry_zok L p I Zs hp hwp)
      (Q := fun Z c' => Z = zsl (wcEntry L p I) Zs ∧ c' = c) ⟨rfl, rfl⟩) ?_ le_rfl
    rintro _ _ ⟨rfl, rfl⟩
    obtain ⟨fe, fv, fa, fca⟩ := wcEntry_facts L p I Zs
    refine (ih (p + 1) _ _ (by omega)).mono le_rfl ?_
    rintro Zs' c' ⟨hc, he, hv, ha, hca⟩
    refine ⟨hc, by rw [he, fe], fun y h1 h2 => by rw [hv y h1 h2, fv y h1 h2],
      fun t ht => by rw [ha t ht, fa t ht], fun f q => ?_⟩
    rw [hca f q, fca f q]
    simp only [List.length_cons]
    by_cases hq : q = p
    · subst hq; simp
    · rw [if_neg hq]
      by_cases hr : p + 1 ≤ q ∧ q < p + 1 + r.length
      · rw [if_pos hr, if_pos (by omega)]
        obtain ⟨d, rfl⟩ : ∃ d, q = p + 1 + d := ⟨q - (p + 1), by omega⟩
        rw [show p + 1 + d - p = d + 1 by omega, show p + 1 + d - (p + 1) = d by omega]
        simp
      · rw [if_neg hr, if_neg (by omega)]

def setupRest (wg L : ℕ) : HS :=
  .seq (.setc ONE 1) (.seq (.setc LEN L) (.seq (.setc MV (2 ^ wg))
    (.seq (.setc MH (2 ^ (wg - 1))) (.seq (.setc PC 0) (.setc RUN (-1))))))

def setup (wg : ℕ) (Pg : List OInstr) : HS := .seq (wcode Pg.length 0 Pg) (setupRest wg Pg.length)

def interp (K : ICtx) (cfr : Bool) (Pg : List OInstr) : HS :=
  .seq (setup K.wg Pg) (interpLoop K cfr)

theorem setup_run (K : ICtx) (Pg : List OInstr) (hwin : Win K.wh Pg.length) {Zs : ZS}
    {mg : ℤ → BitVec K.wg} (hJ : K.J Zs)
    (hG : ∀ z, InGr K.wg z → Zs.e (K.τ z) = ((mg z).toNat : ℤ)) {c : ℕ} :
    ARun K.E K.wh (setup K.wg Pg) Zs c (zcost (setup K.wg Pg))
      (fun Zs' c' => IState K Pg Zs' 0 mg (-1) ∧ c' = c) := by
  unfold setup
  simp only [zcost]
  refine ARun.seq' (wcode_run Pg.length hwin Pg 0 Zs c (by omega)) ?_ le_rfl
  rintro Zs1 c1 ⟨rfl, he, hv, ha, hca⟩
  refine ARun.sl (s := setupRest K.wg Pg.length) (by simp only [setupRest, Low]; trivial)
    (by simp only [setupRest, zok]; trivial) ⟨?_, rfl⟩
  have hJ1 : K.J (zsl (setupRest K.wg Pg.length) Zs1) := by
    refine K.jframe Zs _ hJ (fun y hy => ?_) (fun t ht => ?_) (fun n _ => ?_)
    · have h1 : y ≠ T1 := by rintro rfl; exact absurd hy (by decide)
      have h2 : y ≠ IX := by rintro rfl; exact absurd hy (by decide)
      have hs : ∀ x : Fin NV, 40 ≤ (x : ℕ) → y ≠ x := fun x hx e => by subst e; omega
      simp only [setupRest, zsl, ZS.setv_v]
      rw [if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)),
        if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide))]
      exact hv y h1 h2
    · simp only [setupRest, zsl, ZS.setv_a]; exact ha t ht
    · simp only [setupRest, zsl, ZS.setv_e]; rw [he]
  constructor
  · simp +decide [setupRest, zsl]
  · simp +decide [setupRest, zsl]
  · simp +decide [setupRest, zsl]
  · simp +decide [setupRest, zsl]
  · simp +decide [setupRest, zsl]
  · simp +decide [setupRest, zsl]
  · intro p hp f
    simp only [setupRest, zsl, ZS.setv_a]
    rw [hca f p, if_pos ⟨by omega, by omega⟩]; simp
  · intro z hz
    simp only [setupRest, zsl, ZS.setv_e]; rw [he]; exact hG z hz
  · exact hJ1

theorem interp_run (K : ICtx) (cfr : Bool) (Pg : List OInstr) (ωg : Coins) (off : ℕ)
    (hω : ∀ n, ωg n = K.E.ω (off + n)) (hops : ∀ I ∈ Pg, OpsOK K.wg I)
    (hcf : cfr = true → OCoinFree Pg) (hwin : Win K.wh Pg.length) {t c : ℕ} {mg mg' : ℤ → BitVec K.wg}
    (hrun : oexec K.Ng K.fg Pg ωg t 0 c mg = some mg') {Zs : ZS} (hJ : K.J Zs)
    (hG : ∀ z, InGr K.wg z → Zs.e (K.τ z) = ((mg z).toNat : ℤ)) :
    ∃ cf, oexecC K.Ng K.fg ωg Pg t 0 c mg = some (mg', cf) ∧
      ZRC K.E K.wh (interp K cfr Pg) Zs (off + c)
        (zcost (setup K.wg Pg) + (t * (3 * K.cT + K.cE + 245) + 5))
        (fun Z' c' => c' = off + cf ∧
          (∀ z, InGr K.wg z → Z'.e (K.τ z) = ((mg' z).toNat : ℤ)) ∧ K.J Z') := by
  obtain ⟨cf, hcx⟩ := oexecC_of_oexec K.Ng K.fg ωg Pg t 0 c mg mg' hrun
  refine ⟨cf, hcx, ?_⟩
  have hk : Kc K + 205 = 3 * K.cT + K.cE + 245 := by unfold Kc; omega
  rw [← hk]
  refine ZRC.seq (setup_run K Pg hwin hJ hG (c := off + c) Zs (Agr.refl _)) ?_
  rintro Z1 c1 ⟨Zs1, ⟨h1, rfl⟩, hA⟩
  refine (loop_run K cfr Pg ωg off hω hops hcf hwin t 0 c mg mg' cf Z1 (h1.agr hA) hcx).mono le_rfl ?_
  rintro Z' c' ⟨pcf, hI, rfl⟩
  exact ⟨rfl, hI.hG, hI.hJ⟩

theorem interp_runs (K : ICtx) (cfr : Bool) (Pg : List OInstr) (ωg : Coins) (off : ℕ)
    (hω : ∀ n, ωg n = K.E.ω (off + n)) (hops : ∀ I ∈ Pg, OpsOK K.wg I)
    (hcf : cfr = true → OCoinFree Pg) (hwin : Win K.wh Pg.length) {t c : ℕ} {mg mg' : ℤ → BitVec K.wg}
    (hrun : oexec K.Ng K.fg Pg ωg t 0 c mg = some mg') {A : St K.wh} (hJ : K.J (ZS.ofSt A))
    (hG : ∀ z, InGr K.wg z → (A.e (K.τ z)).toInt = ((mg z).toNat : ℤ)) :
    ∃ cf, oexecC K.Ng K.fg ωg Pg t 0 c mg = some (mg', cf) ∧
      Runs K.E (interp K cfr Pg) A (off + c)
        (zcost (setup K.wg Pg) + (t * (3 * K.cT + K.cE + 245) + 5))
        (fun A' c' => c' = off + cf ∧
          (∀ z, InGr K.wg z → (A'.e (K.τ z)).toInt = ((mg' z).toNat : ℤ)) ∧
          ∃ Z', A' = Z'.emb K.wh ∧ K.J Z') := by
  obtain ⟨cf, hcx, H⟩ := interp_run K cfr Pg ωg off hω hops hcf hwin hrun (Zs := ZS.ofSt A) hJ hG
  refine ⟨cf, hcx, ?_⟩
  have H' := H
  unfold ZRC at H'
  rw [ZS.ofSt_emb] at H'
  refine H'.mono le_rfl ?_
  rintro A' c' ⟨Z', rfl, hc, hG', hJ'⟩
  refine ⟨hc, fun z hz => ?_, Z', rfl, hJ'⟩
  show (iv K.wh (Z'.e (K.τ z))).toInt = _
  rw [hG' z hz]
  have hb := bv_lt (mg' z); have hH := MH_bnd K
  exact toInt_iv_nat (by positivity) (by linarith)

theorem wcode_free (L : ℕ) : ∀ (r : List OInstr) (p : ℕ),
    (wcode L p r).CoinFree ∧ (wcode L p r).EvalFree := by
  intro r
  induction r with
  | nil => intro p; simp [wcode, HS.CoinFree, HS.EvalFree]
  | cons I r ih =>
    intro p
    obtain ⟨h1, h2⟩ := ih (p + 1)
    simp only [wcode, wcEntry, HS.CoinFree, HS.EvalFree]
    exact ⟨⟨by simp, h1⟩, ⟨by simp, h2⟩⟩

theorem setup_free (wg : ℕ) (Pg : List OInstr) :
    (setup wg Pg).CoinFree ∧ (setup wg Pg).EvalFree := by
  obtain ⟨h1, h2⟩ := wcode_free Pg.length Pg 0
  simp only [setup, setupRest, HS.CoinFree, HS.EvalFree]
  exact ⟨⟨h1, by simp⟩, ⟨h2, by simp⟩⟩

theorem interp_coinFree (K : ICtx) (Pg : List OInstr) (htr : K.trB.CoinFree)
    (hev : K.evB.CoinFree) : (interp K true Pg).CoinFree := by
  have hw := (setup_free K.wg Pg).1
  simp [interp, interpLoop, body, icases, cCoinB, chain, fetch, cHalt, cOne, cAr, opAdd, opSub,
    opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cEval, rd, wr, evc, sgn, adv, HS.CoinFree,
    htr, hev, hw]

theorem interp_evalFree (K : ICtx) (cfr : Bool) (Pg : List OInstr) (htr : K.trB.EvalFree)
    (hev : K.evB.EvalFree) : (interp K cfr Pg).EvalFree := by
  have hw := (setup_free K.wg Pg).2
  cases cfr <;>
  simp [interp, interpLoop, body, icases, cCoinB, chain, fetch, cHalt, cOne, cAr, opAdd, opSub,
    opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cCoin, cEval, rd, wr, evc, sgn, adv,
    HS.EvalFree, htr, hev, hw]

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def HiW : HS → Prop
  | .skip => True
  | .setc x _ => 56 ≤ (x : ℕ)
  | .mov x _ => 56 ≤ (x : ℕ)
  | .add x _ _ => 56 ≤ (x : ℕ)
  | .sub x _ _ => 56 ≤ (x : ℕ)
  | .mul x _ _ => 56 ≤ (x : ℕ)
  | .udiv x _ _ => 56 ≤ (x : ℕ)
  | .umod x _ _ => 56 ≤ (x : ℕ)
  | .aget x _ _ => 56 ≤ (x : ℕ)
  | .eget x _ => 56 ≤ (x : ℕ)
  | .seq a b => HiW a ∧ HiW b
  | .ite _ a b => HiW a ∧ HiW b
  | _ => False

theorem zsl_agr_hi (s : HS) : HiW s → ∀ Z, Agr Z (zsl s Z) := by
  induction s with
  | skip => intro _ Z; exact Agr.refl Z
  | setc x k => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | mov x y => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | add x y z => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | sub x y z => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | mul x y z => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | udiv x y z => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | umod x y z => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | aget x t i => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | aset => intro h; exact h.elim
  | eget x p => intro h Z; exact (Agr.refl Z).setv_hi x h _
  | eset => intro h; exact h.elim
  | coin => intro h; exact h.elim
  | orc => intro h; exact h.elim
  | loop => intro h; exact h.elim
  | seq a b iha ihb => intro h Z; exact (iha h.1 Z).trans (ihb h.2 _)
  | ite x a b iha ihb =>
    intro h Z; simp only [zsl]; split_ifs
    · exact iha h.1 Z
    · exact ihb h.2 Z

def zig (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

def τPW (X0 S0 LN Y0 B0 U : ℕ) (z : ℤ) : ℕ :=
  if z = 0 then X0 else if 1 ≤ z ∧ z ≤ LN then S0 + z.toNat - 1
  else if z = LN + 1 then Y0 else B0 + U * zig z

def S60 : Fin NV := 60
def S61 : Fin NV := 61
def S62 : Fin NV := 62

def trPW (px ps pl py pb pu : Fin NV) : HS :=
  .ite TIN
    (.seq (.setc S62 0) (.seq (.sub S60 S62 TIN) (.seq (.add S60 S60 S60) (.seq (.setc S62 1)
      (.seq (.sub S60 S60 S62) (.seq (.mul TOUT pu S60) (.add TOUT TOUT pb)))))))
    (.seq (.setc S62 1) (.seq (.sub S60 TIN S62) (.ite S60 (.mov TOUT px)
      (.seq (.sub S61 pl TIN) (.ite S61
        (.seq (.add S61 S61 S62) (.ite S61
          (.seq (.add S60 TIN TIN) (.seq (.mul TOUT pu S60) (.add TOUT TOUT pb)))
          (.mov TOUT py)))
        (.add TOUT ps S60))))))

theorem trPW_hi (px ps pl py pb pu : Fin NV) : HiW (trPW px ps pl py pb pu) := by
  simp only [trPW, HiW]; decide

theorem trPW_cost (px ps pl py pb pu : Fin NV) : zcost (trPW px ps pl py pb pu) ≤ 40 := by
  simp only [trPW, zcost, cC_0, cC_1]; decide

section τ
variable {X0 S0 LN Y0 B0 U : ℕ}

theorem τPW_neg {z : ℤ} (h : z < 0) :
    (τPW X0 S0 LN Y0 B0 U z : ℤ) = B0 + U * (-2 * z - 1) := by
  have hz : (zig z : ℤ) = -2 * z - 1 := by unfold zig; rw [if_neg (by omega)]; omega
  unfold τPW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; rw [hz]

theorem τPW_big {z : ℤ} (h : (LN : ℤ) + 1 < z) :
    (τPW X0 S0 LN Y0 B0 U z : ℤ) = B0 + U * (2 * z) := by
  have hz : (zig z : ℤ) = 2 * z := by unfold zig; rw [if_pos (by omega)]; omega
  unfold τPW; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; push_cast; rw [hz]

theorem τPW_zero {z : ℤ} (h : z = 0) : (τPW X0 S0 LN Y0 B0 U z : ℤ) = X0 := by
  unfold τPW; rw [if_pos h]

theorem τPW_top {z : ℤ} (h : z = LN + 1) : (τPW X0 S0 LN Y0 B0 U z : ℤ) = Y0 := by
  unfold τPW; rw [if_neg (by omega), if_neg (by omega), if_pos h]

theorem τPW_mid {z : ℤ} (h1 : 1 ≤ z) (h2 : z ≤ LN) :
    (τPW X0 S0 LN Y0 B0 U z : ℤ) = S0 + (z - 1) := by
  unfold τPW; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]; omega

theorem τPW_injective (h1 : X0 < S0) (h2 : S0 + LN ≤ Y0) (h3 : Y0 < B0) (hU : 1 ≤ U) :
    Function.Injective (τPW X0 S0 LN Y0 B0 U) := by
  have zig_inj : ∀ a b : ℤ, zig a = zig b → a = b := by
    intro a b h; unfold zig at h; split_ifs at h <;> omega
  have key : ∀ z, (z = 0 ∧ τPW X0 S0 LN Y0 B0 U z = X0) ∨
      (1 ≤ z ∧ z ≤ LN ∧ (τPW X0 S0 LN Y0 B0 U z : ℤ) = S0 + z - 1) ∨
      (z = LN + 1 ∧ τPW X0 S0 LN Y0 B0 U z = Y0) ∨
      τPW X0 S0 LN Y0 B0 U z = B0 + U * zig z := by
    intro z; unfold τPW
    by_cases h0 : z = 0
    · exact Or.inl ⟨h0, by rw [if_pos h0]⟩
    by_cases hm : 1 ≤ z ∧ z ≤ LN
    · refine Or.inr (Or.inl ⟨hm.1, hm.2, ?_⟩); rw [if_neg h0, if_pos hm]; omega
    by_cases ht : z = LN + 1
    · exact Or.inr (Or.inr (Or.inl ⟨ht, by rw [if_neg h0, if_neg hm, if_pos ht]⟩))
    · exact Or.inr (Or.inr (Or.inr (by rw [if_neg h0, if_neg hm, if_neg ht])))
  intro a b h
  rcases key a with ⟨ha, ea⟩ | ⟨ha1, ha2, ea⟩ | ⟨ha, ea⟩ | ea <;>
  rcases key b with ⟨hb, eb⟩ | ⟨hb1, hb2, eb⟩ | ⟨hb, eb⟩ | eb <;>
  first
  | omega
  | exact zig_inj a b (Nat.eq_of_mul_eq_mul_left (show 0 < U by omega)
      (show U * zig a = U * zig b by omega))

theorem τPW_le {wg : ℕ} (hwg : 1 ≤ wg) (hX : X0 ≤ Y0) (hS : S0 + LN ≤ Y0) (hY : Y0 ≤ B0)
    {z : ℤ} (hz : InGr wg z) : τPW X0 S0 LN Y0 B0 U z ≤ B0 + U * 2 ^ wg := by
  obtain ⟨h1, h2⟩ := hz
  have e : ((2 ^ wg : ℕ) : ℤ) = 2 * 2 ^ (wg - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  have hzig : zig z ≤ 2 ^ wg := by
    unfold zig; split_ifs <;> omega
  unfold τPW
  split_ifs
  · omega
  · omega
  · omega
  · have := Nat.mul_le_mul_left U hzig; omega

end τ

theorem trPW_spec {E : Env} {wh wg : ℕ} (hW : 2 * wg + 2 ≤ wh) (hwg : 1 ≤ wg)
    {px ps pl py pb pu : Fin NV}
    (hp : (px : ℕ) < 56 ∧ (ps : ℕ) < 56 ∧ (pl : ℕ) < 56 ∧ (py : ℕ) < 56 ∧ (pb : ℕ) < 56 ∧
      (pu : ℕ) < 56)
    {X0 S0 LN Y0 B0 U : ℕ} (hLN : (LN : ℤ) < 2 ^ (wg - 1)) (Z : ZS) (z : ℤ)
    (hx : Z.v px = X0) (hs : Z.v ps = S0) (hl : Z.v pl = LN) (hy : Z.v py = Y0)
    (hb : Z.v pb = B0) (hu : Z.v pu = U) (hz : InGr wg z) (hin : Z.v TIN = z) :
    ZRuns E wh (trPW px ps pl py pb pu) Z 40
      (fun Z' => Z'.v TOUT = (τPW X0 S0 LN Y0 B0 U z : ℤ) ∧ Agr Z Z') := by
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
  have hp1 : (2:ℤ) ^ (wg - 1) ≤ 2 ^ (wh - 1) - 2 ^ (wg - 1) - 2 := by
    have : (2:ℤ) ^ (wg - 1) * 8 ≤ 2 ^ (wh - 1) := by
      calc (2:ℤ) ^ (wg - 1) * 8 = 2 ^ (wg - 1 + 3) := by ring
        _ ≤ 2 ^ (wh - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (1:ℤ) ≤ 2 ^ (wg - 1) := one_le_pow₀ (by norm_num)
    linarith
  have hw0 : 0 < wh := by omega
  have hr : ∀ x : ℤ, -(2 ^ (wh - 1) : ℤ) ≤ x → x < 2 ^ (wh - 1) → (iv wh x).toInt = x :=
    fun x h1 h2 => toInt_iv' hw0 h1 h2
  have hLN0 : (0:ℤ) ≤ LN := by positivity
  refine (zsl_runs _ Z ?_ ⟨?_, zsl_agr_hi _ (trPW_hi px ps pl py pb pu) Z⟩).mono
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

def evOrc : HS := .seq (.orc EOUT EIN) (.umod EOUT EOUT MV)

theorem evOrc_free : evOrc.CoinFree := by simp [evOrc, HS.CoinFree]

theorem evOrc_spec {E : Env} {wh wg : ℕ} (hW : 2 * wg + 2 ≤ wh) (hwg : 1 ≤ wg)
    (hf : ∀ x < E.N, (E.f x : ℤ) < 2 ^ (wh - 1)) (τ : ℤ → ℕ) (J : ZS → Prop)
    (hJ : ∀ Z u, J Z → J (Z.setv EOUT u)) :
    ∀ Z x, J Z → InGr wg x → Z.v EIN = x → Z.v MV = 2 ^ wg →
      ZRuns E wh evOrc Z 2 (fun Z' => Z'.v EOUT = ((evalV E.N E.f x % 2 ^ wg : ℕ) : ℤ) ∧
        (∀ y : Fin NV, 40 ≤ (y : ℕ) → (y : ℕ) < 56 → y ≠ EOUT → Z'.v y = Z.v y) ∧
        (∀ t : Fin NA, 28 ≤ (t : ℕ) → Z'.a t = Z.a t) ∧
        (∀ z, InGr wg z → Z'.e (τ z) = Z.e (τ z)) ∧ J Z') := by
  intro Z x hJZ hx hin hM c
  obtain ⟨hx1, hx2⟩ := hx
  have hp1 : 2 * (2:ℤ) ^ wg ≤ 2 ^ (wh - 1) := by
    calc 2 * (2:ℤ) ^ wg = 2 ^ (wg + 1) := by ring
      _ ≤ 2 ^ (wh - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hp2 : (2:ℤ) ^ (wg - 1) ≤ 2 ^ wg := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hM2 : (2:ℤ) ≤ 2 ^ wg := by
    calc (2:ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ wg := pow_le_pow_right₀ (by norm_num) hwg
  have hxr : (iv wh x).toInt = x := toInt_iv' (by omega) (by linarith) (by linarith)
  set V := evalV E.N E.f x with hV
  have hV0 : (0:ℤ) ≤ V := by positivity
  have hV1 : (V : ℤ) < 2 ^ (wh - 1) := by
    rw [hV]; unfold evalV; split_ifs with h
    · exact hf _ (by omega)
    · push_cast; positivity
  set Z1 := Z.setv EOUT V with hZ1
  have E1 : HExec E (.orc EOUT EIN) (Z.emb wh) c 1 (Z1.emb wh) c := by
    have := HExec.orc (E := E) EOUT EIN (Z.emb wh) c
    convert this using 1
    rw [hZ1, ZS.emb_setv]; congr 1
    show iv wh (V : ℤ) = oval E (iv wh (Z.v EIN))
    rw [hin]; unfold oval; rw [hxr]
    show BitVec.ofInt wh (V : ℤ) = _
    rw [BitVec.ofInt_natCast, hV]; rfl
  have hz : zok wh (.umod EOUT EOUT MV) Z1 := by
    simp +decide only [zok, hZ1, ZS.setv_v, if_true, if_false, hM]
    exact ⟨hV0, hV1, by positivity, by linarith⟩
  obtain ⟨t2, ht2, E2⟩ := zsl_exec (E := E) (.umod EOUT EOUT MV) Z1 hz c
  refine ⟨1 + t2, _, c, HExec.seq _ _ _ _ _ _ _ _ _ _ E1 E2, ⟨rfl, _, rfl, ?_⟩,
    by simp [zcost] at ht2; omega⟩
  refine ⟨?_, fun y _ _ hy => ?_, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  · simp +decide only [zsl, hZ1, ZS.setv_v, if_true, if_false, hM]; push_cast; rfl
  · simp only [zsl, hZ1, ZS.setv_v, if_neg hy]
  · simp only [zsl, hZ1]
    exact hJ _ _ (hJ _ _ hJZ)

theorem cC_le_pow (k : ℤ) (m : ℕ) (h : k.natAbs < 2 ^ m) : cC k ≤ 2 * m + 7 := by
  have := cC_le k
  rcases Nat.eq_zero_or_pos k.natAbs with h0 | h0
  · rw [h0] at this; simp at this; omega
  · have : Nat.log 2 k.natAbs < m := Nat.log_lt_of_lt_pow (by omega) h
    omega

theorem encF_bnd (wg L : ℕ) (I : OInstr) (hI : OpsOK wg I) (f : Fin 4) :
    (encF L I f).natAbs < 2 ^ (wg + L + 4) := by
  have hB1 : 16 ≤ 2 ^ (wg + L + 4) := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (wg + L + 4) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB2 : 2 ^ (wg - 1) < 2 ^ (wg + L + 4) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hB3 : L < 2 ^ (wg + L + 4) :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hg : ∀ z, InGr wg z → z.natAbs < 2 ^ (wg + L + 4) := by
    intro z ⟨h1, h2⟩
    have : ((2 ^ (wg - 1) : ℕ) : ℤ) = 2 ^ (wg - 1) := by push_cast; rfl
    omega
  rcases I with I | ⟨i, j⟩
  · cases I with
    | halt => fin_cases f <;> simp [encF] <;> omega
    | one i => have := hg i hI; fin_cases f <;> simp [encF] <;> omega
    | add i j k =>
      obtain ⟨a, b, c⟩ := hI; have := hg i a; have := hg j b; have := hg k c
      fin_cases f <;> simp [encF] <;> omega
    | sub i j k =>
      obtain ⟨a, b, c⟩ := hI; have := hg i a; have := hg j b; have := hg k c
      fin_cases f <;> simp [encF] <;> omega
    | mul i j k =>
      obtain ⟨a, b, c⟩ := hI; have := hg i a; have := hg j b; have := hg k c
      fin_cases f <;> simp [encF] <;> omega
    | udiv i j k =>
      obtain ⟨a, b, c⟩ := hI; have := hg i a; have := hg j b; have := hg k c
      fin_cases f <;> simp [encF] <;> omega
    | umod i j k =>
      obtain ⟨a, b, c⟩ := hI; have := hg i a; have := hg j b; have := hg k c
      fin_cases f <;> simp [encF] <;> omega
    | load i j =>
      obtain ⟨a, b⟩ := hI; have := hg i a; have := hg j b
      fin_cases f <;> simp [encF] <;> omega
    | store i j =>
      obtain ⟨a, b⟩ := hI; have := hg i a; have := hg j b
      fin_cases f <;> simp [encF] <;> omega
    | bltz i l => have := hg i hI; fin_cases f <;> simp [encF] <;> omega
    | coin i j =>
      obtain ⟨a, b⟩ := hI; have := hg i a; have := hg j b
      fin_cases f <;> simp [encF] <;> omega
  · obtain ⟨a, b⟩ := hI; have := hg i a; have := hg j b
    fin_cases f <;> simp [encF] <;> omega

theorem wcode_cost (wg L : ℕ) : ∀ (r : List OInstr) (p : ℕ), (∀ I ∈ r, OpsOK wg I) →
    p + r.length ≤ L → zcost (wcode L p r) ≤ r.length * (10 * (wg + L) + 200) := by
  intro r
  induction r with
  | nil => intro p _ _; simp [wcode, zcost]
  | cons I r ih =>
    intro p hops hlen
    simp only [List.length_cons] at hlen
    have h1 := ih (p + 1) (fun J hJ => hops J (List.mem_cons_of_mem _ hJ)) (by omega)
    have hI := hops I List.mem_cons_self
    have hp : (p : ℤ).natAbs < 2 ^ (wg + L + 4) := by
      have : L < 2 ^ (wg + L + 4) :=
        lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp; omega
    have c0 := cC_le_pow _ _ hp
    have e0 := cC_le_pow _ _ (encF_bnd wg L I hI 0)
    have e1 := cC_le_pow _ _ (encF_bnd wg L I hI 1)
    have e2 := cC_le_pow _ _ (encF_bnd wg L I hI 2)
    have e3 := cC_le_pow _ _ (encF_bnd wg L I hI 3)
    have a0 := cA_le (CA 0); have a1 := cA_le (CA 1); have a2 := cA_le (CA 2)
    have a3 := cA_le (CA 3)
    simp only [wcode, wcEntry, zcost, List.length_cons]
    nlinarith

theorem setup_cost (wg : ℕ) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK wg I) :
    zcost (setup wg Pg) ≤ (Pg.length + 1) * (10 * (wg + Pg.length) + 200) := by
  have h1 := wcode_cost wg Pg.length Pg 0 hops (by omega)
  have hL : ((Pg.length : ℤ)).natAbs < 2 ^ (wg + Pg.length + 4) := by
    have : Pg.length < 2 ^ (wg + Pg.length + 4) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    simpa using this
  have hM : ((2:ℤ) ^ wg).natAbs < 2 ^ (wg + 1) := by
    rw [Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hMh : ((2:ℤ) ^ (wg - 1)).natAbs < 2 ^ (wg + 1) := by
    rw [Int.natAbs_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  have c1 := cC_le_pow _ _ hL
  have c2 := cC_le_pow _ _ hM
  have c3 := cC_le_pow _ _ hMh
  simp only [setup, setupRest, zcost, cC_1, cC_0, cC_m1]
  nlinarith

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive

def WGV : Fin NV := 39

def setupRestV (L : ℕ) : HS :=
  .seq (.setc MV 1) (.seq (forLoop IX WGV D ONE (.add MV MV MV))
    (.seq (.setc T1 2) (.seq (.udiv MH MV T1) (.seq (.setc ONE 1) (.seq (.setc LEN L)
      (.seq (.setc PC 0) (.setc RUN (-1))))))))

def setupV (Pg : List OInstr) : HS := .seq (wcode Pg.length 0 Pg) (setupRestV Pg.length)

def interpP (B : Blk) (cfr : Bool) (Pg : List OInstr) : HS := .seq (setupV Pg) (interpLoop B cfr)

def setupVCost (wg : ℕ) (Pg : List OInstr) : ℕ :=
  zcost (wcode Pg.length 0 Pg) + 8 * wg + 60 + cC Pg.length

theorem ZRuns.toZRC {E : Env} {w : ℕ} {s : HS} {Z : ZS} {k : ℕ} {P : ZS → Prop}
    (h : ZRuns E w s Z k P) (c : ℕ) : ZRC E w s Z c k (fun Z' c' => P Z' ∧ c' = c) := by
  refine (h c).mono le_rfl ?_
  rintro A c' ⟨rfl, Z', rfl, hp⟩
  exact ⟨Z', rfl, hp, rfl⟩

theorem setupV_run (K : ICtx) (Pg : List OInstr) (hwin : Win K.wh Pg.length) {Zs : ZS}
    {mg : ℤ → BitVec K.wg} (hJ : K.J Zs)
    (hG : ∀ z, InGr K.wg z → Zs.e (K.τ z) = ((mg z).toNat : ℤ)) (hWG : Zs.v WGV = K.wg)
    {c : ℕ} :
    ZRC K.E K.wh (setupV Pg) Zs c (setupVCost K.wg Pg)
      (fun Z' c' => IState K Pg Z' 0 mg (-1) ∧ c' = c) := by
  have hH := MH_bnd K
  have hM2 := M_ge K
  have hwg := K.hwg
  have hwgl : (K.wg : ℤ) < 2 ^ (K.wh - 1) := by
    have : (K.wg : ℤ) < 2 ^ K.wg := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  set rest : HS := .seq (.setc T1 2) (.seq (.udiv MH MV T1) (.seq (.setc ONE 1)
    (.seq (.setc LEN Pg.length) (.seq (.setc PC 0) (.setc RUN (-1)))))) with hrest
  have hsr : setupRestV Pg.length = .seq (.setc MV 1) (.seq (forLoop IX WGV D ONE
      (.add MV MV MV)) rest) := rfl
  have hc2 : cC 2 ≤ 9 := by decide
  have hrc : zcost rest = cC 2 + 1 + cC 1 + cC Pg.length + cC 0 + cC (-1) := by
    simp only [hrest, zcost]; omega
  unfold setupV setupVCost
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
    (P := fun Z => IState K Pg Z 0 mg (-1)) ?_) c1).mono (le_refl _) (fun _ _ h => h)
  have hdiv : (2:ℤ) ^ K.wg / 2 = 2 ^ (K.wg - 1) := by
    rw [← mh2 K]; simp
  have hJ4 : K.J (zsl rest Z3) := by
    refine K.jframe Zs _ hJ (fun y hy => ?_) (fun t ht => ?_) (fun n _ => ?_)
    · have hs : ∀ x : Fin NV, 40 ≤ (x : ℕ) → y ≠ x := fun x hx e => by subst e; omega
      simp only [hrest, zsl, ZS.setv_v]
      rw [if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)),
        if_neg (hs _ (by decide)), if_neg (hs _ (by decide)), if_neg (hs _ (by decide)),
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
  · intro p hp f
    simp only [hrest, zsl, ZS.setv_a]
    rw [ha3, hZ2, ZS.setv_a, a1, hca f p, if_pos ⟨by omega, by omega⟩]; simp
  · intro z hz
    simp only [hrest, zsl, ZS.setv_e]; rw [he3, hZ2, ZS.setv_e, e1]; exact hG z hz
  · exact hJ4

theorem interpP_run (K : ICtx) (cfr : Bool) (Pg : List OInstr) (ωg : Coins) (off : ℕ)
    (hω : ∀ n, ωg n = K.E.ω (off + n)) (hops : ∀ I ∈ Pg, OpsOK K.wg I)
    (hcf : cfr = true → OCoinFree Pg) (hwin : Win K.wh Pg.length) {t c : ℕ}
    {mg mg' : ℤ → BitVec K.wg} (hrun : oexec K.Ng K.fg Pg ωg t 0 c mg = some mg') {Zs : ZS}
    (hJ : K.J Zs) (hG : ∀ z, InGr K.wg z → Zs.e (K.τ z) = ((mg z).toNat : ℤ))
    (hWG : Zs.v WGV = K.wg) :
    ∃ cf, oexecC K.Ng K.fg ωg Pg t 0 c mg = some (mg', cf) ∧
      ZRC K.E K.wh (interpP K cfr Pg) Zs (off + c)
        (setupVCost K.wg Pg + (t * (3 * K.cT + K.cE + 245) + 5))
        (fun Z' c' => c' = off + cf ∧
          (∀ z, InGr K.wg z → Z'.e (K.τ z) = ((mg' z).toNat : ℤ)) ∧ K.J Z') := by
  obtain ⟨cf, hcx⟩ := oexecC_of_oexec K.Ng K.fg ωg Pg t 0 c mg mg' hrun
  refine ⟨cf, hcx, ?_⟩
  have hk : Kc K + 205 = 3 * K.cT + K.cE + 245 := by unfold Kc; omega
  rw [← hk]
  refine ZRC.seq (setupV_run K Pg hwin hJ hG hWG (c := off + c)) ?_
  rintro Z1 c1 ⟨h1, rfl⟩
  refine (loop_run K cfr Pg ωg off hω hops hcf hwin t 0 c mg mg' cf Z1 h1 hcx).mono le_rfl ?_
  rintro Z' c' ⟨pcf, hI, rfl⟩
  exact ⟨rfl, hI.hG, hI.hJ⟩

theorem setupV_cost (wg : ℕ) (Pg : List OInstr) (hops : ∀ I ∈ Pg, OpsOK wg I) :
    setupVCost wg Pg ≤ (Pg.length + 1) * (10 * (wg + Pg.length) + 200) := by
  have h1 := wcode_cost wg Pg.length Pg 0 hops (by omega)
  have hL : ((Pg.length : ℤ)).natAbs < 2 ^ (wg + Pg.length + 4) := by
    have : Pg.length < 2 ^ (wg + Pg.length + 4) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
    simpa using this
  have c1 := cC_le_pow _ _ hL
  unfold setupVCost
  nlinarith

theorem interpP_coinFree (B : Blk) (Pg : List OInstr) (htr : B.trB.CoinFree)
    (hev : B.evB.CoinFree) : (interpP B true Pg).CoinFree := by
  have hw := (wcode_free Pg.length Pg 0).1
  simp [interpP, setupV, setupRestV, forLoop, interpLoop, body, icases, cCoinB, chain, fetch,
    cHalt, cOne, cAr, opAdd, opSub, opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cEval, rd, wr,
    evc, sgn, adv, HS.CoinFree, htr, hev, hw]

theorem interpP_evalFree (B : Blk) (cfr : Bool) (Pg : List OInstr) (htr : B.trB.EvalFree)
    (hev : B.evB.EvalFree) : (interpP B cfr Pg).EvalFree := by
  have hw := (wcode_free Pg.length Pg 0).2
  cases cfr <;>
  simp [interpP, setupV, setupRestV, forLoop, interpLoop, body, icases, cCoinB, chain, fetch,
    cHalt, cOne, cAr, opAdd, opSub, opMul, opUdiv, opUmod, cLoad, cStore, cBltz, cCoin, cEval,
    rd, wr, evc, sgn, adv, HS.EvalFree, htr, hev, hw]

def opsz : OInstr → ℕ
  | .base .halt => 0
  | .base (.one i) => i.natAbs
  | .base (.add i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.sub i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.mul i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.udiv i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.umod i j k) => i.natAbs + j.natAbs + k.natAbs
  | .base (.load i j) => i.natAbs + j.natAbs
  | .base (.store i j) => i.natAbs + j.natAbs
  | .base (.bltz i _) => i.natAbs
  | .base (.coin i j) => i.natAbs + j.natAbs
  | .eval i j => i.natAbs + j.natAbs

theorem InGr_of_natAbs {wg : ℕ} {z : ℤ} (h : z.natAbs < wg) : InGr wg z := by
  have h1 : wg - 1 < 2 ^ (wg - 1) := Nat.lt_two_pow_self
  have h2 : ((2 ^ (wg - 1) : ℕ) : ℤ) = 2 ^ (wg - 1) := by push_cast; rfl
  constructor <;> omega

theorem OpsOK_of_opsz {wg : ℕ} (I : OInstr) (h : opsz I < wg) : OpsOK wg I := by
  rcases I with I | ⟨i, j⟩
  · cases I <;> simp only [opsz] at h <;> simp only [OpsOK] <;>
      first
      | trivial
      | exact InGr_of_natAbs (by omega)
      | exact ⟨InGr_of_natAbs (by omega), InGr_of_natAbs (by omega)⟩
      | exact ⟨InGr_of_natAbs (by omega), InGr_of_natAbs (by omega), InGr_of_natAbs (by omega)⟩
  · simp only [opsz] at h
    exact ⟨InGr_of_natAbs (by omega), InGr_of_natAbs (by omega)⟩

theorem OpsOK_eventually (Pg : List OInstr) : ∃ w0, ∀ wg ≥ w0, ∀ I ∈ Pg, OpsOK wg I := by
  refine ⟨(Pg.map opsz).sum + 1, fun wg hwg I hI => OpsOK_of_opsz I ?_⟩
  have : opsz I ≤ (Pg.map opsz).sum := List.le_sum_of_mem (List.mem_map_of_mem hI)
  omega

end RS3_RR
end


