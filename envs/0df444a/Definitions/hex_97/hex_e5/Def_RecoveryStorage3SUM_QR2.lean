-- Prove2me | Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2
-- name    : RecoveryStorage3SUM_QR2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:54:52.050077+00:00
-- url     : https://prove2.me/theorems/97e58c93-cdb7-4bd1-a0e3-9ad51b7be3a3
-- title:
--   Interface of the query program of the rational-$\varepsilon$ structure
-- statement:
--   The interface used to verify the coin-free host query program of Algorithm 3 phase by phase. It fixes the static data (construction constants, polynomial bounds, the query multiplier $q$, the word-width multiplier and the Fiat–Naor query guest of Lemma 2.3 with its guarantee), the per-query context, the positions of the stored layout in query memory, the invariants after each phase (header parsed, run offsets scanned, membership tables of $C^\star=R+B$, $A'$ and $B'$ built, buckets $B_r$ of each run, residue counts $\mathrm{cong}_j$ computed by the FFT, per-target answers accumulated), the cost shape of each phase, and the total cost.
--
--   Each phase is specified by a separate theorem stating that some coin-free host code realizes it within a constant times its cost shape.
--
--   This version supersedes `RecoveryStorage3SUM_QR`. The value bitmaps of $C^\star$, $A'$ and $B'$ are required to hold exact $0/1$ values, so that the program can read them soundly at its word width. The query program of `fn_query` is also assumed to have at most $b_Q$ instructions.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_4b.hex_c9.Def_RecoveryStorage3SUM_VSpec
import Definitions.hex_bd.hex_37.Def_RecoveryStorage3SUM_W2C

/-!
# Interface of the query program of `Variant.query_ram`

Static data `QSt`, query context `QCtx`, stored layout positions, phase invariants (on integer
states `ZS`), cost shapes and the total cost. Phase codes are existential in the
`RecoveryStorage3SUM.QR` stubs.
-/

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR
open Classical

/-! ## Host variables and arrays -/

abbrev vN : Fin NV := 0
abbrev vW : Fin NV := 1
abbrev vQB : Fin NV := 2
abbrev vNA : Fin NV := 3
abbrev vNB : Fin NV := 4
abbrev vNC : Fin NV := 5
abbrev vJJ : Fin NV := 6
abbrev vKK : Fin NV := 7
abbrev vLL : Fin NV := 8
abbrev vTT : Fin NV := 9
abbrev vSS : Fin NV := 10
abbrev vMX : Fin NV := 11
abbrev vGB : Fin NV := 12
abbrev vUB : Fin NV := 13
abbrev vGK : Fin NV := 14
abbrev vVB : Fin NV := 15
abbrev vVF : Fin NV := 16
abbrev vJ : Fin NV := 17
abbrev vJcv : Fin NV := 18
abbrev vONE : Fin NV := 19
abbrev vI : Fin NV := 20
abbrev vIcv : Fin NV := 21
abbrev vONE2 : Fin NV := 22

abbrev aOFFP : Fin NA := 0
abbrev aOFFT : Fin NA := 1
abbrev aPR : Fin NA := 2
abbrev aANS : Fin NA := 3

/-- The integer state of a word state. -/
def zOf {w : ℕ} (A : St w) : ZS :=
  ⟨fun x => (A.v x).toInt, fun t k => (A.a t k).toInt, fun n => (A.e n).toInt⟩

/-! ## Guest programs and static data -/

/-- The FN query guest and the guest width multipliers. -/
structure GP where
  Qfn : List OInstr
  bQ : ℕ
  eQ : ℕ
  CQ : ℝ
  bF : ℕ

/-- `fn_query`'s guarantee for `Qfn` at width multiplier `bQ`. -/
def GP.Valid (D : ℕ) (G : GP) : Prop :=
  0 < G.CQ ∧ OCoinFree G.Qfn ∧
  ∀ (N T : ℕ) (f : ℕ → ℕ), 1 ≤ N → 1 ≤ T → T ≤ N → IsSelfMap N f →
    ∀ (dr : ℕ → ℕ), (∀ i, dr i < (params N T D f).P) →
    ∀ mP : ℤ → BitVec (wordWidth G.bQ N), StoredAs (storedList N T D f dr) mP →
    ∀ y < N, ∀ ω' : Coins, ∃ m,
      oexec N f G.Qfn ω' ⌈G.CQ * Real.log ((N : ℝ) + 2) ^ G.eQ * (T : ℝ)⌉₊ 0 0
          (queryMemory (wordWidth G.bQ N) mP [(y : ℤ)]) = some m ∧
        decodeAnswer m = fnQuery N T D f dr y

/-- Absolute size of the address operands of a guest instruction. -/
def opAbsQ : OInstr → ℕ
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
  | .base .halt => 0
  | .eval i j => i.natAbs + j.natAbs

/-- Every address operand of `P` has absolute value `< opBoundQ P`. -/
def opBoundQ (P : List OInstr) : ℕ := (P.map opAbsQ).sum + 1

/-- Extra FN guest width so that tables fit (`|ws|·wg < 2^wg`). -/
def bFit (D : ℕ) : ℕ := 64 * (D + 4)

/-- FFT guest (`mainHS`) width multiplier for `H′ = max H 2`, `κ′ = max κ 5`, plus operands. -/
def bFF (H kp : ℕ) : ℕ :=
  200 + 32 * (Nat.log 2 (max H 2) + 1) + 32 * max kp 5 + opBoundQ mainHS.prog

/-- Host width multiplier threshold. -/
def b0 (cfg : RecoveryStorage3SUM.Variant.Cfg) (G : GP) (H kp q : ℕ) : ℕ :=
  16 * (G.bQ + G.bF + kp + Nat.log 2 H + Nat.log 2 (q + 1) + cfg.cJ + cfg.cK + 8)

/-- Static data: the program may depend on these only. `kp` is the input exponent `κ`. -/
structure QSt where
  cfg : RecoveryStorage3SUM.Variant.Cfg
  H : ℕ
  kp : ℕ
  q : ℕ
  b : ℕ
  G : GP

/-- Standing assumptions on the static data. -/
def QSt.OK (S : QSt) : Prop :=
  0 < S.cfg.c ∧ 2 * S.cfg.a ≤ S.cfg.c ∧ 1 ≤ S.cfg.D ∧ S.G.Valid S.cfg.D ∧
    bFit S.cfg.D ≤ S.G.bQ ∧ opBoundQ S.G.Qfn ≤ S.G.bQ ∧ S.G.Qfn.length ≤ S.G.bQ ∧ bFF S.H S.kp ≤ S.G.bF ∧ b0 S.cfg S.G S.H S.kp S.q ≤ S.b

/-! ## The query context -/

/-- One query: the input, a well-formed stored object, its memory and a legal query. -/
structure QCtx where
  S : QSt
  n : ℕ
  as : List ℤ
  bs : List ℤ
  as' : List ℤ
  bs' : List ℤ
  cs : List ℤ
  st : RecoveryStorage3SUM.Variant.Stored as.toFinset (S.cfg.J as.length) (S.cfg.K as.length)
    (S.cfg.L as.length)
  mP : ℤ → BitVec (wordWidth S.b n)
  hleg : LegalInput S.H S.kp n as bs
  hwf : RecoveryStorage3SUM.Variant.WFStored S.cfg as bs st
  hsto : StoredAs (RecoveryStorage3SUM.Variant.storedWords S.cfg as bs st) mP
  hq : LegalQuery S.H S.kp S.q n as bs as' bs' cs

namespace QCtx

variable (X : QCtx)

abbrev cfg : RecoveryStorage3SUM.Variant.Cfg := X.S.cfg
abbrev H : ℕ := X.S.H
abbrev kp : ℕ := X.S.kp
abbrev b : ℕ := X.S.b
abbrev G : GP := X.S.G
abbrev w : ℕ := wordWidth X.S.b X.n
noncomputable def ws : List ℤ := RecoveryStorage3SUM.Variant.storedWords X.cfg X.as X.bs X.st
noncomputable def W : ℕ := X.ws.length
def qi : List ℤ := queryInput X.as' X.bs' X.cs
/-- The memory at the start of the query. -/
noncomputable def m0 : ℤ → BitVec X.w := queryMemory X.w X.mP X.qi
noncomputable def Z0 : ZS := zOf (St.init X.m0)
noncomputable def ans : ℤ → Bool :=
  RecoveryStorage3SUM.Variant.targetAns X.cfg X.as X.bs X.st X.as'.toFinset X.bs'.toFinset

abbrev JJ : ℕ := X.cfg.J X.as.length
abbrev KK : ℕ := X.cfg.K X.as.length
abbrev LL : ℕ := X.cfg.L X.as.length
abbrev TT : ℕ := X.cfg.T X.as.length
abbrev Rp : ℕ := X.cfg.Rp X.as.length

def lgn : ℕ := Nat.log 2 (X.n + 2) + 1
/-- Bound on `|a|, |b|, |c|` of all input values. -/
def Mx : ℕ := X.H * (X.n + 2) ^ X.kp
/-- First free host cell after the query words. -/
noncomputable def gb : ℕ := X.W + 4 + X.as'.length + X.bs'.length + X.cs.length
/-- Number of fresh-region ids (stride of the allocator). -/
def ub : ℕ := 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL)
/-- Cell `m` of fresh region `k`. -/
noncomputable def cell (k m : ℕ) : ℕ := X.gb + k + X.ub * m
/-- Region id of the buckets of run `j` (`+1`: its FFT image; then its `|cs|·K·L` FN calls). -/
def gRun (j : ℕ) : ℕ := 4 + j * (2 + X.cs.length * X.KK * X.LL)

end QCtx

/-- `0` brute, `1` fail, `2` ok: the first stored word. -/
def modeTag {A : Finset ℤ} {J K L : ℕ} : RecoveryStorage3SUM.Variant.Stored A J K L → ℤ
  | .brute => 0
  | .fail => 1
  | .ok _ _ _ => 2

/-! ## Pure data of an `ok` outcome -/

section okData

variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

noncomputable def Bsort : List ℤ := X.bs.toFinset.sort (· ≤ ·)
def prt (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : Finset ℤ := part ((runs j).2 k) i
noncomputable def tbl (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : List ℤ :=
  storedList (2 * (runs j).1) X.TT X.cfg.D (RecoveryStorage3SUM.Variant.gMap X.bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))

/-- Lengths of the stored part entries of run `j` in `(k, i)` order. -/
noncomputable def plens (j : Fin X.JJ) : List ℕ :=
  (List.finRange X.KK).flatMap fun k => (List.finRange X.LL).map fun i => 1 + (prt X runs j k i).card
noncomputable def tlens (j : Fin X.JJ) : List ℕ :=
  (List.finRange X.KK).flatMap fun k => (List.finRange X.LL).map fun i =>
    1 + (tbl X Rl runs dr j k i).length
noncomputable def runLen (j : Fin X.JJ) : ℕ := 1 + (plens X runs j).sum + (tlens X Rl runs dr j).sum
/-- Stored index (host cell − 1) of the prime of run `j`. -/
noncomputable def runStart (j : Fin X.JJ) : ℕ :=
  7 + X.bs.toFinset.card + Rl.length + (((List.finRange X.JJ).map (runLen X Rl runs dr)).take j).sum
/-- Stored index of the length word of part `(k,i)` of run `j`. -/
noncomputable def partStart (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : ℕ :=
  runStart X Rl runs dr j + 1 + ((plens X runs j).take (k * X.LL + i)).sum
/-- Stored index of the length word of FN table `(k,i)` of run `j`. -/
noncomputable def tabStart (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : ℕ :=
  runStart X Rl runs dr j + 1 + (plens X runs j).sum + ((tlens X Rl runs dr j).take (k * X.LL + i)).sum
/-- Flat index `(j K + k) L + i` of the offset arrays. -/
def flat (j : Fin X.JJ) (k : Fin X.KK) (i : Fin X.LL) : ℕ := ((j : ℕ) * X.KK + k) * X.LL + i

/-- Run `j` says yes for target `c`: `z_j(c) > 0` (Algorithm 3). -/
def zPos (j : Fin X.JJ) (c : ℤ) : Prop :=
  0 < zValue X.as'.toFinset X.bs'.toFinset (runs j).1
    (recoverOutput X.bs.toFinset Rl.toFinset (toRun (runs j))
      (RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j)
      X.LL (residue (runs j).1 c)) c

/-- Indices `t < n` of `B.sort` in residue class `ρ` mod `p`, increasing. -/
noncomputable def bucketIdx (p ρ : ℕ) : List ℕ :=
  (List.range X.bs.toFinset.card).filter fun t => residue p ((Bsort X).getD t 0) = ρ

/-- Linked list in memory `e`: `h = 0` ends, else `h - 1` is an index whose successor pointer sits
at `nx (h - 1)`. -/
def llist (e : ℕ → ℤ) (nx : ℕ → ℕ) : ℤ → ℕ → List ℕ
  | _, 0 => []
  | h, f + 1 => if h ≤ 0 then [] else (h - 1).toNat :: llist e nx (e (nx (h - 1).toNat)) f

/-! ### Invariants (memory parts depend on `e, a` only, so loop-variable frames are free) -/

/-- Host variables in `ok` mode; `g` is the next fresh region id. -/
def VarsOK (g : ℕ) (Z : ZS) : Prop :=
  Z.v vN = X.n ∧ Z.v vW = X.W ∧ Z.v vQB = X.W + 1 ∧ Z.v vNA = X.as'.length ∧
  Z.v vNB = X.bs'.length ∧ Z.v vNC = X.cs.length ∧ Z.v vJJ = X.JJ ∧ Z.v vKK = X.KK ∧
  Z.v vLL = X.LL ∧ Z.v vTT = X.TT ∧ Z.v vSS = Rl.length ∧ Z.v vMX = X.Mx ∧ Z.v vGB = X.gb ∧
  Z.v vUB = X.ub ∧ Z.v vGK = g

/-- Memory facts shared by all `ok` phases after the setup. -/
def MemOK (g : ℕ) (e : ℕ → ℤ) (a : Fin NA → ℕ → ℤ) : Prop :=
  (∀ k, 1 ≤ k → k < X.gb → e k = X.Z0.e k) ∧
  (∀ j : Fin X.JJ, a aPR j = (runs j).1) ∧
  (∀ j k i, a aOFFP (flat X j k i) = 1 + partStart X Rl runs dr j k i ∧
    a aOFFT (flat X j k i) = 1 + tabStart X Rl runs dr j k i) ∧
  (∀ v : ℤ, |v| ≤ 2 * X.Mx →
    e (X.cell 0 (v + 2 * X.Mx).toNat) = if v ∈ markedSet Rl.toFinset X.bs.toFinset then 1 else 0) ∧
  (∀ v : ℤ, |v| ≤ X.Mx → e (X.cell 1 (v + X.Mx).toNat) = if v ∈ X.as'.toFinset then 1 else 0) ∧
  (∀ v : ℤ, |v| ≤ X.Mx → e (X.cell 2 (v + X.Mx).toNat) = if v ∈ X.bs'.toFinset then 1 else 0) ∧
  (∀ k, g ≤ k → k < X.ub → ∀ m, e (X.cell k m) = 0) ∧ g ≤ X.ub

/-- Stamp table entries are at most `s` (stamp of `(j, i)` is `1 + j |cs| + i`). -/
def StampBd (s : ℕ) (e : ℕ → ℤ) : Prop := ∀ m, e (X.cell 3 m) ≤ s

/-- Answers after runs `< j`. -/
def AnsAfter (j : ℕ) (a : Fin NA → ℕ → ℤ) : Prop :=
  ∀ i < X.cs.length, a aANS i =
    if (∀ j' : Fin X.JJ, (j' : ℕ) < j → zPos X Rl runs dr j' (X.cs.getD i 0)) then 1 else 0

/-- Answers inside run `j` after targets `< i`. -/
def AnsMid (j i : ℕ) (a : Fin NA → ℕ → ℤ) : Prop :=
  ∀ i' < X.cs.length, a aANS i' =
    if (∀ j' : Fin X.JJ, (j' : ℕ) < (if i' < i then j + 1 else j) →
      zPos X Rl runs dr j' (X.cs.getD i' 0)) then 1 else 0

/-- Bucket structure of run `j` in region `gRun j`: heads at `3ρ`, counts at `3ρ+1`, next at `3t+2`. -/
def Bk (j : ℕ) (e : ℕ → ℤ) : Prop :=
  ∀ h : j < X.JJ, ∀ ρ < (runs ⟨j, h⟩).1,
    llist e (fun t => X.cell (X.gRun j) (3 * t + 2)) (e (X.cell (X.gRun j) (3 * ρ)))
        (X.bs.toFinset.card + 1) = bucketIdx X (runs ⟨j, h⟩).1 ρ ∧
      e (X.cell (X.gRun j) (3 * ρ + 1)) = (bucketIdx X (runs ⟨j, h⟩).1 ρ).length

/-- `cong_j(r)` in the FFT guest image (region `gRun j + 1`, guest cell `r` ↦ `zig r = 2r`). -/
def Cg (j : ℕ) (e : ℕ → ℤ) : Prop :=
  ∀ h : j < X.JJ, ∀ r < (runs ⟨j, h⟩).1,
    e (X.cell (X.gRun j + 1) (2 * r)) = congCount X.as'.toFinset X.bs'.toFinset (runs ⟨j, h⟩).1 r

def RunInv (j : ℕ) (Z : ZS) : Prop :=
  VarsOK X Rl (X.gRun j) Z ∧ MemOK X Rl runs dr (X.gRun j) Z.e Z.a ∧
    StampBd X (j * X.cs.length) Z.e ∧ AnsAfter X Rl runs dr j Z.a

def BkInv (j : ℕ) (Z : ZS) : Prop :=
  VarsOK X Rl (X.gRun j + 1) Z ∧ MemOK X Rl runs dr (X.gRun j + 1) Z.e Z.a ∧
    StampBd X (j * X.cs.length) Z.e ∧ AnsAfter X Rl runs dr j Z.a ∧
    Z.v vJ = j ∧ Z.v vONE = 1 ∧ Bk X runs j Z.e

def CgInv (j : ℕ) (Z : ZS) : Prop :=
  VarsOK X Rl (X.gRun j + 2) Z ∧ MemOK X Rl runs dr (X.gRun j + 2) Z.e Z.a ∧
    StampBd X (j * X.cs.length) Z.e ∧ AnsAfter X Rl runs dr j Z.a ∧
    Z.v vJ = j ∧ Z.v vONE = 1 ∧ Bk X runs j Z.e ∧ Cg X runs j Z.e

def TInv (j i : ℕ) (Z : ZS) : Prop :=
  VarsOK X Rl (X.gRun j + 2 + i * X.KK * X.LL) Z ∧
    MemOK X Rl runs dr (X.gRun j + 2 + i * X.KK * X.LL) Z.e Z.a ∧
    StampBd X (j * X.cs.length + i) Z.e ∧ AnsMid X Rl runs dr j i Z.a ∧
    Z.v vJ = j ∧ Z.v vONE = 1 ∧ Bk X runs j Z.e ∧ Cg X runs j Z.e

/-- After the header and offset scan (before bitmaps). -/
def Scanned (Z : ZS) : Prop :=
  VarsOK X Rl 0 Z ∧ (∀ k, 1 ≤ k → k < X.gb → Z.e k = X.Z0.e k) ∧
    (∀ k m, k < X.ub → Z.e (X.cell k m) = 0) ∧
    (∀ j : Fin X.JJ, Z.a aPR j = (runs j).1) ∧
    (∀ j k i, Z.a aOFFP (flat X j k i) = 1 + partStart X Rl runs dr j k i ∧
      Z.a aOFFT (flat X j k i) = 1 + tabStart X Rl runs dr j k i)

end okData

/-! ## Mode-independent invariants -/

section modes
variable (X : QCtx)

/-- After the header phase: only variables written. -/
def Hdr (Z : ZS) : Prop :=
  Z.e = X.Z0.e ∧ Z.a = X.Z0.a ∧ Z.v vW = X.W ∧ Z.v vQB = X.W + 1 ∧
  Z.v vNA = X.as'.length ∧ Z.v vNB = X.bs'.length ∧ Z.v vNC = X.cs.length ∧
  Z.v vVB = modeTag X.st - 1 ∧ Z.v vVF = modeTag X.st - 2 ∧
  (iv X.w (Z.v vVB)).toInt = Z.v vVB ∧ (iv X.w (Z.v vVF)).toInt = Z.v vVF ∧
  (modeTag X.st ≠ 1 → Z.v vN = X.n)

/-- Answers ready in array `ANS`. -/
def AnsRdy (Z : ZS) : Prop :=
  Z.v vNC = X.cs.length ∧
    ∀ i < X.cs.length, Z.a aANS i = if X.ans (X.cs.getD i 0) then 1 else 0

/-- The output convention, on the integer state. -/
def OutOK (Z : ZS) : Prop :=
  Z.e 0 = (if X.cs.any X.ans then 1 else 0) ∧
    ∀ i < X.cs.length, Z.e (i + 1) = if X.ans (X.cs.getD i 0) then 1 else 0

end modes

/-! ## Cost shapes (each phase costs `k₀ · shape`) -/

section costs
variable (X : QCtx)

/-- Guest steps of one FN query (`N = 2p ≤ 4 Rp`). -/
noncomputable def fnSteps : ℕ :=
  ⌈X.G.CQ * Real.log (4 * (X.Rp : ℝ) + 2) ^ X.G.eQ * (X.TT : ℝ)⌉₊
/-- Guest steps bound of one FFT (`p < 2 Rp`), as in `congPipeline_ram_W2`. -/
noncomputable def fftSteps : ℕ :=
  ⌈(300000 : ℝ) * ((X.n : ℝ) + 2 * (X.Rp : ℝ) * Real.log (2 * (X.Rp : ℝ) + 1))⌉₊

def shHdr : ℕ := X.lgn + X.kp + 1
def shBrute : ℕ := X.cs.length * (min X.as'.length X.cfg.n0 * min X.bs'.length X.cfg.n0 + 1) + 1
def shScan : ℕ := X.JJ * X.KK * X.LL + X.JJ + 1
def shMaps : ℕ := X.cfg.s X.as.length * X.n + X.as'.length + X.bs'.length + X.cs.length + 1
def shBk : ℕ := X.n + X.lgn + 1
noncomputable def shFft : ℕ := X.as'.length + X.bs'.length + X.lgn + 1 + fftSteps X
noncomputable def shTgt : ℕ :=
  X.KK * X.LL * (fnSteps X + X.lgn + X.kp * X.lgn + Nat.log 2 X.H + 4) + X.LL + 1
def shOut : ℕ := X.cs.length + 1

/-- The constants of the eight coded phases. -/
structure QK where
  kH : ℕ
  kB : ℕ
  kS : ℕ
  kM : ℕ
  kBk : ℕ
  kF : ℕ
  kT : ℕ
  kO : ℕ

noncomputable def cRun (K : QK) : ℕ :=
  K.kBk * shBk X + (K.kF * shFft X + (X.cs.length * (K.kT * shTgt X + 7) + 12))
noncomputable def cOk (K : QK) : ℕ :=
  K.kS * shScan X + (K.kM * shMaps X + (X.JJ * (cRun X K + 7) + 12))
/-- The total step bound of the composed program. -/
noncomputable def qrCost (K : QK) : ℕ :=
  K.kH * shHdr X + ((max (K.kB * shBrute X) (max 0 (cOk X K) + 5) + 5) + K.kO * shOut X)

end costs

end RecoveryStorage3SUM.QR


