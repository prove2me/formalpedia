-- Prove2me | Definitions.hex_69.hex_5c.Def_TightPQRepetition_PreImpl
-- name    : TightPQRepetition_PreImpl
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-03T12:20:16.367606+00:00
-- url     : https://prove2.me/theorems/695c7430-332f-5041-9cae-0e71f6b53e02
-- title:
--   A concrete preprocessor for the minimal-subverifier lemma
-- statement:
--   The definitions of one explicit transformation $T$ (`TightPQRepetition.Main.PreImpl.TP`) implementing the algorithm of Appendix A.1 (proof of Lemma 3.7) of Brakerski, Huang, Kalai and Spooner, *Tight Post-Quantum Parallel Repetition for Private-Coin Arguments*.
--
--   The transformation keeps a state `St`: a bit mask of the coordinates still kept, the current threshold $t'$, a counter of unsuccessful attempts, and the query coins fixed for the removed coordinates. It runs in blocks. Each block takes fresh candidate query coins for the first kept coordinate, samples many executions of the prover with those coins, and counts how often at least $t'$ (or $t'-1$) of the other kept coordinates accept. Instead of computing the binomial tail arithmetically, it compares each count with the count of a simulated reference experiment in which the other coordinates are independent Bernoulli trials whose success probability is given by a dyadic approximation of $\varepsilon$, plus a margin given by a dyadic approximation of $\nu$ (`fire`). If a count exceeds the reference, the first kept coordinate is removed (and $t'$ lowered by one in the second case). The block sizes `m1I`, `m2I`, the precision `prI` and the seed length are explicit polynomials in $\lambda$, $k$ and $\lceil 1/\nu\rceil$.
-- source:
--   Brakerski, Z., Huang, A., Kalai, Y. T. and Spooner, N., Tight Post-Quantum Parallel Repetition for Private-Coin Arguments, STOC 2027 submission 158, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/158.pdf, p. 37, a concrete implementation of the transformation T of Lemma 3.7 (proof in Appendix A.1); used in our proof of Lemma 3.7

import Definitions.hex_dd.hex_87.Def_TightPQRepetition_Main_Preprocess

set_option autoImplicit false

/-! The preprocessor `T` used to prove Lemma 3.7: a Monte Carlo version of the algorithm of Appendix A.1. -/

namespace TightPQRepetition.Main.PreImpl

open TightPQRepetition.Main


section

variable (E : EncScheme) (V : Verifier)

def vcI (i : PreIndex) : ℕ := V.coins i.lam
def wI (i : PreIndex) : ℕ := V.coins i.lam + chainCoins E V i.lam
def prI (i : PreIndex) : ℕ := Nat.size (80 * (i.k + 1) ^ 2 * (i.N + 1))
def m1I (i : PreIndex) : ℕ := 10 * (i.k + 1) * (i.N + 1) * (i.lam + i.k + 2)
def kbI (i : PreIndex) : ℕ := i.k * m1I i
def m0I (i : PreIndex) : ℕ := 25600 * (i.k + 1) ^ 2 * (i.N + 1) ^ 2 * (i.lam + 16 * kbI i + 4)
def m2I (i : PreIndex) : ℕ := i.k * 2 ^ prI i * m0I i
def qsI (i : PreIndex) : ℕ := kbI i * m2I i
def slI (i : PreIndex) : ℕ := i.k * wI E V i + i.k * prI i
def bsI (i : PreIndex) : ℕ := vcI V i + m2I i * slI E V i
def seedI (i : PreIndex) : ℕ := kbI i * bsI E V i

/-! ## The state machine -/

structure St where
  mask : Bits
  t : ℕ
  c : ℕ
  R : List Bits

def St.enc (s : St) : Bits :=
  TightPQRepetition.Main.packOne s.mask ++
    TightPQRepetition.Main.packOne (List.replicate s.t true) ++
    TightPQRepetition.Main.packOne (List.replicate s.c true) ++
    TightPQRepetition.Main.packOne (pack s.R)

def inTail (mask : Bits) (j : ℕ) : Bool :=
  mask.getD j false && (List.range j).any (fun l => mask.getD l false)

def isFirst (mask : Bits) (j : ℕ) : Bool :=
  mask.getD j false && !(List.range j).any (fun l => mask.getD l false)

def init (i : PreIndex) : St := ⟨List.replicate i.k true, i.t, 0, List.replicate i.k []⟩

def candOf (i : PreIndex) (seed : Bits) (b : ℕ) : Bits :=
  (seed.drop (b * bsI E V i)).take (vcI V i)

def sampleOf (i : PreIndex) (seed : Bits) (b σ : ℕ) : Bits :=
  (seed.drop (b * bsI E V i + (vcI V i + σ * slI E V i))).take (slI E V i)

def chunkOf (i : PreIndex) (sample : Bits) : Bits := sample.take (i.k * wI E V i)

def bernOf (i : PreIndex) (sample : Bits) : Bits := sample.drop (i.k * wI E V i)

/-- The coins of one coordinate of a query. -/
def coordQ (i : PreIndex) (s : St) (cand chunk : Bits) (j : ℕ) : Bits :=
  if s.mask.getD j false then
    if isFirst s.mask j then cand ++ (coordCoins (wI E V i) j chunk).drop (vcI V i)
    else coordCoins (wI E V i) j chunk
  else s.R.getD j [] ++ (coordCoins (wI E V i) j chunk).drop (vcI V i)

def qcoins (i : PreIndex) (s : St) (cand chunk : Bits) : Bits :=
  (List.range i.k).flatMap (coordQ E V i s cand chunk)

/-- The transcript of coordinate `j`, from the joint answers. -/
def tauOf (lam j : ℕ) (A : Bits) : List (Bits × Bits) :=
  (List.range (V.rounds lam)).map fun l => (([] : Bits), coordMsg j ((unpack A).getD l []))

noncomputable def accJ (i : PreIndex) (j : ℕ) (r A : Bits) : Bool :=
  (hatV E V).verdict i.lam (coordCoins (wI E V i) j r) (tauOf V i.lam j A)

/-- One sample of a block: the coins sent, the answers received, the reference coins. -/
structure Rec where
  r : Bits
  A : Bits
  bern : Bits

noncomputable def realB (i : PreIndex) (s : St) (thr : ℕ) (x : Rec) : Bool :=
  decide (thr ≤ (List.range i.k).countP fun j => inTail s.mask j && accJ E V i j x.r x.A)

def refB (i : PreIndex) (s : St) (a thr : ℕ) (x : Rec) : Bool :=
  decide (thr ≤ (List.range i.k).countP fun j =>
    inTail s.mask j && decide (bitsVal (coordCoins (prI i) j x.bern) < a))

def kpm (i : PreIndex) (s : St) : ℕ := (List.range i.k).countP (inTail s.mask)

def newMask (i : PreIndex) (s : St) : Bits := (List.range i.k).map (inTail s.mask)

def newR (i : PreIndex) (s : St) (cand : Bits) : List Bits :=
  (List.range i.k).map fun j => if isFirst s.mask j then cand else s.R.getD j []

def frozen (i : PreIndex) (s : St) : Bool := decide (kpm i s = 0) || decide (m1I i ≤ s.c)

noncomputable def fire (i : PreIndex) (aν aε : ℕ) (s : St) (thr : ℕ) (recs : List Rec) : Bool :=
  decide (recs.countP (refB i s aε thr) + kpm i s * m0I i * aν ≤ recs.countP (realB E V i s thr))

noncomputable def step (i : PreIndex) (aν aε : ℕ) (s : St) (cand : Bits) (recs : List Rec) : St :=
  if frozen i s then s
  else if fire E V i aν aε s s.t recs then ⟨newMask i s, s.t, 0, newR i s cand⟩
  else if decide (2 ≤ s.t) && fire E V i aν aε s (s.t - 1) recs then
    ⟨newMask i s, s.t - 1, 0, newR i s cand⟩
  else ⟨s.mask, s.t, s.c + 1, s.R⟩

/-! ## The inputs of `T` -/

def aνOf (i : PreIndex) (x : Bits) : ℕ := bitsVal (((unpack x).getD 0 []).take (prI i + 2))
def aεOf (i : PreIndex) (x : Bits) : ℕ := bitsVal (((unpack x).getD 1 []).take (prI i + 2))
def seedOf (x : Bits) : Bits := (unpack x).getD 2 []
def entryR (x : Bits) (f : ℕ) : Bits := (unpack x).getD (3 + 2 * f) []
def entryA (x : Bits) (f : ℕ) : Bits := (unpack x).getD (3 + 2 * f + 1) []

def recOf (i : PreIndex) (x : Bits) (b σ : ℕ) : Rec :=
  ⟨entryR x (b * m2I i + σ), entryA x (b * m2I i + σ),
    bernOf E V i (sampleOf E V i (seedOf x) b σ)⟩

noncomputable def stateAt (i : PreIndex) (x : Bits) : ℕ → St
  | 0 => init i
  | b + 1 => step E V i (aνOf i x) (aεOf i x) (stateAt i x b) (candOf E V i (seedOf x) b)
      ((List.range (m2I i)).map (recOf E V i x b))

def nEntries (x : Bits) : ℕ := ((unpack x).length - 3) / 2

noncomputable def queryAt (i : PreIndex) (x : Bits) (f : ℕ) : Bits :=
  qcoins E V i (stateAt E V i x (f / m2I i)) (candOf E V i (seedOf x) (f / m2I i))
    (chunkOf E V i (sampleOf E V i (seedOf x) (f / m2I i) (f % m2I i)))

noncomputable def nextF (i : PreIndex) (x : Bits) : Bits :=
  if nEntries x < qsI i then true :: queryAt E V i x (nEntries x) else []

noncomputable def outF (i : PreIndex) (x : Bits) : Bits :=
  pack ((stateAt E V i x (kbI i)).mask ::
    List.replicate (stateAt E V i x (kbI i)).t true :: (stateAt E V i x (kbI i)).R)

noncomputable def TP : Preprocessor where
  prec := prI
  seed := seedI E V
  queries := qsI
  next := nextF E V
  out := outF E V

end

end TightPQRepetition.Main.PreImpl


