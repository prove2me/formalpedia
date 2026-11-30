-- Prove2me | Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT
-- name    : RecoveryStorage3SUM_QT
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:56:14.462873+00:00
-- url     : https://prove2.me/theorems/99d0dab4-7c83-5795-843c-19d0da8dd9b4
-- title:
--   Target-phase invariants of the query program of the rational-$\varepsilon$ structure
-- statement:
--   Sub-phase interface for the per-target phase of the host query program (Algorithm 3, lines 5–12). Fix a run $j$ and a target $c$. The phase works in five steps.
--
--   1. **Prologue.** It sets up the target variables.
--   2. **Rainbow-table calls.** It makes $K\cdot L$ calls to the Fiat–Naor inverter. Each call runs through the copy-on-write interpreter on the stored table and the guest function $g_c$. A discovered preimage is checked and deduplicated with exact $0/1$ marks in a spare region.
--   3. **Threshold search.** It finds the threshold and clears the marks.
--   4. **Capped count.** It counts the discovered elements, up to a cap.
--   5. **Answer update.** It updates the answer bit of the target.
--
--   The definition fixes the host variables used by this phase, the cost shape of one inverter call, the exact bitmap invariant, and the pre- and postconditions of each sub-phase. These are the hypotheses and conclusions of the theorems `RecoveryStorage3SUM.QR.t0` to `t4`.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

/-!
# Sub-phase invariants of the target phase `ph_tgt` of the query program

One target `c = cs[i]` of run `j`: prologue, `KL` FN guest calls with verification and
deduplication, threshold search, capped count, answer update. The predicates below are the pre and
post conditions of the sub-phase stubs `RecoveryStorage3SUM.QR.t*`.
-/

set_option autoImplicit false

namespace RecoveryStorage3SUM.QR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FN RS3_RR
open Classical

/-! ## Variables and arrays of the target phase -/

abbrev vC : Fin NV := 23
abbrev vP : Fin NV := 24
abbrev vR : Fin NV := 25
abbrev vND : Fin NV := 27
abbrev vU : Fin NV := 28
abbrev vUcv : Fin NV := 29
abbrev vONE3 : Fin NV := 30
abbrev vKL : Fin NV := 31
abbrev vMW : Fin NV := 32
abbrev vANS2 : Fin NV := 33
abbrev vAS : Fin NV := 34
abbrev vMS : Fin NV := 35
abbrev vCNT : Fin NV := 36
abbrev vOP : Fin NV := 37
abbrev vGW : Fin NV := 39
abbrev vPMO : Fin NV := 53
abbrev vPMI : Fin NV := 58

abbrev aDISC : Fin NA := 4

/-! ## Pure data -/

/-- The FN guest word width for prime `p`: `wordWidth bQ (2p)`. -/
def wgQ (S : QSt) (p : ℕ) : ℕ := wordWidth S.G.bQ (2 * p)

/-- Encoding of an inverter answer in a host variable. -/
def encA : Option ℕ → ℤ
  | none => -1
  | some x => x

/-- Steps of one FN call (guest steps plus `O(log n)` setup). -/
noncomputable def shCall (X : QCtx) : ℕ := fnSteps X + X.lgn + 1

/-- Exact `0/1` bitmaps of `C⋆`, `A′`, `B′` in regions `0, 1, 2`. -/
def BitOK (X : QCtx) (Rl : List ℤ) (e : ℕ → ℤ) : Prop :=
  (∀ v : ℤ, |v| ≤ 2 * X.Mx → e (X.cell 0 (v + 2 * X.Mx).toNat) =
    if v ∈ markedSet Rl.toFinset X.bs.toFinset then 1 else 0) ∧
  (∀ v : ℤ, |v| ≤ X.Mx → e (X.cell 1 (v + X.Mx).toNat) = if v ∈ X.as'.toFinset then 1 else 0) ∧
  (∀ v : ℤ, |v| ≤ X.Mx → e (X.cell 2 (v + X.Mx).toNat) = if v ∈ X.bs'.toFinset then 1 else 0)

section okData

variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

/-- First region id of target `i` of run `j`. -/
def tg0 (j i : ℕ) : ℕ := X.gRun j + 2 + i * X.KK * X.LL

/-- The values discovered by structure `(k, i)` of run `j` at residue `r`. -/
noncomputable def discOne (j : Fin X.JJ) (r : ℕ) (k : Fin X.KK) (i : Fin X.LL) : Finset ℤ :=
  match RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j k i r with
  | none => ∅
  | some x =>
    if paddedMap (part ((runs j).2 k) i) X.bs.toFinset Rl.toFinset (runs j).1 x = r then
      match (partPairs (part ((runs j).2 k) i) X.bs.toFinset)[x]? with
      | some ab => {ab.1}
      | none => ∅
    else ∅

/-- The values discovered by the structures `(k, i)` with `k L + i < u`. -/
noncomputable def discK (j : Fin X.JJ) (r u : ℕ) : Finset ℤ :=
  Finset.univ.biUnion fun k : Fin X.KK => Finset.univ.biUnion fun i : Fin X.LL =>
    if (k : ℕ) * X.LL + i < u then discOne X Rl runs dr j r k i else ∅

/-- Bucket size of `a`: the number of `b ∈ B` with `b ≡ r - a (mod p)`. -/
noncomputable def cntA (p r : ℕ) (a : ℤ) : ℕ := (bucketIdx X p (residue p ((r : ℤ) - a))).length

/-- `S(v) = ∑_{a ∈ D, a ≤ v} cnt(a)`. -/
noncomputable def sLE (D : Finset ℤ) (p r : ℕ) (v : ℤ) : ℕ :=
  ∑ a ∈ D.filter (· ≤ v), cntA X p r a

/-- The threshold `a⋆`: `Mx + 1` if the whole expansion fits in `L`, else the least `a ∈ D` with
`S(a) ≥ L`. -/
noncomputable def aStar (D : Finset ℤ) (p r : ℕ) : ℤ :=
  if (∑ a ∈ D, cntA X p r a) ≤ X.LL then (X.Mx : ℤ) + 1 else
    if h : (D.filter fun v => X.LL ≤ sLE X D p r v).Nonempty then
      (D.filter fun v => X.LL ≤ sLE X D p r v).min' h
    else (X.Mx : ℤ) + 1

/-- The number of entries of the bucket of `a⋆` inside the cap. -/
noncomputable def mStar (D : Finset ℤ) (p r : ℕ) : ℕ :=
  X.LL - ∑ a ∈ D.filter (· < aStar X D p r), cntA X p r a

/-- The number of entries of the bucket of `a` read inside the cap. -/
noncomputable def limA (D : Finset ℤ) (p r : ℕ) (a : ℤ) : ℕ :=
  if a < aStar X D p r then cntA X p r a else if a = aStar X D p r then mStar X D p r else 0

/-- A pair counted by `z(c)`: `a ∈ A′`, `b ∈ B′`, `a + b ≠ c`, `a + b ∉ C⋆`. -/
def PairOK (c a b : ℤ) : Prop :=
  a ∈ X.as'.toFinset ∧ b ∈ X.bs'.toFinset ∧ a + b ≠ c ∧
    a + b ∉ markedSet Rl.toFinset X.bs.toFinset

/-- The count of the walk over the capped buckets. -/
noncomputable def walkSum (j : Fin X.JJ) (c : ℤ) : ℕ :=
  let p := (runs j).1
  let r := residue p c
  let D := discK X Rl runs dr j r (X.KK * X.LL)
  ∑ a ∈ D, ((bucketIdx X p (residue p ((r : ℤ) - a))).take (limA X D p r a)).countP
    fun t => decide (PairOK X Rl c a ((Bsort X).getD t 0))

/-- The subtracted count of `z_j(c)`. -/
noncomputable def cntT (j : Fin X.JJ) (c : ℤ) : ℕ :=
  ((recoverOutput X.bs.toFinset Rl.toFinset (toRun (runs j))
      (RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset Rl.toFinset runs dr j)
      X.LL (residue (runs j).1 c)).filter
    fun x => x ∈ X.as'.toFinset ×ˢ X.bs'.toFinset ∧ x.1 + x.2 ≠ c).card

/-! ## Invariants -/

/-- The facts shared by all sub-phases of target `i` of run `j`. -/
def TCom (j : Fin X.JJ) (i : ℕ) (Z : ZS) : Prop :=
  StampBd X (j * X.cs.length + i) Z.e ∧ AnsMid X Rl runs dr j i Z.a ∧ Z.v vJ = j ∧
  Z.v vONE = 1 ∧ Bk X runs j Z.e ∧ Cg X runs j Z.e ∧ Z.v vI = i ∧ Z.v vONE2 = 1 ∧
  BitOK X Rl Z.e ∧ Z.v vC = X.cs.getD i 0 ∧ Z.v vP = (runs j).1 ∧
  Z.v vR = residue (runs j).1 (X.cs.getD i 0) ∧ Z.v vGW = wgQ X.S (runs j).1 ∧
  Z.v vMW = 2 ^ wgQ X.S (runs j).1 ∧ Z.v vKL = X.KK * X.LL

/-- The discovered set `D` is listed without repetition in `DISC[0 .. nd)`. -/
def DiscList (D : Finset ℤ) (Z : ZS) : Prop :=
  ∃ l : List ℤ, l.Nodup ∧ l.toFinset = D ∧ Z.v vND = l.length ∧
    ∀ t < l.length, Z.a aDISC t = l.getD t 0

/-- Marks of `D` in region `g`: cell `a + Mx` holds `1` iff `a ∈ D`. -/
def Marks (g : ℕ) (D : Finset ℤ) (e : ℕ → ℤ) : Prop :=
  ∀ m : ℕ, e (X.cell g m) = if (m : ℤ) - X.Mx ∈ D then 1 else 0

/-- The FN regions `g ≤ k < g₁` are still fresh. -/
def FreshTo (g g₁ : ℕ) (e : ℕ → ℤ) : Prop := ∀ k, g ≤ k → k < g₁ → ∀ m, e (X.cell k m) = 0

/-- Before FN call `u` of target `i` of run `j`. -/
def DInv (j : Fin X.JJ) (i u : ℕ) (Z : ZS) : Prop :=
  let g0 := tg0 X j i
  let D := discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) u
  VarsOK X Rl (g0 + u) Z ∧ MemOK X Rl runs dr (g0 + X.KK * X.LL + 1) Z.e Z.a ∧
    FreshTo X (g0 + u) (g0 + X.KK * X.LL) Z.e ∧ Marks X (g0 + X.KK * X.LL) D Z.e ∧
    DiscList D Z ∧ TCom X Rl runs dr j i Z

/-- After FN call `u` (answer decoded in `vANS2`), before its verification. -/
def CInv (j : Fin X.JJ) (i u : ℕ) (Z : ZS) : Prop :=
  let g0 := tg0 X j i
  let r := residue (runs j).1 (X.cs.getD i 0)
  let D := discK X Rl runs dr j r u
  VarsOK X Rl (g0 + u + 1) Z ∧ MemOK X Rl runs dr (g0 + X.KK * X.LL + 1) Z.e Z.a ∧
    FreshTo X (g0 + u + 1) (g0 + X.KK * X.LL) Z.e ∧ Marks X (g0 + X.KK * X.LL) D Z.e ∧
    DiscList D Z ∧ TCom X Rl runs dr j i Z ∧ Z.v vU = u ∧ Z.v vONE3 = 1 ∧
    ∀ (k : Fin X.KK) (i' : Fin X.LL), (k : ℕ) * X.LL + i' = u →
      Z.v vANS2 = encA (RecoveryStorage3SUM.Variant.invOf X.cfg X.as.length X.bs.toFinset
        Rl.toFinset runs dr j k i' r)

/-- After the threshold search (marks cleared). -/
def ThInv (j : Fin X.JJ) (i : ℕ) (Z : ZS) : Prop :=
  let g := tg0 X j i + X.KK * X.LL
  let p := (runs j).1
  let r := residue p (X.cs.getD i 0)
  let D := discK X Rl runs dr j r (X.KK * X.LL)
  VarsOK X Rl g Z ∧ MemOK X Rl runs dr g Z.e Z.a ∧ DiscList D Z ∧ TCom X Rl runs dr j i Z ∧
    Z.v vAS = aStar X D p r ∧ Z.v vMS = mStar X D p r

/-- After the capped count. -/
def CntInv (j : Fin X.JJ) (i : ℕ) (Z : ZS) : Prop :=
  let g := tg0 X j i + X.KK * X.LL
  VarsOK X Rl g Z ∧ MemOK X Rl runs dr g Z.e Z.a ∧ TCom X Rl runs dr j i Z ∧
    Z.v vCNT = cntT X Rl runs dr j (X.cs.getD i 0)

end okData

end RecoveryStorage3SUM.QR


