-- Prove2me | Definitions.hex_72.hex_21.Def_YuQ9_Ell_Ball48
-- name    : YuQ9_Ell_Ball48
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T05:02:48.424976+00:00
-- url     : https://prove2.me/theorems/7221f597-9b10-5af4-9789-b256c68a7171
-- title:
--   YuQ9.Ell.Ball48: verbatim lift of upstream YuQ9_Ell_Ball48
-- statement:
--   Verbatim lift of upstream browse/YuQ9_Ell_Ball48 (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 135 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 898-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuQ9.Ell.Ball48`: Fast 48-Bit Fixed-Point Ball Arithmetic + Table-Driven Transcendentals & `Aff2`

Pure Lean 4 core (`Init` only — **ZERO Mathlib imports**, **ZERO `Ball96` imports**) designed for
ultra-fast `decide +kernel` replay of Stage-2 bulk 4D two-point subsolution trees.

Representation: `a = ⟨M, R, ok⟩ : B48` denotes, when `ok = true`, the closed real interval
`[(M - 2^96 - R) / 2^48, (M - 2^96 + R) / 2^48]`, i.e. `mid = (M - 2^96) / 2^48`, `rad = R / 2^48`.

Key kernel optimizations:
1. Half-width limbs (`cS = 2^48`, `cO = 2^96`) with straight-line `add`/`sub`/`mul` (`~23 µs/mul`).
2. 5-step Heron `sqrt` with a posteriori error `⌊|s² - N| / s⌋ + 1`.
3. O(log N) binary-dispatch lookup tables:
   - `exp16` (16-entry `2^(j/16)` + deg-6 Horner, `< 1 ulp` err, fast `-36` tail cutoff).
   - `sinCos01` (33-entry `[0, π/2]` + deg-5/6 Taylor, `< 1 ulp` err).
   - `Phi` (65-entry `[0, 4]` step `1/16` + deg-6 Hermite-Taylor + global `|w_6| ≤ 2` bound +
     4-term asymptotic bracket on `(4, 6)` + `[0, 2⁻⁴⁸]` tail on `[6, ∞)`).
4. `Aff2` (2D first-order affine arithmetic over `B48`) eliminating 9× interval dependency blowup
   in `evalJet` and `evalEllHess`.

Soundness is proved in `YuQ9/Ell/Ball48Sound.lean` via the exact `toB96` embedding into `YuHalf.Cert.B`.
-/

namespace YuQ9.Ell

/-- Outward-rounded 48-bit fixed-point ball: `m = (M - 2^96) / 2^48`, `r = R / 2^48`. -/
structure B48 where
  M : Nat
  R : Nat
  ok : Bool
  deriving Repr, DecidableEq

namespace B48

/-- `S = 2^48`. -/
def cS : Nat := 281474976710656

/-- `O = 2^96`. -/
def cO : Nat := 79228162514264337593543950336

/-- `2O = 2^97`. -/
def cO2 : Nat := 158456325028528675187087900672

/-- `O² + O·S = 2^192 + 2^144`. -/
def cC : Nat := 6277101735386680763835789423207666416102355444464034512896 + 22300745198530623141535718272648361505980416

/-- `|M - O| = |m| · 2^48`. -/
def am (a : B48) : Nat := Nat.add (Nat.sub a.M cO) (Nat.sub cO a.M)

def natMin (x y : Nat) : Nat := if Nat.blt x y then x else y
def natMax (x y : Nat) : Nat := if Nat.blt x y then y else x

/-! ## Exact & Outward-Rounded Constants -/

def zero : B48 := ⟨cO, 0, true⟩
def one : B48 := ⟨Nat.add cO cS, 0, true⟩
def negOne : B48 := ⟨Nat.sub cO cS, 0, true⟩
def two : B48 := ⟨Nat.add cO (Nat.shiftLeft cS 1), 0, true⟩
def three : B48 := ⟨Nat.add cO (Nat.mul 3 cS), 0, true⟩
def four : B48 := ⟨Nat.add cO (Nat.shiftLeft cS 2), 0, true⟩
def five : B48 := ⟨Nat.add cO (Nat.mul 5 cS), 0, true⟩
def six : B48 := ⟨Nat.add cO (Nat.mul 6 cS), 0, true⟩
def eight : B48 := ⟨Nat.add cO (Nat.shiftLeft cS 3), 0, true⟩
def half : B48 := ⟨Nat.add cO (Nat.shiftRight cS 1), 0, true⟩
def quarter : B48 := ⟨Nat.add cO (Nat.shiftRight cS 2), 0, true⟩
def unitSym : B48 := ⟨cO, cS, true⟩
def unitPos : B48 := ⟨Nat.add cO (Nat.shiftRight cS 1), Nat.shiftRight cS 1, true⟩
def neg36 : B48 := ⟨Nat.sub cO (Nat.mul 36 cS), 0, true⟩
def pos36 : B48 := ⟨Nat.add cO (Nat.mul 36 cS), 0, true⟩
def thres0025 : B48 := ⟨Nat.add cO (Nat.div cS 40), 0, true⟩
def negThres0025 : B48 := ⟨Nat.sub cO (Nat.div cS 40), 0, true⟩
def thres005 : B48 := ⟨Nat.add cO (Nat.div cS 20), 0, true⟩
def negThres005 : B48 := ⟨Nat.sub cO (Nat.div cS 20), 0, true⟩
def thres1_32 : B48 := ⟨Nat.add cO (Nat.shiftRight cS 5), 0, true⟩
def negThres1_32 : B48 := ⟨Nat.sub cO (Nat.shiftRight cS 5), 0, true⟩
def pos05 : B48 := ⟨Nat.add cO (Nat.shiftRight cS 1), 0, true⟩
def neg05 : B48 := ⟨Nat.sub cO (Nat.shiftRight cS 1), 0, true⟩
def exp005Pad : B48 := ⟨Nat.add cO (Nat.div (Nat.mul 106 cS) 100), 0, true⟩

def ln2 : B48 := ⟨79228162514264532697130455503, 5, true⟩
def ln2Div16 : B48 := ⟨79228162514264349787518106909, 5, true⟩
def pi : B48 := ⟨79228162514265221873262953891, 5, true⟩
def halfPi : B48 := ⟨79228162514264779733403452114, 5, true⟩
def twoPi : B48 := ⟨79228162514266106152981957446, 5, true⟩
def piDiv64 : B48 := ⟨79228162514264351410414559767, 5, true⟩
def invSqrt2 : B48 := ⟨79228162514264536626408716766, 5, true⟩
def sqrtPi : B48 := ⟨79228162514264836494950354679, 5, true⟩
def invSqrtPi : B48 := ⟨79228162514264496398793839835, 5, true⟩
def twoDivSqrtPi : B48 := ⟨79228162514264655204043729335, 5, true⟩
def invSqrt2Pi : B48 := ⟨79228162514264449885813035225, 5, true⟩
def sqrt3Div5 : B48 := ⟨79228162514264555623123385234, 5, true⟩
def inv3 : B48 := ⟨79228162514264431418536187221, 5, true⟩
def inv5 : B48 := ⟨79228162514264393888539292467, 5, true⟩
def inv6 : B48 := ⟨79228162514264384506040068779, 5, true⟩
def inv7 : B48 := ⟨79228162514264377804254909001, 5, true⟩
def inv9 : B48 := ⟨79228162514264368868541362631, 5, true⟩
def inv18 : B48 := ⟨79228162514264353231042656484, 5, true⟩
def inv24 : B48 := ⟨79228162514264349321667979947, 5, true⟩
def inv120 : B48 := ⟨79228162514264339939168756258, 5, true⟩
def inv720 : B48 := ⟨79228162514264337984481417990, 5, true⟩
def inv2800 : B48 := ⟨79228162514264337694070727733, 5, true⟩
def inv5040 : B48 := ⟨79228162514264337649392160001, 5, true⟩
def inv40320 : B48 := ⟨79228162514264337600524976544, 5, true⟩

def hintMulExp16 : Nat := 6497320848556798
def hintMulSin64 : Nat := 5734161139222659

/-- Outward-rounded ball enclosing `(n : ℝ) / (d : ℝ)`. -/
def ofRat (n : Int) (d : Nat) : B48 :=
  match n with
  | Int.ofNat k =>
    ⟨Nat.add cO (Nat.div (Nat.shiftLeft k 48) d),
      if Nat.beq (Nat.mod (Nat.shiftLeft k 48) d) 0 then 0 else 1, true⟩
  | Int.negSucc k =>
    let q := Nat.div (Nat.shiftLeft (Nat.add k 1) 48) d
    let rem := if Nat.beq (Nat.mod (Nat.shiftLeft (Nat.add k 1) 48) d) 0 then 0 else 1
    ⟨Nat.sub cO q, Nat.add rem (Nat.sub q cO), true⟩

def ofNat (k : Nat) : B48 := ⟨Nat.add cO (Nat.shiftLeft k 48), 0, true⟩

def ofInt (n : Int) : B48 :=
  match n with
  | Int.ofNat k => ⟨Nat.add cO (Nat.shiftLeft k 48), 0, true⟩
  | Int.negSucc k =>
    let q := Nat.shiftLeft (Nat.add k 1) 48
    ⟨Nat.sub cO q, Nat.sub q cO, true⟩

/-! ## Interval Constructors & Field Operations (Straight-Line Fast Path) -/

def fromShifted (loShift hiExact shift : Nat) (k : Bool) : B48 :=
  ⟨Nat.shiftRight (Nat.sub (Nat.add loShift hiExact) shift) 1,
    Nat.add
      (Nat.add (Nat.shiftRight (Nat.sub (Nat.add hiExact shift) loShift) 1) 2)
      (Nat.add (Nat.sub shift (Nat.add loShift hiExact))
        (Nat.sub loShift (Nat.add hiExact shift))),
    k⟩

def fromNonnegBounds (lo hi : Nat) (k : Bool) : B48 :=
  let mid := Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1
  let rad := natMax (Nat.sub mid lo) (Nat.sub hi mid)
  ⟨Nat.add cO mid, rad, k⟩

def add (a b : B48) : B48 :=
  ⟨Nat.sub (Nat.add a.M b.M) cO,
   Nat.add (Nat.add a.R b.R) (Nat.sub cO (Nat.add a.M b.M)),
   and a.ok b.ok⟩

def neg (a : B48) : B48 :=
  ⟨Nat.sub cO2 a.M, Nat.add a.R (Nat.sub a.M cO2), a.ok⟩

def sub (a b : B48) : B48 :=
  add a (neg b)

/-- Straight-line 48-bit multiplication (zero branch overhead, ~23 µs/op in kernel). -/
def mul (a b : B48) : B48 :=
  let aa := am a
  let bb := am b
  let ab := Nat.add (Nat.mul a.M b.M) cC
  let sh := Nat.shiftLeft (Nat.add a.M b.M) 96
  ⟨Nat.shiftRight (Nat.sub ab sh) 48,
   Nat.add
     (Nat.add (Nat.shiftRight (Nat.add (Nat.mul aa b.R) (Nat.mul (Nat.add bb b.R) a.R)) 48) 3)
     (Nat.shiftRight (Nat.sub sh ab) 48),
   and a.ok b.ok⟩

def sq (a : B48) : B48 :=
  let aa := am a
  let loAbs := Nat.sub aa a.R
  let hiAbs := Nat.add aa a.R
  if Nat.beq hiAbs 0 then ⟨cO, 0, a.ok⟩
  else
    fromNonnegBounds
      (Nat.shiftRight (Nat.mul loAbs loAbs) 48)
      (Nat.add (Nat.shiftRight (Nat.mul hiAbs hiAbs) 48) 1)
      a.ok

def invV (a : B48) : Bool := Nat.blt a.R (am a)
def invD (a : B48) : Nat := Nat.sub (Nat.mul (am a) (am a)) (Nat.mul a.R a.R)

def inv (a : B48) : B48 :=
  let k := and a.ok (invV a)
  let d := invD a
  let posQ := Nat.div (Nat.shiftLeft (Nat.sub a.M cO) 96) d
  let negQ := Nat.div (Nat.shiftLeft (Nat.sub cO a.M) 96) d
  let radQ := Nat.div (Nat.shiftLeft a.R 96) d
  ⟨Nat.sub (Nat.add cO posQ) negQ,
   Nat.add (Nat.add radQ 3) (Nat.sub negQ (Nat.add cO posQ)),
   k⟩

def div (a b : B48) : B48 := mul a (inv b)

/-- Exact/outward scaling by `2^k` (`k : Int`). -/
def scalePow2 (a : B48) (k : Int) : B48 :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  match k with
  | Int.ofNat n =>
    let pS := Nat.shiftLeft mPos n
    let nS := Nat.shiftLeft mNeg n
    ⟨Nat.sub (Nat.add cO pS) nS,
     Nat.add (Nat.shiftLeft a.R n) (Nat.sub nS (Nat.add cO pS)),
     a.ok⟩
  | Int.negSucc n =>
    let s := Nat.add n 1
    let pS := Nat.shiftRight mPos s
    let nS := Nat.shiftRight mNeg s
    let rS := Nat.add (Nat.shiftRight a.R s) 2
    ⟨Nat.sub (Nat.add cO pS) nS,
     Nat.add rS (Nat.sub nS (Nat.add cO pS)),
     a.ok⟩

def hull (a b : B48) : B48 :=
  fromShifted
    (natMin (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMax (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    (and a.ok b.ok)

def max (a b : B48) : B48 :=
  fromShifted
    (natMax (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMax (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    (and a.ok b.ok)

def min (a b : B48) : B48 :=
  fromShifted
    (natMin (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMin (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    (and a.ok b.ok)

def inter (a b : B48) : B48 :=
  fromShifted
    (natMax (Nat.add a.M b.R) (Nat.add b.M a.R))
    (natMin (Nat.add a.M a.R) (Nat.add b.M b.R))
    (Nat.add a.R b.R)
    (and a.ok b.ok)

def loNat (a : B48) : Nat := Nat.sub a.M (Nat.add cO a.R)
def hiNat (a : B48) : Nat := Nat.sub (Nat.add a.M a.R) cO
def absMax (a : B48) : B48 := ⟨Nat.add cO (Nat.add (am a) a.R), 0, a.ok⟩
def upperBall (a : B48) : B48 := ⟨Nat.add a.M a.R, 0, a.ok⟩
def lowerBall (a : B48) : B48 := ⟨Nat.sub a.M a.R, Nat.sub a.R a.M, a.ok⟩
def midBall (a : B48) : B48 := ⟨a.M, 0, a.ok⟩
def radBall (a : B48) : B48 := ⟨Nat.add cO a.R, 0, a.ok⟩

/-! ## Comparisons -/

def pos (a : B48) : Bool := and a.ok (Nat.blt (Nat.add cO a.R) a.M)
def nonneg (a : B48) : Bool := and a.ok (!(Nat.blt a.M (Nat.add cO a.R)))
def lt (a b : B48) : Bool := and (and a.ok b.ok) (Nat.blt (Nat.add a.M (Nat.add a.R b.R)) b.M)
def le (a b : B48) : Bool := and (and a.ok b.ok) (!(Nat.blt b.M (Nat.add a.M (Nat.add a.R b.R))))

/-! ## 5-Step Heron Endpoint Square Root -/

def initSqrt (N : Nat) : Nat :=
  let s6 := if Nat.blt (Nat.shiftRight N 128) 1 then 0 else 64
  let N6 := Nat.shiftRight N (Nat.shiftLeft s6 1)
  let s5 := if Nat.blt (Nat.shiftRight N6 64) 1 then 0 else 32
  let N5 := Nat.shiftRight N6 (Nat.shiftLeft s5 1)
  let s4 := if Nat.blt (Nat.shiftRight N5 32) 1 then 0 else 16
  let N4 := Nat.shiftRight N5 (Nat.shiftLeft s4 1)
  let s3 := if Nat.blt (Nat.shiftRight N4 16) 1 then 0 else 8
  let N3 := Nat.shiftRight N4 (Nat.shiftLeft s3 1)
  let s2 := if Nat.blt (Nat.shiftRight N3 8) 1 then 0 else 4
  let N2 := Nat.shiftRight N3 (Nat.shiftLeft s2 1)
  let s1 := if Nat.blt (Nat.shiftRight N2 4) 1 then 0 else 2
  let N1 := Nat.shiftRight N2 (Nat.shiftLeft s1 1)
  let s0 := if Nat.blt (Nat.shiftRight N1 2) 1 then 0 else 1
  Nat.shiftLeft 1 (Nat.add s6 (Nat.add s5 (Nat.add s4 (Nat.add s3 (Nat.add s2 (Nat.add s1 s0))))))

def nstep (N x : Nat) : Nat := Nat.shiftRight (Nat.add x (Nat.div N x)) 1

def newton (N : Nat) : Nat :=
  nstep N (nstep N (nstep N (nstep N (nstep N (initSqrt N)))))

def sqrtE (s N : Nat) : Nat :=
  let s2 := Nat.mul s s
  Nat.add (Nat.div (Nat.add (Nat.sub s2 N) (Nat.sub N s2)) s) 1

def sqrtPtV (X : Nat) : Bool :=
  if Nat.beq X 0 then true else Nat.blt 0 (newton (Nat.shiftLeft X 48))

def sqrtLoNat (X : Nat) : Nat :=
  let N := Nat.shiftLeft X 48
  let s := newton N
  if Nat.beq X 0 then 0 else Nat.sub s (sqrtE s N)

def sqrtHiNat (X : Nat) : Nat :=
  let N := Nat.shiftLeft X 48
  let s := newton N
  if Nat.beq X 0 then 0 else Nat.add s (sqrtE s N)

def sqrtNonnegV (a : B48) : Bool :=
  and (sqrtPtV (loNat a)) (sqrtPtV (hiNat a))

def sqrtV (a : B48) : Bool :=
  and (Nat.blt a.R (Nat.sub a.M cO)) (sqrtNonnegV a)

def sqrtNonneg (a : B48) : B48 :=
  fromNonnegBounds (sqrtLoNat (loNat a)) (sqrtHiNat (hiNat a)) (and a.ok (sqrtNonnegV a))

def sqrt (a : B48) : B48 :=
  fromNonnegBounds (sqrtLoNat (loNat a)) (sqrtHiNat (hiNat a)) (and a.ok (sqrtV a))

/-! ## Table-Driven `exp` (`2^(j/16)` + deg-6 Horner, `< 1 ulp` on `|h| ≤ 0.05`) -/

def exp16Tab (j : Nat) : B48 :=
  (if Nat.blt j 8 then
    (if Nat.blt j 4 then
      (if Nat.blt j 2 then
        (if Nat.blt j 1 then
          ⟨79228162514264619068520660992, 4, true⟩
        else
          ⟨79228162514264631530482538641, 5, true⟩)
      else
        (if Nat.blt j 3 then
          ⟨79228162514264644544182605080, 5, true⟩
        else
          ⟨79228162514264658134048396836, 5, true⟩))
    else
      (if Nat.blt j 6 then
        (if Nat.blt j 5 then
          ⟨79228162514264672325588949873, 5, true⟩
        else
          ⟨79228162514264687145442681666, 5, true⟩)
      else
        (if Nat.blt j 7 then
          ⟨79228162514264702621427393186, 5, true⟩
        else
          ⟨79228162514264718782592484675, 5, true⟩)))
  else
    (if Nat.blt j 12 then
      (if Nat.blt j 10 then
        (if Nat.blt j 9 then
          ⟨79228162514264735659273483197, 5, true⟩
        else
          ⟨79228162514264753283148984344, 5, true⟩)
      else
        (if Nat.blt j 11 then
          ⟨79228162514264771687300114958, 5, true⟩
        else
          ⟨79228162514264790906272628489, 5, true⟩))
    else
      (if Nat.blt j 14 then
        (if Nat.blt j 13 then
          ⟨79228162514264810976141749563, 5, true⟩
        else
          ⟨79228162514264831934579889450, 5, true⟩)
      else
        (if Nat.blt j 15 then
          ⟨79228162514264853820927359560, 5, true⟩
        else
          ⟨79228162514264876676266215694, 5, true⟩))))

def cHalf96 : Nat := 39614081257132168796771975168

/-- Untrusted integer hint `k ≈ round(16 * a.mid / ln 2)`. -/
def exp16HintK (a : B48) : Int :=
  if Nat.ble cO a.M then
    Int.ofNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.sub a.M cO) hintMulExp16) cHalf96) 96)
  else
    -Int.ofNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.sub cO a.M) hintMulExp16) cHalf96) 96)

/-- Deg-6 Taylor for `exp(h)` on `|h| ≤ 0.025`: remainder `≤ 1.06 * 0.025^7 / 5040 < 2^-48` (1 ulp!). -/
def expSmall6 (h : B48) : B48 :=
  let okD := and (le negThres0025 h) (le h thres0025)
  let p := add one (mul h (add one (mul h (add half (mul h (add inv6 (mul h (add inv24 (mul h (add inv120 (mul h inv720)))))))))))
  ⟨p.M, Nat.add p.R 1, and okD p.ok⟩

/-- Deg-12 fallback for `exp(h)` on `|h| ≤ 0.5`: remainder `≤ 1.70 * 0.5^13 / 13! < 16 * 2^-48`. -/
def expSmall12 (h : B48) : B48 :=
  let okD := and (le neg05 h) (le h pos05)
  let c12 := ofRat 1 479001600
  let c11 := ofRat 1 39916800
  let c10 := ofRat 1 3628800
  let c9  := ofRat 1 362880
  let c8  := ofRat 1 40320
  let c7  := inv5040
  let p := add one (mul h (add one (mul h (add half (mul h (add inv6 (mul h (add inv24
    (mul h (add inv120 (mul h (add inv720 (mul h (add c7 (mul h (add c8 (mul h (add c9
      (mul h (add c10 (mul h (add c11 (mul h c12)))))))))))))))))))))))
  ⟨p.M, Nat.add p.R 16, and okD p.ok⟩

/-- Pointwise `exp(x)` on `(-∞, 36]`, using 16-entry `2^(j/16)` table + deg-6/12 Horner. -/
def expPt (a : B48) : B48 :=
  if !a.ok then ⟨0, 0, false⟩
  else if le a neg36 then
    fromNonnegBounds 0 1 true
  else if !le a pos36 then ⟨0, 0, false⟩
  else
    let k := exp16HintK a
    let q := Int.ediv k 16
    let r := Int.toNat (Int.emod k 16)
    let h := sub a (mul (ofInt k) ln2Div16)
    let eh := if and (le negThres0025 h) (le h thres0025) then expSmall6 h else expSmall12 h
    let tab := exp16Tab r
    scalePow2 (mul tab eh) q

/-- Monotone endpoint enclosure of `exp(x)` on any ball `a` (`≤ 36`). -/
def exp (a : B48) : B48 :=
  if !a.ok then ⟨0, 0, false⟩
  else if Nat.ble a.R (Nat.shiftLeft 1 40) then expPt a
  else hull (expPt (lowerBall a)) (expPt (upperBall a))

/-- Fast one-sided upper enclosure `[0, exp(-qLo)]` for `exp(-Q)` when `Q ≥ 0`. -/
def expNegHi (q : B48) : B48 :=
  if !nonneg q then ⟨0, 0, false⟩
  else
    let ub := expPt (neg (lowerBall q))
    fromNonnegBounds 0 (hiNat ub) ub.ok

/-! ## Table-Driven `sinCos01` on `[0, π/2]` (`33` entries, `< 1 ulp`) -/

def sinTab (j : Nat) : B48 :=
  (if Nat.blt j 16 then
    (if Nat.blt j 8 then
      (if Nat.blt j 4 then
        (if Nat.blt j 2 then
          (if Nat.blt j 1 then
            ⟨79228162514264337593543950336, 4, true⟩
          else
            ⟨79228162514264351404866438892, 5, true⟩)
        else
          (if Nat.blt j 3 then
            ⟨79228162514264365182916241844, 5, true⟩
          else
            ⟨79228162514264378894500830402, 5, true⟩))
      else
        (if Nat.blt j 6 then
          (if Nat.blt j 5 then
            ⟨79228162514264392506587796300, 5, true⟩
          else
            ⟨79228162514264405986384429758, 5, true⟩)
        else
          (if Nat.blt j 7 then
            ⟨79228162514264419301416719996, 5, true⟩
          else
            ⟨79228162514264432419607587967, 5, true⟩)))
    else
      (if Nat.blt j 12 then
        (if Nat.blt j 10 then
          (if Nat.blt j 9 then
            ⟨79228162514264445309354162854, 5, true⟩
          else
            ⟨79228162514264457939603916147, 5, true⟩)
        else
          (if Nat.blt j 11 then
            ⟨79228162514264470279929469913, 5, true⟩
          else
            ⟨79228162514264482300601899007, 5, true⟩))
      else
        (if Nat.blt j 14 then
          (if Nat.blt j 13 then
            ⟨79228162514264493972662350662, 5, true⟩
          else
            ⟨79228162514264505267991808898, 5, true⟩)
        else
          (if Nat.blt j 15 then
            ⟨79228162514264516159378835695, 5, true⟩
          else
            ⟨79228162514264526620585125733, 5, true⟩))))
  else
    (if Nat.blt j 24 then
      (if Nat.blt j 20 then
        (if Nat.blt j 18 then
          (if Nat.blt j 17 then
            ⟨79228162514264536626408716766, 5, true⟩
          else
            ⟨79228162514264546152744703357, 5, true⟩)
        else
          (if Nat.blt j 19 then
            ⟨79228162514264555176643307706, 5, true⟩
          else
            ⟨79228162514264563676365167674, 5, true⟩))
      else
        (if Nat.blt j 22 then
          (if Nat.blt j 21 then
            ⟨79228162514264571631433708813, 5, true⟩
          else
            ⟨79228162514264579022684474226, 5, true⟩)
        else
          (if Nat.blt j 23 then
            ⟨79228162514264585832311293422, 5, true⟩
          else
            ⟨79228162514264592043909178940, 5, true⟩)))
    else
      (if Nat.blt j 28 then
        (if Nat.blt j 26 then
          (if Nat.blt j 25 then
            ⟨79228162514264597642513847402, 5, true⟩
          else
            ⟨79228162514264602614637769783, 5, true⟩)
        else
          (if Nat.blt j 27 then
            ⟨79228162514264606948302664047, 5, true⟩
          else
            ⟨79228162514264610633068351879, 5, true⟩))
      else
        (if Nat.blt j 30 then
          (if Nat.blt j 29 then
            ⟨79228162514264613660057909990, 5, true⟩
          else
            ⟨79228162514264616021979055401, 5, true⟩)
        else
          (if Nat.blt j 31 then
            ⟨79228162514264617713141713193, 5, true⟩
          else
            (if Nat.blt j 32 then
              ⟨79228162514264618729471724396, 5, true⟩
            else
              ⟨79228162514264619068520660992, 5, true⟩))))))

def cosTab (j : Nat) : B48 :=
  (if Nat.blt j 16 then
    (if Nat.blt j 8 then
      (if Nat.blt j 4 then
        (if Nat.blt j 2 then
          (if Nat.blt j 1 then
            ⟨79228162514264619068520660992, 4, true⟩
          else
            ⟨79228162514264618729471724396, 5, true⟩)
        else
          (if Nat.blt j 3 then
            ⟨79228162514264617713141713193, 5, true⟩
          else
            ⟨79228162514264616021979055401, 5, true⟩))
      else
        (if Nat.blt j 6 then
          (if Nat.blt j 5 then
            ⟨79228162514264613660057909990, 5, true⟩
          else
            ⟨79228162514264610633068351879, 5, true⟩)
        else
          (if Nat.blt j 7 then
            ⟨79228162514264606948302664047, 5, true⟩
          else
            ⟨79228162514264602614637769783, 5, true⟩)))
    else
      (if Nat.blt j 12 then
        (if Nat.blt j 10 then
          (if Nat.blt j 9 then
            ⟨79228162514264597642513847402, 5, true⟩
          else
            ⟨79228162514264592043909178940, 5, true⟩)
        else
          (if Nat.blt j 11 then
            ⟨79228162514264585832311293422, 5, true⟩
          else
            ⟨79228162514264579022684474226, 5, true⟩))
      else
        (if Nat.blt j 14 then
          (if Nat.blt j 13 then
            ⟨79228162514264571631433708813, 5, true⟩
          else
            ⟨79228162514264563676365167674, 5, true⟩)
        else
          (if Nat.blt j 15 then
            ⟨79228162514264555176643307706, 5, true⟩
          else
            ⟨79228162514264546152744703357, 5, true⟩))))
  else
    (if Nat.blt j 24 then
      (if Nat.blt j 20 then
        (if Nat.blt j 18 then
          (if Nat.blt j 17 then
            ⟨79228162514264536626408716766, 5, true⟩
          else
            ⟨79228162514264526620585125733, 5, true⟩)
        else
          (if Nat.blt j 19 then
            ⟨79228162514264516159378835695, 5, true⟩
          else
            ⟨79228162514264505267991808898, 5, true⟩))
      else
        (if Nat.blt j 22 then
          (if Nat.blt j 21 then
            ⟨79228162514264493972662350662, 5, true⟩
          else
            ⟨79228162514264482300601899007, 5, true⟩)
        else
          (if Nat.blt j 23 then
            ⟨79228162514264470279929469913, 5, true⟩
          else
            ⟨79228162514264457939603916147, 5, true⟩)))
    else
      (if Nat.blt j 28 then
        (if Nat.blt j 26 then
          (if Nat.blt j 25 then
            ⟨79228162514264445309354162854, 5, true⟩
          else
            ⟨79228162514264432419607587967, 5, true⟩)
        else
          (if Nat.blt j 27 then
            ⟨79228162514264419301416719996, 5, true⟩
          else
            ⟨79228162514264405986384429758, 5, true⟩))
      else
        (if Nat.blt j 30 then
          (if Nat.blt j 29 then
            ⟨79228162514264392506587796300, 5, true⟩
          else
            ⟨79228162514264378894500830402, 5, true⟩)
        else
          (if Nat.blt j 31 then
            ⟨79228162514264365182916241844, 5, true⟩
          else
            (if Nat.blt j 32 then
              ⟨79228162514264351404866438892, 5, true⟩
            else
              ⟨79228162514264337593543950336, 5, true⟩))))))

def sinCosHintJ (a : B48) : Nat :=
  let raw := Nat.shiftRight (Nat.add (Nat.mul (Nat.sub a.M cO) hintMulSin64) cHalf96) 96
  natMin raw 32

/-- Simultaneous `(sin x, cos x)` for `x ∈ [0, π/2]` via 33-entry table + deg-5/6 Taylor. -/
def sinCos01 (a : B48) : B48 × B48 :=
  if !a.ok then (⟨0, 0, false⟩, ⟨0, 0, false⟩)
  else
    let j := sinCosHintJ a
    let h := sub a (mul (ofNat j) piDiv64)
    let h2 := sq h
    let sh0 := mul h (add one (mul h2 (add (neg inv6) (mul h2 inv120))))
    let ch0 := add one (mul h2 (add (neg half) (mul h2 (add inv24 (mul h2 (neg inv720))))))
    let (sh, ch) :=
      if and (le negThres0025 h) (le h thres0025) then
        (⟨sh0.M, Nat.add sh0.R 1, sh0.ok⟩, ⟨ch0.M, Nat.add ch0.R 1, ch0.ok⟩)
      else
        let okH := and (le neg05 h) (le h pos05)
        let ah := absMax h
        let ah2 := sq ah
        let ah4 := sq ah2
        let ah7 := mul (mul ah4 ah2) ah
        let ah8 := sq ah4
        let rS := mul ah7 inv5040
        let rC := mul ah8 inv40320
        let padS := Nat.add (Nat.sub rS.M cO) (Nat.add rS.R 1)
        let padC := Nat.add (Nat.sub rC.M cO) (Nat.add rC.R 1)
        (⟨sh0.M, Nat.add sh0.R padS, and okH (and sh0.ok rS.ok)⟩,
         ⟨ch0.M, Nat.add ch0.R padC, and okH (and ch0.ok rC.ok)⟩)
    let sj := sinTab j
    let cj := cosTab j
    (inter (add (mul sj ch) (mul cj sh)) unitSym,
     inter (sub (mul cj ch) (mul sj sh)) unitSym)

/-! ## Table-Driven `Phi` (`65`-entry Hermite-Taylor on `[0, 4]` + 4-term asymp + tail) -/

def erfTab (j : Nat) : B48 :=
  (if Nat.blt j 32 then
    (if Nat.blt j 16 then
      (if Nat.blt j 8 then
        (if Nat.blt j 4 then
          (if Nat.blt j 2 then
            (if Nat.blt j 1 then
              ⟨79228162514264337593543950336, 4, true⟩
            else
              ⟨79228162514264357418383239430, 5, true⟩)
          else
            (if Nat.blt j 3 then
              ⟨79228162514264377089044428919, 5, true⟩
            else
              ⟨79228162514264396454937230410, 5, true⟩))
        else
          (if Nat.blt j 6 then
            (if Nat.blt j 5 then
              ⟨79228162514264415372508187480, 5, true⟩
            else
              ⟨79228162514264433708419612617, 5, true⟩)
          else
            (if Nat.blt j 7 then
              ⟨79228162514264451342341621885, 5, true⟩
            else
              ⟨79228162514264468169260906665, 5, true⟩)))
      else
        (if Nat.blt j 12 then
          (if Nat.blt j 10 then
            (if Nat.blt j 9 then
              ⟨79228162514264484101234935663, 5, true⟩
            else
              ⟨79228162514264499068548265708, 5, true⟩)
          else
            (if Nat.blt j 11 then
              ⟨79228162514264513020256749450, 5, true⟩
            else
              ⟨79228162514264525924133853653, 5, true⟩))
        else
          (if Nat.blt j 14 then
            (if Nat.blt j 13 then
              ⟨79228162514264537766059370611, 5, true⟩
            else
              ⟨79228162514264548548913097732, 5, true⟩)
          else
            (if Nat.blt j 15 then
              ⟨79228162514264558291053501566, 5, true⟩
            else
              ⟨79228162514264567024473298293, 5, true⟩))))
    else
      (if Nat.blt j 24 then
        (if Nat.blt j 20 then
          (if Nat.blt j 18 then
            (if Nat.blt j 17 then
              ⟨79228162514264574792730019908, 5, true⟩
            else
              ⟨79228162514264581648750146321, 5, true⟩)
          else
            (if Nat.blt j 19 then
              ⟨79228162514264587652600778595, 5, true⟩
            else
              ⟨79228162514264592869313904274, 5, true⟩))
        else
          (if Nat.blt j 22 then
            (if Nat.blt j 21 then
              ⟨79228162514264597366836057584, 5, true⟩
            else
              ⟨79228162514264601214161705156, 5, true⟩)
          else
            (if Nat.blt j 23 then
              ⟨79228162514264604479693104416, 5, true⟩
            else
              ⟨79228162514264607229853730270, 5, true⟩)))
      else
        (if Nat.blt j 28 then
          (if Nat.blt j 26 then
            (if Nat.blt j 25 then
              ⟨79228162514264609527967554519, 5, true⟩
            else
              ⟨79228162514264611433403217972, 5, true⟩)
          else
            (if Nat.blt j 27 then
              ⟨79228162514264613000970976748, 5, true⟩
            else
              ⟨79228162514264614280551537692, 5, true⟩))
        else
          (if Nat.blt j 30 then
            (if Nat.blt j 29 then
              ⟨79228162514264615316929627819, 5, true⟩
            else
              ⟨79228162514264616149801298072, 5, true⟩)
          else
            (if Nat.blt j 31 then
              ⟨79228162514264616813922330235, 5, true⟩
            else
              ⟨79228162514264617339365384156, 5, true⟩)))))
  else
    (if Nat.blt j 48 then
      (if Nat.blt j 40 then
        (if Nat.blt j 36 then
          (if Nat.blt j 34 then
            (if Nat.blt j 33 then
              ⟨79228162514264617751855316143, 5, true⟩
            else
              ⟨79228162514264618073155020830, 5, true⟩)
          else
            (if Nat.blt j 35 then
              ⟨79228162514264618321477808842, 5, true⟩
            else
              ⟨79228162514264618511906376140, 5, true⟩))
        else
          (if Nat.blt j 38 then
            (if Nat.blt j 37 then
              ⟨79228162514264618656802543822, 5, true⟩
            else
              ⟨79228162514264618766195906500, 5, true⟩)
          else
            (if Nat.blt j 39 then
              ⟨79228162514264618848143144345, 5, true⟩
            else
              ⟨79228162514264618909052911603, 5, true⟩)))
      else
        (if Nat.blt j 44 then
          (if Nat.blt j 42 then
            (if Nat.blt j 41 then
              ⟨79228162514264618953973851359, 5, true⟩
            else
              ⟨79228162514264618986845387410, 5, true⟩)
          else
            (if Nat.blt j 43 then
              ⟨79228162514264619010712530445, 5, true⟩
            else
              ⟨79228162514264619027907053910, 5, true⟩))
        else
          (if Nat.blt j 46 then
            (if Nat.blt j 45 then
              ⟨79228162514264619040198107807, 5, true⟩
            else
              ⟨79228162514264619048915716521, 5, true⟩)
          else
            (if Nat.blt j 47 then
              ⟨79228162514264619055050721090, 5, true⟩
            else
              ⟨79228162514264619059334644302, 5, true⟩))))
    else
      (if Nat.blt j 56 then
        (if Nat.blt j 52 then
          (if Nat.blt j 50 then
            (if Nat.blt j 49 then
              ⟨79228162514264619062302738864, 5, true⟩
            else
              ⟨79228162514264619064343175235, 5, true⟩)
          else
            (if Nat.blt j 51 then
              ⟨79228162514264619065734977844, 5, true⟩
            else
              ⟨79228162514264619066676957455, 5, true⟩))
        else
          (if Nat.blt j 54 then
            (if Nat.blt j 53 then
              ⟨79228162514264619067309536243, 5, true⟩
            else
              ⟨79228162514264619067731035692, 5, true⟩)
          else
            (if Nat.blt j 55 then
              ⟨79228162514264619068009704694, 5, true⟩
            else
              ⟨79228162514264619068192510329, 5, true⟩)))
      else
        (if Nat.blt j 60 then
          (if Nat.blt j 58 then
            (if Nat.blt j 57 then
              ⟨79228162514264619068311497395, 5, true⟩
            else
              ⟨79228162514264619068388343028, 5, true⟩)
          else
            (if Nat.blt j 59 then
              ⟨79228162514264619068437586413, 5, true⟩
            else
              ⟨79228162514264619068468896614, 5, true⟩))
        else
          (if Nat.blt j 62 then
            (if Nat.blt j 61 then
              ⟨79228162514264619068488649615, 5, true⟩
            else
              ⟨79228162514264619068501014485, 5, true⟩)
          else
            (if Nat.blt j 63 then
              ⟨79228162514264619068508694381, 5, true⟩
            else
              (if Nat.blt j 64 then
                ⟨79228162514264619068513427313, 5, true⟩
              else
                ⟨79228162514264619068516321420, 5, true⟩)))))))

def dErfTab (j : Nat) : B48 :=
  (if Nat.blt j 32 then
    (if Nat.blt j 16 then
      (if Nat.blt j 8 then
        (if Nat.blt j 4 then
          (if Nat.blt j 2 then
            (if Nat.blt j 1 then
              ⟨79228162514264655204043729335, 5, true⟩
            else
              ⟨79228162514264653965797738285, 5, true⟩)
          else
            (if Nat.blt j 3 then
              ⟨79228162514264650279949338267, 5, true⟩
            else
              ⟨79228162514264644232046787801, 5, true⟩))
        else
          (if Nat.blt j 6 then
            (if Nat.blt j 5 then
              ⟨79228162514264635960996329444, 5, true⟩
            else
              ⟨79228162514264625653759077417, 5, true⟩)
          else
            (if Nat.blt j 7 then
              ⟨79228162514264613538328185497, 5, true⟩
            else
              ⟨79228162514264599875354524905, 5, true⟩)))
      else
        (if Nat.blt j 12 then
          (if Nat.blt j 10 then
            (if Nat.blt j 9 then
              ⟨79228162514264584948849889921, 5, true⟩
            else
              ⟨79228162514264569056429386673, 5, true⟩)
          else
            (if Nat.blt j 11 then
              ⟨79228162514264552499557997149, 5, true⟩
            else
              ⟨79228162514264535574241453400, 5, true⟩))
        else
          (if Nat.blt j 14 then
            (if Nat.blt j 13 then
              ⟨79228162514264518562551678614, 5, true⟩
            else
              ⟨79228162514264501725307018042, 5, true⟩)
          else
            (if Nat.blt j 15 then
              ⟨79228162514264485296143352413, 5, true⟩
            else
              ⟨79228162514264469477120634622, 5, true⟩))))
    else
      (if Nat.blt j 24 then
        (if Nat.blt j 20 then
          (if Nat.blt j 18 then
            (if Nat.blt j 17 then
              ⟨79228162514264454435917119217, 5, true⟩
            else
              ⟨79228162514264440304576746316, 5, true⟩)
          else
            (if Nat.blt j 19 then
              ⟨79228162514264427179699006948, 5, true⟩
            else
              ⟨79228162514264415123899065933, 5, true⟩))
        else
          (if Nat.blt j 22 then
            (if Nat.blt j 21 then
              ⟨79228162514264404168321382765, 5, true⟩
            else
              ⟨79228162514264394315963470690, 5, true⟩)
          else
            (if Nat.blt j 23 then
              ⟨79228162514264385545557281462, 5, true⟩
            else
              ⟨79228162514264377815762315027, 5, true⟩)))
      else
        (if Nat.blt j 28 then
          (if Nat.blt j 26 then
            (if Nat.blt j 25 then
              ⟨79228162514264371069444339749, 5, true⟩
            else
              ⟨79228162514264365237843401577, 5, true⟩)
          else
            (if Nat.blt j 27 then
              ⟨79228162514264360244471184551, 5, true⟩
            else
              ⟨79228162514264356008617402154, 5, true⟩))
        else
          (if Nat.blt j 30 then
            (if Nat.blt j 29 then
              ⟨79228162514264352448384700680, 5, true⟩
            else
              ⟨79228162514264349483208988564, 5, true⟩)
          else
            (if Nat.blt j 31 then
              ⟨79228162514264347035855224782, 5, true⟩
            else
              ⟨79228162514264345033906210814, 5, true⟩)))))
  else
    (if Nat.blt j 48 then
      (if Nat.blt j 40 then
        (if Nat.blt j 36 then
          (if Nat.blt j 34 then
            (if Nat.blt j 33 then
              ⟨79228162514264343410783171559, 5, true⟩
            else
              ⟨79228162514264342106351780685, 5, true⟩)
          else
            (if Nat.blt j 35 then
              ⟨79228162514264341067176145346, 5, true⟩
            else
              ⟨79228162514264340246486814427, 5, true⟩))
        else
          (if Nat.blt j 38 then
            (if Nat.blt j 37 then
              ⟨79228162514264339603928030719, 5, true⟩
            else
              ⟨79228162514264339105145229288, 5, true⟩)
          else
            (if Nat.blt j 39 then
              ⟨79228162514264338721267213141, 5, true⟩
            else
              ⟨79228162514264338428329460307, 5, true⟩)))
      else
        (if Nat.blt j 44 then
          (if Nat.blt j 42 then
            (if Nat.blt j 41 then
              ⟨79228162514264338206676453344, 5, true⟩
            else
              ⟨79228162514264338040372434910, 5, true⟩)
          else
            (if Nat.blt j 43 then
              ⟨79228162514264337916642074661, 5, true⟩
            else
              ⟨79228162514264337825355514352, 5, true⟩))
        else
          (if Nat.blt j 46 then
            (if Nat.blt j 45 then
              ⟨79228162514264337758566324808, 5, true⟩
            else
              ⟨79228162514264337710106124862, 5, true⟩)
          else
            (if Nat.blt j 47 then
              ⟨79228162514264337675235949495, 5, true⟩
            else
              ⟨79228162514264337650351817217, 5, true⟩))))
    else
      (if Nat.blt j 56 then
        (if Nat.blt j 52 then
          (if Nat.blt j 50 then
            (if Nat.blt j 49 then
              ⟨79228162514264337632740199890, 5, true⟩
            else
              ⟨79228162514264337620378086583, 5, true⟩)
          else
            (if Nat.blt j 51 then
              ⟨79228162514264337611771899191, 5, true⟩
            else
              ⟨79228162514264337605829513144, 5, true⟩))
        else
          (if Nat.blt j 54 then
            (if Nat.blt j 53 then
              ⟨79228162514264337601759930576, 5, true⟩
            else
              ⟨79228162514264337598995635785, 5, true⟩)
          else
            (if Nat.blt j 55 then
              ⟨79228162514264337597133246281, 5, true⟩
            else
              ⟨79228162514264337595888691030, 5, true⟩)))
      else
        (if Nat.blt j 60 then
          (if Nat.blt j 58 then
            (if Nat.blt j 57 then
              ⟨79228162514264337595063753862, 5, true⟩
            else
              ⟨79228162514264337594521383677, 5, true⟩)
          else
            (if Nat.blt j 59 then
              ⟨79228162514264337594167676447, 5, true⟩
            else
              ⟨79228162514264337593938869105, 5, true⟩))
        else
          (if Nat.blt j 62 then
            (if Nat.blt j 61 then
              ⟨79228162514264337593792051441, 5, true⟩
            else
              ⟨79228162514264337593698602748, 5, true⟩)
          else
            (if Nat.blt j 63 then
              ⟨79228162514264337593639601833, 5, true⟩
            else
              (if Nat.blt j 64 then
                ⟨79228162514264337593602649771, 5, true⟩
              else
                ⟨79228162514264337593579692689, 5, true⟩)))))))

/-- Hermite-Taylor `erfc(p)` for `p ≥ 0` on a radius-0 (or tiny) ball:
* `p ≤ 4`: `j = min(64, round(16 p))`, `p_j = j/16`, `h = p - p_j`, deg-7 Hermite Taylor
  using `(k+1) c_{k+1} = -2 p_j c_k - 2 c_{k-1}` and global bound `|w_7(t)| ≤ 1` (`rem ≤ |h|^8`).
* `4 < p < 6`: 4-term alternating asymptotic bracket `[S_4, S_5]` for `erfc(p)`.
* `p ≥ 6`: `erfc(p) ∈ [0, 2^-48]`. -/
def erfcNonnegPt (p : B48) : B48 :=
  if !nonneg p then ⟨0, 0, false⟩
  else if le six p then
    fromNonnegBounds 0 1 p.ok
  else if le p four then
    let raw := Nat.shiftRight (Nat.add (Nat.shiftLeft (Nat.sub p.M cO) 4) (Nat.shiftRight cS 1)) 48
    let j := natMin raw 64
    let pj : B48 := ⟨Nat.add cO (Nat.shiftLeft j 44), 0, true⟩
    let h := sub p pj
    let twoPj := scalePow2 pj 1
    let c0 := one
    let c1 := neg twoPj
    let c2 := neg (add (mul pj c1) c0)
    let c3 := mul inv3 (neg (add (mul twoPj c2) (scalePow2 c1 1)))
    let c4 := scalePow2 (neg (add (mul twoPj c3) (scalePow2 c2 1))) (-2)
    let c5 := mul inv5 (neg (add (mul twoPj c4) (scalePow2 c3 1)))
    let c6 := mul inv6 (neg (add (mul twoPj c5) (scalePow2 c4 1)))
    let poly := mul h (add c0 (mul h (add (scalePow2 c1 (-1)) (mul h (add (mul c2 inv3)
      (mul h (add (scalePow2 c3 (-2)) (mul h (add (mul c4 inv5)
        (mul h (add (mul c5 inv6) (mul h (mul c6 inv7)))))))))))))
    let erfVal0 := add (erfTab j) (mul (dErfTab j) poly)
    let erfVal : B48 :=
      if and (le negThres1_32 h) (le h thres1_32) then
        ⟨erfVal0.M, Nat.add erfVal0.R 256, erfVal0.ok⟩
      else
        let ah := absMax h
        let ah2 := sq ah
        let ah4 := sq ah2
        let ah8 := sq ah4
        let pad := Nat.add (Nat.sub ah8.M cO) (Nat.add ah8.R 1)
        ⟨erfVal0.M, Nat.add erfVal0.R pad, and erfVal0.ok ah8.ok⟩
    inter (sub one erfVal) unitPos
  else if pos p then
    let p2 := sq p
    let z := inv (scalePow2 p2 1)
    let s4 := sub one (mul z (sub one (mul z (sub three (mul (ofNat 15) z)))))
    let s5 := sub one (mul z (sub one (mul z (sub three (mul z (sub (ofNat 15) (mul (ofNat 105) z)))))))
    let pref := mul (expPt (neg p2)) (div invSqrtPi p)
    inter (mul pref (hull s4 s5)) unitPos
  else
    ⟨unitPos.M, unitPos.R, p.ok⟩

def erfcPt (a : B48) : B48 :=
  if !a.ok then ⟨0, 0, false⟩
  else if nonneg a then erfcNonnegPt a
  else if le a zero then sub two (erfcNonnegPt (neg a))
  else hull (erfcNonnegPt (upperBall a)) (sub two (erfcNonnegPt (neg (lowerBall a))))

def erfc (a : B48) : B48 :=
  if !a.ok then ⟨0, 0, false⟩
  else if Nat.ble a.R (Nat.shiftLeft 1 40) then erfcPt a
  else hull (erfcPt (upperBall a)) (erfcPt (lowerBall a))

/-- Fast standard normal CDF `Φ(x) = (1/2) erfc(-x / √2)`. -/
def Phi (a : B48) : B48 :=
  scalePow2 (erfc (neg (mul a invSqrt2))) (-1)

/-- Fast standard normal PDF `φ(x) = (1 / √(2π)) exp(-x² / 2)`. -/
def gaussPdf (a : B48) : B48 :=
  mul invSqrt2Pi (exp (neg (scalePow2 (sq a) (-1))))

/-! ## 2D First-Order Affine Arithmetic `Aff2` over `B48`

Represents `f(x_0 + t·dx, y_0 + t·dy)` for `t ∈ [0, 1]`, `|dx| ≤ rx`, `|dy| ≤ ry` via:
`f(x_0 + t·dx, y_0 + t·dy) ∈ c + t·(gx·dx + gy·dy) + [-e, e]`, where `0 ≤ e`. -/
structure Aff2 where
  c  : B48
  gx : B48
  gy : B48
  e  : B48
  deriving Repr, DecidableEq

namespace Aff2

def const (v : B48) : Aff2 := ⟨v, zero, zero, zero⟩
def varX (x0 : B48) : Aff2 := ⟨x0, one, zero, zero⟩
def varY (y0 : B48) : Aff2 := ⟨y0, zero, one, zero⟩

def linRad (a : Aff2) (rx ry : B48) : B48 :=
  upperBall (B48.add (B48.mul (absMax a.gx) rx) (B48.mul (absMax a.gy) ry))

def totRad (a : Aff2) (rx ry : B48) : B48 :=
  upperBall (B48.add (linRad a rx ry) a.e)

def toBall (a : Aff2) (rx ry : B48) : B48 :=
  let tr := totRad a rx ry
  let rAdd := Nat.add (Nat.sub tr.M cO) tr.R
  ⟨a.c.M, Nat.add a.c.R rAdd, and a.c.ok tr.ok⟩

def add (a b : Aff2) : Aff2 :=
  ⟨B48.add a.c b.c, B48.add a.gx b.gx, B48.add a.gy b.gy, upperBall (B48.add a.e b.e)⟩

def neg (a : Aff2) : Aff2 :=
  ⟨B48.neg a.c, B48.neg a.gx, B48.neg a.gy, a.e⟩

def sub (a b : Aff2) : Aff2 :=
  add a (neg b)

def addConst (a : Aff2) (k : B48) : Aff2 :=
  ⟨B48.add a.c k, a.gx, a.gy, a.e⟩

def scale (k : B48) (a : Aff2) : Aff2 :=
  ⟨B48.mul k a.c, B48.mul k a.gx, B48.mul k a.gy, upperBall (B48.mul (absMax k) a.e)⟩

def mul (rx ry : B48) (a b : Aff2) : Aff2 :=
  let L1 := linRad a rx ry
  let L2 := linRad b rx ry
  let t1 := B48.mul a.e (B48.add (absMax b.c) (B48.add L2 b.e))
  let t2 := B48.mul b.e (B48.add (absMax a.c) L1)
  let t3 := B48.mul L1 L2
  ⟨B48.mul a.c b.c,
   B48.add (B48.mul a.c b.gx) (B48.mul b.c a.gx),
   B48.add (B48.mul a.c b.gy) (B48.mul b.c a.gy),
   upperBall (B48.add (B48.add t1 t2) t3)⟩

def sq (rx ry : B48) (a : Aff2) : Aff2 :=
  let L := linRad a rx ry
  let R := upperBall (B48.add L a.e)
  let twoC := scalePow2 a.c 1
  let eNew := upperBall (B48.add (B48.mul (absMax twoC) a.e) (B48.sq R))
  ⟨B48.sq a.c, B48.mul twoC a.gx, B48.mul twoC a.gy, eNew⟩

def inv (rx ry : B48) (a : Aff2) : Aff2 :=
  let R := totRad a rx ry
  let absCLo : B48 := ⟨Nat.add cO (Nat.sub (am a.c) a.c.R), 0, a.c.ok⟩
  let lo := B48.sub absCLo R
  if !pos lo then ⟨⟨0, 0, false⟩, zero, zero, zero⟩
  else
    let ic := B48.inv a.c
    let d1 := B48.neg (B48.sq ic)
    let lo3 := B48.mul (B48.sq lo) lo
    let eNew := upperBall (B48.add (B48.mul (absMax d1) a.e) (B48.div (B48.sq R) lo3))
    ⟨ic, B48.mul d1 a.gx, B48.mul d1 a.gy, eNew⟩

def sqrt (rx ry : B48) (a : Aff2) : Aff2 :=
  let R := totRad a rx ry
  let lo := B48.sub (lowerBall a.c) R
  if !pos lo then ⟨⟨0, 0, false⟩, zero, zero, zero⟩
  else
    let sc := B48.sqrt a.c
    let d1 := B48.inv (scalePow2 sc 1)
    let denom := scalePow2 (B48.mul lo (B48.sqrt lo)) 3
    let eNew := upperBall (B48.add (B48.mul (absMax d1) a.e) (B48.div (B48.sq R) denom))
    ⟨sc, B48.mul d1 a.gx, B48.mul d1 a.gy, eNew⟩

def exp (rx ry : B48) (a : Aff2) : Aff2 :=
  let R := totRad a rx ry
  let ec := B48.exp a.c
  let eHi := B48.exp (B48.add (upperBall a.c) R)
  let eNew := upperBall (B48.add (B48.mul (absMax ec) a.e) (scalePow2 (B48.mul eHi (B48.sq R)) (-1)))
  ⟨ec, B48.mul ec a.gx, B48.mul ec a.gy, eNew⟩

end Aff2

end B48
end YuQ9.Ell


