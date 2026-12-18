-- Prove2me | Definitions.hex_c6.hex_a6.Def_YuQ9_Ell_SOSChannelEval
-- name    : YuQ9_Ell_SOSChannelEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T06:10:18.512669+00:00
-- url     : https://prove2.me/theorems/c6a68970-8d1e-5052-a7b0-f3ebb30a610c
-- title:
--   YuQ9.Ell.SOSChannelEval: verbatim lift of upstream YuQ9/Ell/SOSChannelEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Ell/SOSChannelEval.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 92 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1933-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_4e.hex_f1.Def_YuQ9_E710

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.SOSChannelEval`: Pure-Kernel Multi-Atom & Multi-Channel SOS Bound Verifier

Pure Lean 4 `Init` + `PolySOSEval` + `SqrtIdealSOSEval` (ZERO Mathlib imports!) so all
multi-atom 1D and 2D channel upper bounds run at full GMP speed under `decide +kernel`.

Supports an arbitrary finite envelope of certified 4D SOS polynomials (`polyCerts : List PolySOSCertKron`
and `sqrtCerts : List SqrtSOSCertKron`) closed under all 4 dihedral symmetries (`orig`, `swap`,
`dual`, `dualSwap`) and the Fréchet floor (`max 0 (a + b - 1)`):

1. **Exact rational helper (`QVal`)** and integer sqrt-interval enclosures (`checkSqrtEnc`,
   `checkSqrtIccEnc`).
2. **Unified 1D lower-bound polynomial builder (`atomLowerPoly1D`)** across all 10 `AtomRef`
   orientations and 3 variable modes (`linAlpha`: `t = α`, `sqrtAlpha`: `t = √α`,
   `sqrtOneSub`: `t = √(1 - α)`).
3. **Piecewise multi-atom 1D verifier (`checkU1DEnv`)**: certifies
   `U_Phi Φ_env τ μ_hi ≤ U_cert`, covering all 4 single-function interior channels
   (`b`, `1 - b`, `u`, `v`) and the plain `f`-channel (`μ = 1/2`).
4. **Universal `β`-sliced 1D branch verifier (`checkBranchSliced`)**: certifies
   `∀ β ∈ [B_lo, B_hi], U_branch wa wb Φ_env τ β ≤ U_br` for arbitrary mixed `Poly` + `Sqrt`
   multi-atom envelopes using coordinatewise monotonicity of `Φ_env`.
5. **Exact 2D de Casteljau Bernstein branch verifier (`BTree2D`, `checkPoly2DNonnegIcc`,
   `checkBranch2DPoly`)**: certifies `∀ β ∈ [B_lo, B_hi], U_branch wa wb Φ_env τ β ≤ U_br`
   directly in `(β, α)` for `Poly` / Fréchet atoms with zero `β`-monotonicity loss.
6. **Complete 5-channel wrapper (`ChannelKind`, `checkChannelEnv`)**: dispatches directly to
   `b`, `1 - b`, `u`, `v`, and quarter-weighted 4-hinge `f` (`min (U_Phi(1/2)) (U_br1 + U_br2)`).
-/

namespace YuQ9.Ell.SOSChannelEval

open YuQ9.Ell.PolySOSEval YuQ9.Ell.SqrtIdealSOSEval

/-! ## 1. Exact Rationals (`QVal`) and Sqrt Interval Enclosures -/

/-- Exact rational `num / den` (`den > 0`). -/
structure QVal where
  num : Int
  den : Nat
  deriving Repr, DecidableEq

def qValid (q : QVal) : Bool := Nat.blt 0 q.den

def qNonneg (q : QVal) : Bool := band (qValid q) (intNonneg q.num)

def qLe (a b : QVal) : Bool :=
  band (qValid a) (band (qValid b) (intLe (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)))

def qEq (a b : QVal) : Bool :=
  band (qValid a) (band (qValid b) (intEq (a.num * Int.ofNat b.den) (b.num * Int.ofNat a.den)))

/-- Check `0 ≤ cLo ≤ cHi` and `(cLo/cDen)² ≤ xNum/xDen ≤ (cHi/cDen)²` in exact integers. -/
def checkSqrtEnc (xNum : Int) (xDen : Nat) (cLo cHi : Int) (cDen : Nat) : Bool :=
  let xDenI := Int.ofNat xDen
  let cDenI := Int.ofNat cDen
  let cDen2 := cDenI * cDenI
  band (Nat.blt 0 xDen)
    (band (Nat.blt 0 cDen)
      (band (intNonneg xNum)
        (band (intNonneg cLo)
          (band (intLe cLo cHi)
            (band (intLe (cLo * cLo * xDenI) (xNum * cDen2))
              (intLe (xNum * cDen2) (cHi * cHi * xDenI)))))))

/-- Check `0 ≤ vLo < vHi` and `∀ α ∈ [aLo/segDen, aHi/segDen], √α ∈ [vLo/vDen, vHi/vDen]`. -/
def checkSqrtIccEnc (aLo aHi : Int) (segDen : Nat) (vLo vHi : Int) (vDen : Nat) : Bool :=
  let sDenI := Int.ofNat segDen
  let vDenI := Int.ofNat vDen
  let vDen2 := vDenI * vDenI
  band (Nat.blt 0 segDen)
    (band (Nat.blt 0 vDen)
      (band (intNonneg aLo)
        (band (intLe aLo aHi)
          (band (intNonneg vLo)
            (band (intLt vLo vHi)
              (band (intLe (vLo * vLo * sDenI) (aLo * vDen2))
                (intLe (aHi * vDen2) (vHi * vHi * sDenI))))))))

/-! ## 2. Envelope Atom References & 1D Polynomial Helpers -/

/-- Selector for an atom lower-bounding the dihedral multi-atom envelope `Φ_env(a, b)`. -/
inductive AtomRef where
  | zero
  | frechet
  | polyOrig (idx : Nat)
  | polySwap (idx : Nat)
  | polyDual (idx : Nat)
  | polyDualSwap (idx : Nat)
  | sqrtOrig (idx : Nat)
  | sqrtSwap (idx : Nat)
  | sqrtDual (idx : Nat)
  | sqrtDualSwap (idx : Nat)
  deriving Repr, DecidableEq

/-- Variable parameterization on an `α`-segment `[aLo/segDen, aHi/segDen] ⊆ [0, 1]`. -/
inductive VarMode where
  | linAlpha    -- t = α
  | sqrtAlpha   -- t = √α
  | sqrtOneSub  -- t = √(1 - α)
  deriving Repr, DecidableEq

/-- Swap `(i, j, c) ↦ (j, i, c)` in a 2D polynomial term list. -/
def swapPTerms (pTerms : List (Nat × Nat × Int)) : List (Nat × Nat × Int) :=
  pTerms.map fun (i, j, c) => (j, i, c)

/-- Strict `polySubAffine` forcing intermediate `List Int` via `withIntList` (avoids `2^deg` thunk blowup!). -/
def polySubAffineS (lo span den : Int) : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: rest =>
    withIntList (polySubAffineS lo span den rest) fun sub =>
      polyAdd [withInt (intPow den rest.length * c) id] (polyMulLin lo span sub)

theorem polySubAffineS_eq (lo span den : Int) (p : List Int) :
    polySubAffineS lo span den p = polySubAffine lo span den p := by
  induction p with
  | nil => rfl
  | cons c rest ih =>
    cases rest with
    | nil => rfl
    | cons r2 rs =>
      unfold polySubAffineS polySubAffine
      rw [withIntList_eq, ih]

/-- Strict `monToBern` forcing `scaleMonForBern` via `withIntList`. -/
def monToBernS (a : List Int) : List Int :=
  match a with
  | [] => []
  | _ :: rest =>
    let d := rest.length
    let L := lcmChoose d
    withIntList (scaleMonForBern d L 0 a) fun w =>
      monToBernRows w 0 (d + 1)

theorem monToBernS_eq (a : List Int) : monToBernS a = monToBern a := by
  cases a with
  | nil => rfl
  | cons c rest =>
    unfold monToBernS monToBern
    dsimp only
    rw [withIntList_eq]

/-- Strict `dcLeftGo` forcing each `dcStep` row via `withIntList` (eliminates `2^deg` lazy blowup!). -/
def dcLeftGoS : Nat → List Int → List Int
  | 0, b => match b with | a :: _ => [a] | [] => []
  | k + 1, b =>
    match b with
    | a :: _ =>
      withInt (pow2Int (k + 1) * a) fun h =>
        withIntList (dcStep b) fun s =>
          h :: dcLeftGoS k s
    | [] => []

theorem dcLeftGoS_eq (k : Nat) (b : List Int) : dcLeftGoS k b = dcLeftGo k b := by
  induction k generalizing b with
  | zero => rfl
  | succ m ih =>
    cases b with
    | nil => rfl
    | cons a rest =>
      unfold dcLeftGoS dcLeftGo
      simp only [withInt_eq, withIntList_eq, ih]

def dcLeftS (b : List Int) : List Int :=
  match b with
  | [] => []
  | _ :: rest => dcLeftGoS rest.length b

theorem dcLeftS_eq (b : List Int) : dcLeftS b = dcLeft b := by
  cases b with
  | nil => rfl
  | cons a rest => exact dcLeftGoS_eq rest.length (a :: rest)

def dcRightS (b : List Int) : List Int :=
  (dcLeftS b.reverse).reverse

theorem dcRightS_eq (b : List Int) : dcRightS b = dcRight b := by
  unfold dcRightS dcRight
  rw [dcLeftS_eq]

def checkBTreeS (b : List Int) : BTree → Bool
  | .leaf => allIntNonneg b
  | .split l r =>
    withIntList (dcLeftS b) fun bl =>
      band (checkBTreeS bl l) (withIntList (dcRightS b) fun br => checkBTreeS br r)

theorem checkBTreeS_eq (b : List Int) (tr : BTree) : checkBTreeS b tr = checkBTree b tr := by
  induction tr generalizing b with
  | leaf => rfl
  | split l r ihl ihr =>
    unfold checkBTreeS checkBTree
    rw [dcLeftS_eq, withIntList_eq, withIntList_eq, ihl, dcRightS_eq, withIntList_eq, withIntList_eq, ihr]

/-- Strict `checkPolyNonnegIcc` using `polySubAffineS`, `monToBernS`, and `checkBTreeS`. -/
def checkPolyNonnegIccS (lo hi : Int) (den : Nat) (p : List Int) (tr : BTree) : Bool :=
  band (Nat.blt 0 den)
    (withIntList p fun p' =>
      withIntList (polySubAffineS lo (hi - lo) (Int.ofNat den) p') fun sub =>
        withIntList (monToBernS sub) fun b =>
          checkBTreeS b tr)

theorem checkPolyNonnegIccS_eq (lo hi : Int) (den : Nat) (p : List Int) (tr : BTree) :
    checkPolyNonnegIccS lo hi den p tr = checkPolyNonnegIcc lo hi den p tr := by
  unfold checkPolyNonnegIccS checkPolyNonnegIcc checkPolyNonneg01
  rw [withIntList_eq, polySubAffineS_eq, withIntList_eq, withIntList_eq, monToBernS_eq,
      withIntList_eq, withIntList_eq, checkBTreeS_eq]

/-- Substitute `α = t²` into `p(α)`: `[a₀, a₁, a₂, ...] ↦ [a₀, 0, a₁, 0, a₂, ...]`. -/
def polySubstSq : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: rest => a :: 0 :: polySubstSq rest

/-- Convert an `α`-polynomial `p(α)` to the chosen `VarMode` (`α`, `v²`, or `1 - w²`). -/
def polyToMode (mode : VarMode) (p : List Int) : List Int :=
  match mode with
  | .linAlpha => p
  | .sqrtAlpha => polySubstSq p
  | .sqrtOneSub => polySubstSq (polySubAffine 1 (-1) 1 p)

/-- Slice a `PolySOS` polynomial `P(2a - 1, y)` at `a = aNum / aDen`, returning integer
coefficients in `y` scaled by `aDen^deg`. -/
def polySliceAtA (aNum : Int) (aDen deg : Nat) (pTerms : List (Nat × Nat × Int)) :
    List Int × Bool :=
  let aDenI := Int.ofNat aDen
  let x0Num := 2 * aNum - aDenI
  pTerms.foldl (fun (acc, ok) (i, j, c) =>
    if !ok then (acc, false)
    else if Nat.blt deg i || Nat.blt deg j then (acc, false)
    else
      let term := withInt (c * intPow x0Num i * intPow aDenI (deg - i)) id
      (addAtList j term acc, true)) (zerosList (deg + 1), true)

/-- Fetch the `idx`-th element of a list safely (`Option`). -/
def getOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => getOpt xs k

/-- Optional sqrt-enclosure parameter `(cLo, cHi, cDen)` needed when `atom` is a `sqrt*` variant. -/
structure AtomHint where
  atom : AtomRef
  cLo : Int := 0
  cHi : Int := 1
  cDen : Nat := 1
  deriving Repr, DecidableEq

/-- Build an exact integer polynomial `p(t)` and positive scale `S > 0` such that
`evalPoly1 p t ≤ S * evalAtom(aNum / aDen, α)` whenever `t` is the `VarMode` coordinate of `α ∈ [0, 1]`.
Note: `sqrtOrig`/`sqrtSwap` require `mode = .sqrtAlpha`; `sqrtDual`/`sqrtDualSwap` require
`mode = .sqrtOneSub`; `zero`/`frechet`/`poly*` work in ALL three `VarMode`s! -/
def atomLowerPoly1D (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (aNum : Int) (aDen : Nat) (mode : VarMode) (hint : AtomHint) :
    List Int × Int × Bool :=
  if !Nat.blt 0 aDen then ([], 1, false)
  else
    let aDenI := Int.ofNat aDen
    match hint.atom with
    | .zero => ([0], 1, true)
    | .frechet =>
      -- `a + α - 1 = ((aNum - aDen) + aDen * α) / aDen`
      (polyToMode mode [aNum - aDenI, aDenI], aDenI, true)
    | .polyOrig idx | .polySwap idx =>
      match getOpt polyCerts idx with
      | none => ([], 1, false)
      | some cert =>
        if !Nat.blt 0 cert.pDen then ([], 1, false)
        else
          let terms := match hint.atom with | .polySwap _ => swapPTerms cert.pTerms | _ => cert.pTerms
          let (py, okS) := polySliceAtA aNum aDen cert.deg terms
          if !okS then ([], 1, false)
          else
            let pa := polySubAffineS (-1) 2 1 py
            let s := withInt (intPow aDenI cert.deg * Int.ofNat cert.pDen) id
            (polyToMode mode pa, s, true)
    | .polyDual idx | .polyDualSwap idx =>
      match getOpt polyCerts idx with
      | none => ([], 1, false)
      | some cert =>
        if !Nat.blt 0 cert.pDen then ([], 1, false)
        else
          let terms := match hint.atom with | .polyDualSwap _ => swapPTerms cert.pTerms | _ => cert.pTerms
          -- `1 - a = (aDen - aNum) / aDen`; `y' = 2(1 - α) - 1 = 1 - 2α`
          let (py, okS) := polySliceAtA (aDenI - aNum) aDen cert.deg terms
          if !okS then ([], 1, false)
          else
            let pa := polySubAffineS 1 (-2) 1 py
            let aPow := intPow aDenI cert.deg
            let pDenI := Int.ofNat cert.pDen
            -- Scale by `aDen * aPow * pDen`: `aDen * pa + aPow * pDen * ((aNum - aDen) + aDen * α)`
            let s := withInt (aDenI * aPow * pDenI) id
            let lin := [withInt (aPow * pDenI * (aNum - aDenI)) id, withInt (aPow * pDenI * aDenI) id]
            let comb := polyAdd (polyScale aDenI pa) lin
            (polyToMode mode comb, s, true)
    | .sqrtOrig idx | .sqrtSwap idx =>
      match mode with
      | .sqrtAlpha =>
        match getOpt sqrtCerts idx with
        | none => ([], 1, false)
        | some cert =>
          if !band (Nat.blt 0 cert.pDen) (checkSqrtEnc aNum aDen hint.cLo hint.cHi hint.cDen) then
            ([], 1, false)
          else
            let terms := match hint.atom with | .sqrtSwap _ => swapPTerms cert.pTerms | _ => cert.pTerms
            let (pv, okS) := sqrtSliceVLo hint.cLo hint.cHi hint.cDen cert.deg terms
            if !okS then ([], 1, false)
            else
              let s := withInt (intPow (Int.ofNat hint.cDen) cert.deg * Int.ofNat cert.pDen) id
              (pv, s, true)
      | _ => ([], 1, false)
    | .sqrtDual idx | .sqrtDualSwap idx =>
      match mode with
      | .sqrtOneSub =>
        match getOpt sqrtCerts idx with
        | none => ([], 1, false)
        | some cert =>
          if !band (Nat.blt 0 cert.pDen)
              (checkSqrtEnc (aDenI - aNum) aDen hint.cLo hint.cHi hint.cDen) then
            ([], 1, false)
          else
            let terms := match hint.atom with | .sqrtDualSwap _ => swapPTerms cert.pTerms | _ => cert.pTerms
            let (pw, okS) := sqrtSliceVLo hint.cLo hint.cHi hint.cDen cert.deg terms
            if !okS then ([], 1, false)
            else
              -- `a + α - 1 + P(√(1-a), w)/pDen = (a - w²) + P(√(1-a), w)/pDen`
              -- Scale by `aDen * cDen^deg * pDen`:
              let cPow := intPow (Int.ofNat hint.cDen) cert.deg
              let pDenI := Int.ofNat cert.pDen
              let s := withInt (aDenI * cPow * pDenI) id
              let q0 := withInt (cPow * pDenI * aNum) id
              let q2 := withInt (-(cPow * pDenI * aDenI)) id
              let comb := polyAdd (polyScale aDenI pw) [q0, 0, q2]
              (comb, s, true)
      | _ => ([], 1, false)

/-! ## 3. Piecewise Multi-Atom 1D Verifier (`checkU1DEnv`) -/

/-- One `α`-segment `[aLo/segDen, aHi/segDen]` for certifying `U_Phi Φ_env τ μ ≤ U_cert`. -/
structure SegU1D where
  aLo : Int
  aHi : Int
  segDen : Nat
  mode : VarMode
  -- Variable interval `[tLo/tDen, tHi/tDen]` (ignored for `.linAlpha`, checked via `checkSqrtIccEnc` for `.sqrt*`)
  tLo : Int := 0
  tHi : Int := 1
  tDen : Nat := 1
  hint : AtomHint
  tree : BTree
  deriving Repr

/-- Complete multi-atom piecewise 1D Lorenz upper-bound certificate `U_Phi Φ_env τ μ ≤ U_cert`. -/
structure U1DEnvCert where
  mu : QVal
  tau : QVal
  uBound : QVal
  segs : List SegU1D
  deriving Repr

/-- Check variable interval `[tLo/tDen, tHi/tDen]` for `mode` on `α ∈ [aLo/segDen, aHi/segDen]`
and return `(lo, hi, den, ok)` to pass into `checkPolyNonnegIcc`. -/
def resolveVarInterval (aLo aHi : Int) (segDen : Nat) (mode : VarMode)
    (tLo tHi : Int) (tDen : Nat) : Int × Int × Nat × Bool :=
  let sDenI := Int.ofNat segDen
  let okA := band (Nat.blt 0 segDen) (band (intNonneg aLo) (band (intLt aLo aHi) (intLe aHi sDenI)))
  if !okA then (0, 1, 1, false)
  else
    match mode with
    | .linAlpha => (aLo, aHi, segDen, true)
    | .sqrtAlpha => (tLo, tHi, tDen, checkSqrtIccEnc aLo aHi segDen tLo tHi tDen)
    | .sqrtOneSub =>
      -- `1 - α ∈ [(segDen - aHi)/segDen, (segDen - aLo)/segDen]`
      (tLo, tHi, tDen, checkSqrtIccEnc (sDenI - aHi) (sDenI - aLo) segDen tLo tHi tDen)

/-- Check one segment of `U1DEnvCert`:
`∀ α ∈ [aLo/segDen, aHi/segDen], (1 - τ) α - Φ_env(1 - μ, α) ≤ uBound`. -/
def checkSegU1D (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (mu tau uBound : QVal) (seg : SegU1D) : Bool :=
  let (tLo, tHi, tDen, okV) :=
    resolveVarInterval seg.aLo seg.aHi seg.segDen seg.mode seg.tLo seg.tHi seg.tDen
  if !okV then false
  else
    let aNum := Int.ofNat mu.den - mu.num
    let (pA, sA, okA) := atomLowerPoly1D polyCerts sqrtCerts aNum mu.den seg.mode seg.hint
    if !okA then false
    else
      let tauDenI := Int.ofNat tau.den
      let uDenI := Int.ofNat uBound.den
      -- `S = sA * tauDen * uDen > 0`:
      -- `S * (U - (1 - τ) α + A) = tauDen * uDen * pA + sA * (tauDen * uNum - (tauDen - tauNum) * uDen * α)`
      let c0 := withInt (sA * tauDenI * uBound.num) id
      let c1 := withInt (-(sA * (tauDenI - tau.num) * uDenI)) id
      let linMode := polyToMode seg.mode [c0, c1]
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pA) linMode
      checkPolyNonnegIccS tLo tHi tDen qPoly seg.tree

/-- Check contiguous coverage of `[cur, 1]` by `SegU1D` segments. -/
def checkSegsU1DFrom (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (mu tau uBound : QVal) (cur : QVal) : List SegU1D → Bool
  | [] => qEq cur ⟨1, 1⟩
  | seg :: rest =>
    band (qEq cur ⟨seg.aLo, seg.segDen⟩)
      (band (checkSegU1D polyCerts sqrtCerts mu tau uBound seg)
        (checkSegsU1DFrom polyCerts sqrtCerts mu tau uBound ⟨seg.aHi, seg.segDen⟩ rest))

/-- Complete pure-kernel multi-atom 1D verifier for `U_Phi Φ_env τ μ ≤ uBound`. -/
def checkU1DEnv (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (cert : U1DEnvCert) : Bool :=
  let okP :=
    band (qNonneg cert.mu)
      (band (qLe cert.mu ⟨1, 1⟩)
        (band (qValid cert.tau) (qValid cert.uBound)))
  band okP (checkSegsU1DFrom polyCerts sqrtCerts cert.mu cert.tau cert.uBound ⟨0, 1⟩ cert.segs)

/-! ## 4. Universal `β`-Sliced Multi-Atom Branch Verifier (`checkBranchSliced`) -/

/-- One `α`-segment `[aLo/segDen, aHi/segDen]` for certifying `lorenzBranchG wa wb Φ_env τ β α ≤ U_br`
uniformly on `β ∈ [bLo/bDen, bHi/bDen]` via monotonicity `(1+β)/2 ≥ (1+bLo)/2`, `(1-β)/2 ≥ (1-bHi)/2`. -/
structure SegBranch1D where
  aLo : Int
  aHi : Int
  segDen : Nat
  mode : VarMode
  tLo : Int := 0
  tHi : Int := 1
  tDen : Nat := 1
  hintP : AtomHint  -- lower bound for `Φ_env((1 + bLo) / 2, α)`
  hintM : AtomHint  -- lower bound for `Φ_env((1 - bHi) / 2, α)`
  tree : BTree
  deriving Repr

/-- One `β`-slice `[bLo/bDen, bHi/bDen]` covering `[0, 1]` in `α` by `SegBranch1D` segments. -/
structure SliceBeta1D where
  bLo : Int
  bHi : Int
  bDen : Nat
  segs : List SegBranch1D
  deriving Repr

/-- Complete `β`-sliced branch certificate for `∀ β ∈ [bLo, bHi], U_branch wa wb Φ_env τ β ≤ uBound`. -/
structure BranchSlicedCert where
  bLo : QVal
  bHi : QVal
  wa : QVal
  wb : QVal
  tau : QVal
  uBound : QVal
  slices : List SliceBeta1D
  deriving Repr

def checkSegBranch1D (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (bLo bHi : Int) (bDen : Nat) (wa wb tau uBound : QVal) (seg : SegBranch1D) : Bool :=
  let (tLo, tHi, tDen, okV) :=
    resolveVarInterval seg.aLo seg.aHi seg.segDen seg.mode seg.tLo seg.tHi seg.tDen
  if !okV then false
  else
    let bDenI := Int.ofNat bDen
    let twoBDen := 2 * bDen
    let (pP, sP, okP) := atomLowerPoly1D polyCerts sqrtCerts (bDenI + bLo) twoBDen seg.mode seg.hintP
    let (pM, sM, okM) := atomLowerPoly1D polyCerts sqrtCerts (bDenI - bHi) twoBDen seg.mode seg.hintM
    if !band okP okM then false
    else
      -- Clear denominators by `S = 2 * wa.den * wb.den * tau.den * uBound.den * sP * sM > 0`:
      -- `S * (U - ((1-τ)/2) α + wa * A_P + wb * A_M)`
      let waD := Int.ofNat wa.den
      let wbD := Int.ofNat wb.den
      let tauD := Int.ofNat tau.den
      let uD := Int.ofNat uBound.den
      let kP := withInt (2 * wa.num * wbD * tauD * uD * sM) id
      let kM := withInt (2 * wb.num * waD * tauD * uD * sP) id
      let baseS := withInt (waD * wbD * sP * sM) id
      let c0 := withInt (2 * baseS * tauD * uBound.num) id
      let c1 := withInt (-(baseS * (tauD - tau.num) * uD)) id
      let linMode := polyToMode seg.mode [c0, c1]
      let qPoly := polyAdd (polyAdd (polyScale kP pP) (polyScale kM pM)) linMode
      checkPolyNonnegIccS tLo tHi tDen qPoly seg.tree

def checkSegsBranchFrom (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (bLo bHi : Int) (bDen : Nat) (wa wb tau uBound : QVal) (cur : QVal) : List SegBranch1D → Bool
  | [] => qEq cur ⟨1, 1⟩
  | seg :: rest =>
    band (qEq cur ⟨seg.aLo, seg.segDen⟩)
      (band (checkSegBranch1D polyCerts sqrtCerts bLo bHi bDen wa wb tau uBound seg)
        (checkSegsBranchFrom polyCerts sqrtCerts bLo bHi bDen wa wb tau uBound ⟨seg.aHi, seg.segDen⟩ rest))

def checkSlicesBetaFrom (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (wa wb tau uBound : QVal) (cur target : QVal) : List SliceBeta1D → Bool
  | [] => qEq cur target
  | sl :: rest =>
    let bDenI := Int.ofNat sl.bDen
    let okSl :=
      band (Nat.blt 0 sl.bDen)
        (band (intLe (-bDenI) sl.bLo)
          (band (intLe sl.bLo sl.bHi)
            (intLe sl.bHi bDenI)))
    band okSl
      (band (qEq cur ⟨sl.bLo, sl.bDen⟩)
        (band (checkSegsBranchFrom polyCerts sqrtCerts sl.bLo sl.bHi sl.bDen wa wb tau uBound ⟨0, 1⟩ sl.segs)
          (checkSlicesBetaFrom polyCerts sqrtCerts wa wb tau uBound ⟨sl.bHi, sl.bDen⟩ target rest)))

def checkBranchSliced (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (cert : BranchSlicedCert) : Bool :=
  let okP :=
    band (qLe ⟨-1, 1⟩ cert.bLo)
      (band (qLe cert.bLo cert.bHi)
        (band (qLe cert.bHi ⟨1, 1⟩)
          (band (qNonneg cert.wa)
            (band (qNonneg cert.wb)
              (band (qValid cert.tau) (qValid cert.uBound))))))
  band okP
    (checkSlicesBetaFrom polyCerts sqrtCerts cert.wa cert.wb cert.tau cert.uBound cert.bLo cert.bHi cert.slices)

/-! ## 5. Exact 2D de Casteljau Bernstein Verifier for `PolySOS` `f`-Channel (`checkBranch2DPoly`) -/

/-- Binary 2D subdivision tree on `[0, 1]²` (splits along `x = β` or `y = α`). -/
inductive BTree2D where
  | leaf : BTree2D
  | splitX : BTree2D → BTree2D → BTree2D
  | splitY : BTree2D → BTree2D → BTree2D
  deriving Repr, DecidableEq

/-- Row-wise addition of two bivariate polynomials `List (List Int)` (outer index `i` = `x`-degree,
inner index `j` = `y`-degree). -/
def poly2DAdd : List (List Int) → List (List Int) → List (List Int)
  | [], ys => ys
  | xs, [] => xs
  | r1 :: rs1, r2 :: rs2 => polyAdd r1 r2 :: poly2DAdd rs1 rs2

/-- Scale a bivariate polynomial by `c`. -/
def poly2DScale (c : Int) (rows : List (List Int)) : List (List Int) :=
  rows.map (polyScale c)

/-- Multiply a bivariate polynomial `P(x, y)` by `(c0 + c1 * x)`. -/
def poly2DMulLinX (c0 c1 : Int) (rows : List (List Int)) : List (List Int) :=
  poly2DAdd (poly2DScale c0 rows) ([] :: poly2DScale c1 rows)

/-- Pad a row with trailing zeros to length `n`. -/
def padRow (n : Nat) (r : List Int) : List Int :=
  r ++ zerosList (n - r.length)

/-- Pad all rows of a 2D matrix to uniform width `ny` (and ensure at least `nx` rows). -/
def padRect (nx ny : Nat) (rows : List (List Int)) : List (List Int) :=
  let padded := rows.map (padRow ny)
  padded ++ List.replicate (nx - padded.length) (zerosList ny)

/-- Strict force helper on `List (List Int)` to prevent lazy kernel thunk duplication! -/
def withRows {α : Type} : List (List Int) → (List (List Int) → α) → α
  | [], k => k []
  | r :: rs, k => withIntList r fun r' => withRows rs fun rs' => k (r' :: rs')

theorem withRows_eq {α : Type} (rs : List (List Int)) (k : List (List Int) → α) :
    withRows rs k = k rs := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    unfold withRows
    rw [withIntList_eq]
    exact ih _

/-- Exact 1D affine substitution in `y` across all rows (all rows must have length `dy + 1`). -/
def poly2DSubY (yLo ySpan yDen : Int) (rows : List (List Int)) : List (List Int) :=
  rows.map (polySubAffineS yLo ySpan yDen)

/-- Exact 1D affine substitution in `x` (`x = (xLo + xSpan * u) / xDen`, scaled by `xDen^(rows.length - 1)`). -/
def poly2DSubX (xLo xSpan xDen : Int) : List (List Int) → List (List Int)
  | [] => []
  | [r] => [r]
  | r :: rest =>
    withRows (poly2DSubX xLo xSpan xDen rest) fun sub =>
      poly2DAdd [polyScale (intPow xDen rest.length) r]
        (poly2DMulLinX xLo xSpan sub)

/-- Column-wise Bernstein entry `∑_{k=0}^j C(j, k) * w_k` on row vectors `w`. -/
def bernRowEntryAux (j : Nat) : Nat → List (List Int) → List Int → List Int
  | _, [], acc => acc
  | k, wk :: rest, acc =>
    if Nat.blt j k then acc
    else
      withIntList (polyAdd acc (polyScale (Int.ofNat (chooseNat j k)) wk)) fun acc' =>
        bernRowEntryAux j (k + 1) rest acc'

def scaleRowsForBern (d L : Nat) : Nat → List (List Int) → List (List Int)
  | _, [] => []
  | k, r :: rest =>
    polyScale (Int.ofNat (L / chooseNat d k)) r :: scaleRowsForBern d L (k + 1) rest

def monToBernRowList (w : List (List Int)) : Nat → Nat → List (List Int)
  | _, 0 => []
  | j, n + 1 => bernRowEntryAux j 0 w [] :: monToBernRowList w (j + 1) n

/-- Convert outer (`x`) monomial basis to Bernstein basis (scaled by `lcmChoose dx`). -/
def monToBernX (rows : List (List Int)) : List (List Int) :=
  match rows with
  | [] => []
  | _ :: rest =>
    let d := rest.length
    let L := lcmChoose d
    withRows (scaleRowsForBern d L 0 rows) fun w =>
      monToBernRowList w 0 (d + 1)

/-- Convert a rectangular bivariate monomial table (rows padded to `dy + 1`) to 2D Bernstein basis
scaled by `lcmChoose dx * lcmChoose dy`. -/
def mon2DToBern (rows : List (List Int)) : List (List Int) :=
  withRows (rows.map monToBernS) fun ry => monToBernX ry

/-- One row-wise de Casteljau pairwise sum step (along `x`). -/
def dcStepRows : List (List Int) → List (List Int)
  | r1 :: r2 :: rest => polyAdd r1 r2 :: dcStepRows (r2 :: rest)
  | _ => []

def dcLeftRowsGo : Nat → List (List Int) → List (List Int)
  | 0, b => match b with | r :: _ => [r] | [] => []
  | k + 1, b =>
    match b with
    | r :: _ =>
      withRows (dcStepRows b) fun s =>
        polyScale (pow2Int (k + 1)) r :: dcLeftRowsGo k s
    | [] => []

def dcLeftX (rows : List (List Int)) : List (List Int) :=
  match rows with
  | [] => []
  | _ :: rest => dcLeftRowsGo rest.length rows

def dcRightX (rows : List (List Int)) : List (List Int) :=
  (dcLeftX rows.reverse).reverse

def dcLeftY (rows : List (List Int)) : List (List Int) :=
  rows.map dcLeftS

def dcRightY (rows : List (List Int)) : List (List Int) :=
  rows.map dcRightS

def allRowsNonneg : List (List Int) → Bool
  | [] => true
  | r :: rs => band (allIntNonneg r) (allRowsNonneg rs)

/-- Check nonnegativity of a 2D Bernstein coefficient matrix on `[0, 1]²` via `BTree2D`. -/
def checkBTree2D : BTree2D → List (List Int) → Bool
  | .leaf, b => allRowsNonneg b
  | .splitX l r, b =>
    withRows (dcLeftX b) fun bl =>
      if !checkBTree2D l bl then false
      else withRows (dcRightX b) fun br => checkBTree2D r br
  | .splitY l r, b =>
    withRows (dcLeftY b) fun bl =>
      if !checkBTree2D l bl then false
      else withRows (dcRightY b) fun br => checkBTree2D r br

/-- Check `Q(x, y) ≥ 0` on `[xLo/xDen, xHi/xDen] × [yLo/yDen, yHi/yDen]` for a bivariate polynomial
table `rows` (padded to `nx × ny` before affine substitution). -/
def checkPoly2DNonnegIcc (nx ny : Nat) (xLo xHi : Int) (xDen : Nat) (yLo yHi : Int) (yDen : Nat)
    (rows : List (List Int)) (tr : BTree2D) : Bool :=
  let okP :=
    band (Nat.blt 0 nx)
      (band (Nat.blt 0 ny)
        (band (Nat.blt 0 xDen)
          (band (Nat.blt 0 yDen)
            (band (intLe xLo xHi) (intLe yLo yHi)))))
  if !okP then false
  else
    withRows (padRect nx ny rows) fun rect =>
      withRows (poly2DSubY yLo (yHi - yLo) (Int.ofNat yDen) rect) fun subY =>
        withRows (poly2DSubX xLo (xHi - xLo) (Int.ofNat xDen) subY) fun subXY =>
          withRows (mon2DToBern subXY) fun b2d =>
            checkBTree2D tr b2d

/-- Insert `val` at `(i, j)` into a rectangular table of size `(deg + 1) × (deg + 1)`. -/
def addAt2D (i j : Nat) (val : Int) : List (List Int) → List (List Int)
  | [] => []
  | r :: rs =>
    match i with
    | 0 => addAtList j val r :: rs
    | k + 1 => r :: addAt2D k j val rs

/-- Build `(deg + 1) × (deg + 1)` integer table of `P(sgn * β, y)` in `(β, y)` where `sgn ∈ {1, -1}`. -/
def polyTermsTo2D (deg : Nat) (sgnX : Int) (pTerms : List (Nat × Nat × Int)) :
    List (List Int) × Bool :=
  let init := List.replicate (deg + 1) (zerosList (deg + 1))
  pTerms.foldl (fun (acc, ok) (i, j, c) =>
    if !ok then (acc, false)
    else if Nat.blt deg i || Nat.blt deg j then (acc, false)
    else
      let w := withInt (c * intPow sgnX i) id
      (addAt2D i j w acc, true)) (init, true)

/-- Build exact bivariate polynomial table `Q(β, α)` and positive scale `S > 0` for a `Poly` or
Fréchet `AtomRef` evaluated at `a = (1 + sgn * β) / 2` (`sgn = 1` for `(1+β)/2`, `sgn = -1` for `(1-β)/2`). -/
def polyAtom2D (polyCerts : List PolySOSCertKron) (sgn : Int) (atom : AtomRef) :
    List (List Int) × Int × Bool :=
  match atom with
  | .zero => ([[0]], 1, true)
  | .frechet =>
    -- `(1 + sgn * β) / 2 + α - 1 = (-1 + 2α + sgn * β) / 2`
    ([[-1, 2], [sgn, 0]], 2, true)
  | .polyOrig idx | .polySwap idx =>
    match getOpt polyCerts idx with
    | none => ([], 1, false)
    | some cert =>
      if !Nat.blt 0 cert.pDen then ([], 1, false)
      else
        let terms := match atom with | .polySwap _ => swapPTerms cert.pTerms | _ => cert.pTerms
        let (tbl, ok) := polyTermsTo2D cert.deg sgn terms
        if !ok then ([], 1, false)
        else
          -- Substitute `y = 2α - 1 = (-1 + 2α) / 1` in every row!
          (withRows tbl fun tbl' => poly2DSubY (-1) 2 1 tbl', Int.ofNat cert.pDen, true)
  | .polyDual idx | .polyDualSwap idx =>
    match getOpt polyCerts idx with
    | none => ([], 1, false)
    | some cert =>
      if !Nat.blt 0 cert.pDen then ([], 1, false)
      else
        let terms := match atom with | .polyDualSwap _ => swapPTerms cert.pTerms | _ => cert.pTerms
        -- `1 - a = (1 - sgn * β) / 2`, so `2(1 - a) - 1 = -sgn * β`, and `2(1 - α) - 1 = 1 - 2α`!
        let (tbl, ok) := polyTermsTo2D cert.deg (-sgn) terms
        if !ok then ([], 1, false)
        else
          let pDenI := Int.ofNat cert.pDen
          -- `2 * pDen * (a + α - 1 + P(1-a, 1-α)/pDen) = 2 * subY + pDen * (-1 + 2α + sgn * β)`
          let lin := [[-pDenI, 2 * pDenI], [pDenI * sgn, 0]]
          (withRows tbl fun tbl' => withRows (poly2DSubY 1 (-2) 1 tbl') fun subY =>
            poly2DAdd (poly2DScale 2 subY) lin, 2 * pDenI, true)
  | _ => ([], 1, false)

/-- Maximum degree + 1 (dimensions `nx, ny`) of a 2D table. -/
def maxWidth : List (List Int) → Nat
  | [] => 1
  | r :: rs => Nat.max r.length (maxWidth rs)

/-- One 2D box `[bLo/bDen, bHi/bDen] × [aLo/aDen, aHi/aDen]` certified by exact 2D Bernstein `BTree2D`. -/
structure BoxBranch2D where
  bLo : Int
  bHi : Int
  bDen : Nat
  aLo : Int
  aHi : Int
  aDen : Nat
  atomP : AtomRef
  atomM : AtomRef
  tree : BTree2D
  deriving Repr

/-- Exact 2D polynomial branch certificate: `slices` cover `[bLo, bHi]`, and each slice's boxes
cover `[0, 1]` in `α`. -/
structure SliceBranch2D where
  bLo : Int
  bHi : Int
  bDen : Nat
  boxes : List BoxBranch2D
  deriving Repr

structure Branch2DPolyCert where
  bLo : QVal
  bHi : QVal
  wa : QVal
  wb : QVal
  tau : QVal
  uBound : QVal
  slices : List SliceBranch2D
  deriving Repr

def checkBoxBranch2D (polyCerts : List PolySOSCertKron)
    (bLo bHi : Int) (bDen : Nat) (wa wb tau uBound : QVal) (bx : BoxBranch2D) : Bool :=
  let okBox :=
    band (qEq ⟨bx.bLo, bx.bDen⟩ ⟨bLo, bDen⟩)
      (band (qEq ⟨bx.bHi, bx.bDen⟩ ⟨bHi, bDen⟩)
        (band (Nat.blt 0 bx.aDen)
          (band (intNonneg bx.aLo)
            (band (intLt bx.aLo bx.aHi) (intLe bx.aHi (Int.ofNat bx.aDen))))))
  if !okBox then false
  else
    let (pP, sP, okP) := polyAtom2D polyCerts 1 bx.atomP
    let (pM, sM, okM) := polyAtom2D polyCerts (-1) bx.atomM
    if !band okP okM then false
    else
      let waD := Int.ofNat wa.den
      let wbD := Int.ofNat wb.den
      let tauD := Int.ofNat tau.den
      let uD := Int.ofNat uBound.den
      let kP := withInt (2 * wa.num * wbD * tauD * uD * sM) id
      let kM := withInt (2 * wb.num * waD * tauD * uD * sP) id
      let baseS := withInt (waD * wbD * sP * sM) id
      let c0 := withInt (2 * baseS * tauD * uBound.num) id
      let c1 := withInt (-(baseS * (tauD - tau.num) * uD)) id
      let q2D := poly2DAdd (poly2DAdd (poly2DScale kP pP) (poly2DScale kM pM)) [[c0, c1]]
      withRows q2D fun q2D' =>
        let nx := Nat.max 1 q2D'.length
        let ny := Nat.max 1 (maxWidth q2D')
        checkPoly2DNonnegIcc nx ny bLo bHi bDen bx.aLo bx.aHi bx.aDen q2D' bx.tree

def checkBoxesBranch2DFrom (polyCerts : List PolySOSCertKron)
    (bLo bHi : Int) (bDen : Nat) (wa wb tau uBound : QVal) (cur : QVal) : List BoxBranch2D → Bool
  | [] => qEq cur ⟨1, 1⟩
  | bx :: rest =>
    band (qEq cur ⟨bx.aLo, bx.aDen⟩)
      (band (checkBoxBranch2D polyCerts bLo bHi bDen wa wb tau uBound bx)
        (checkBoxesBranch2DFrom polyCerts bLo bHi bDen wa wb tau uBound ⟨bx.aHi, bx.aDen⟩ rest))

def checkSlices2DFrom (polyCerts : List PolySOSCertKron)
    (wa wb tau uBound : QVal) (cur target : QVal) : List SliceBranch2D → Bool
  | [] => qEq cur target
  | sl :: rest =>
    let bDenI := Int.ofNat sl.bDen
    let okSl :=
      band (Nat.blt 0 sl.bDen)
        (band (intLe (-bDenI) sl.bLo)
          (band (intLe sl.bLo sl.bHi) (intLe sl.bHi bDenI)))
    band okSl
      (band (qEq cur ⟨sl.bLo, sl.bDen⟩)
        (band (checkBoxesBranch2DFrom polyCerts sl.bLo sl.bHi sl.bDen wa wb tau uBound ⟨0, 1⟩ sl.boxes)
          (checkSlices2DFrom polyCerts wa wb tau uBound ⟨sl.bHi, sl.bDen⟩ target rest)))

def checkBranch2DPoly (polyCerts : List PolySOSCertKron) (cert : Branch2DPolyCert) : Bool :=
  let okP :=
    band (qLe ⟨-1, 1⟩ cert.bLo)
      (band (qLe cert.bLo cert.bHi)
        (band (qLe cert.bHi ⟨1, 1⟩)
          (band (qNonneg cert.wa)
            (band (qNonneg cert.wb)
              (band (qValid cert.tau) (qValid cert.uBound))))))
  band okP
    (checkSlices2DFrom polyCerts cert.wa cert.wb cert.tau cert.uBound cert.bLo cert.bHi cert.slices)

/-! ## 6. Complete 5-Channel Wrapper (`ChannelKind`, `BranchCert`, `FChannelCert`, `ChannelCert`) -/

/-- Either a universal `β`-sliced 1D branch cert or an exact 2D `Poly` branch cert. -/
inductive BranchCert where
  | sliced (c : BranchSlicedCert)
  | poly2D (c : Branch2DPolyCert)
  deriving Repr

def BranchCert.bLo : BranchCert → QVal | .sliced c => c.bLo | .poly2D c => c.bLo
def BranchCert.bHi : BranchCert → QVal | .sliced c => c.bHi | .poly2D c => c.bHi
def BranchCert.wa : BranchCert → QVal | .sliced c => c.wa | .poly2D c => c.wa
def BranchCert.wb : BranchCert → QVal | .sliced c => c.wb | .poly2D c => c.wb
def BranchCert.tau : BranchCert → QVal | .sliced c => c.tau | .poly2D c => c.tau
def BranchCert.uBound : BranchCert → QVal | .sliced c => c.uBound | .poly2D c => c.uBound

def checkBranchCert (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (bc : BranchCert) : Bool :=
  match bc with
  | .sliced c => checkBranchSliced polyCerts sqrtCerts c
  | .poly2D c => checkBranch2DPoly polyCerts c

/-- Quarter-weighted 4-hinge `f`-channel certificate on `β ∈ [bLo, bHi]` at anchor correlation `r`:
either uses plain `U_Phi(τ; 1/2)` or separable `U_{b,1}(r, τ; β) = U_br1 + U_br2`. -/
inductive FChannelCert where
  | plain (u : U1DEnvCert)
  | sep (br1 br2 : BranchCert) (uBound : QVal)
  deriving Repr

def checkFChannelCert (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (rAnc bLo bHi tau uBound : QVal) (fc : FChannelCert) : Bool :=
  match fc with
  | .plain u =>
    band (qEq u.mu ⟨1, 2⟩)
      (band (qEq u.tau tau)
        (band (qLe u.uBound uBound) (checkU1DEnv polyCerts sqrtCerts u)))
  | .sep br1 br2 uTot =>
    let w1 : QVal := ⟨Int.ofNat rAnc.den - rAnc.num, 4 * rAnc.den⟩
    let w2 : QVal := ⟨Int.ofNat rAnc.den + rAnc.num, 4 * rAnc.den⟩
    let sumU : QVal :=
      ⟨br1.uBound.num * Int.ofNat br2.uBound.den + br2.uBound.num * Int.ofNat br1.uBound.den,
       br1.uBound.den * br2.uBound.den⟩
    band (qValid rAnc)
      (band (qEq br1.bLo bLo)
        (band (qEq br1.bHi bHi)
          (band (qEq br2.bLo bLo)
            (band (qEq br2.bHi bHi)
              (band (qEq br1.wa w1)
                (band (qEq br1.wb w2)
                  (band (qEq br2.wa w2)
                    (band (qEq br2.wb w1)
                      (band (qEq br1.tau tau)
                        (band (qEq br2.tau tau)
                          (band (qLe sumU uTot)
                            (band (qLe uTot uBound)
                              (band (checkBranchCert polyCerts sqrtCerts br1)
                                (checkBranchCert polyCerts sqrtCerts br2))))))))))))))

/-- The 5 Lorenz channels of the interior `q9_cover.json.gz`. -/
inductive ChannelKind where
  | chB
  | chOneSubB
  | chU
  | chV
  | chF
  deriving Repr, DecidableEq

/-- Unified certificate verifying a box-uniform upper bound `uBound` for channel `ch` on
`B ∈ [bLo, bHi] ⊆ [0, 1]` at anchor correlation `rAnc`. -/
inductive ChannelCert where
  | oneFunc (ch : ChannelKind) (u : U1DEnvCert)
  | fChan (fc : FChannelCert)
  deriving Repr

/-- Target upper mean `μ_hi` for each of the 4 single-function channels on `B ∈ [bLo, bHi]`. -/
def channelMuHi (ch : ChannelKind) (bLo bHi : QVal) : QVal :=
  match ch with
  | .chB => bHi
  | .chOneSubB => ⟨Int.ofNat bLo.den - bLo.num, bLo.den⟩
  | .chU => ⟨Int.ofNat bLo.den - bLo.num, 2 * bLo.den⟩
  | .chV => ⟨Int.ofNat bHi.den + bHi.num, 2 * bHi.den⟩
  | .chF => ⟨1, 2⟩

def checkChannelCert (polyCerts : List PolySOSCertKron) (sqrtCerts : List SqrtSOSCertKron)
    (rAnc bLo bHi tau uBound : QVal) (cc : ChannelCert) : Bool :=
  let okDom :=
    band (qNonneg rAnc)
      (band (qLe rAnc ⟨1, 1⟩)
        (band (qNonneg bLo)
          (band (qLe bLo bHi)
            (band (qLe bHi ⟨1, 1⟩) (band (qValid tau) (qValid uBound))))))
  if !okDom then false
  else
    match cc with
    | .oneFunc ch u =>
      let muTarget := channelMuHi ch bLo bHi
      band (qLe muTarget u.mu)
        (band (qEq u.tau tau)
          (band (qLe u.uBound uBound) (checkU1DEnv polyCerts sqrtCerts u)))
    | .fChan fc => checkFChannelCert polyCerts sqrtCerts rAnc bLo bHi tau uBound fc

end YuQ9.Ell.SOSChannelEval


