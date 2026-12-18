-- Prove2me | Definitions.hex_4a.hex_a9.Def_YuQ9_Interior_LorenzAdapterEval
-- name    : YuQ9_Interior_LorenzAdapterEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:28:56.878372+00:00
-- url     : https://prove2.me/theorems/4aa9a6ba-10c6-5ebf-bd46-e0764177cb44
-- title:
--   YuQ9.Interior.LorenzAdapterEval: verbatim lift of upstream YuQ9/Interior/LorenzAdapterEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Interior/LorenzAdapterEval.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 22 public constants, 0 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1943-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_db.hex_a3.Def_YuQ9_E705
import Definitions.hex_c6.hex_a6.Def_YuQ9_Ell_SOSChannelEval
import Definitions.hex_0f.hex_8a.Def_YuQ9_Interior_SmoothBridgeEval
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Ring.Submonoid.Pointwise
import Mathlib.Algebra.SkewMonoidAlgebra.Single
import Mathlib.AlgebraicGeometry.Morphisms.LocalClosure
import Mathlib.AlgebraicTopology.SimplexCategory.GeneratorsRelations.NormalForms
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.IsUniquelyCodimOneFace
import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.UnitDisc.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.CategoryTheory.Abelian.NonPreadditive
import Mathlib.CategoryTheory.Localization.CalculusOfFractions.Preadditive
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData
import Mathlib.Computability.Primrec.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Fin2
import Mathlib.Data.Finset.Erase
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Cast.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.PFunctor.Multivariate.M
import Mathlib.Data.Real.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Function.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Kernel.Basic
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Divisibility
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Interior.LorenzAdapterEval`: Pure-`Init` 1D SOS Channel Summary & Lorenz Discharge Checker

Pure Lean 4 computational kernel (`Init` + `SOSChannelEval` + `LeafPolyBridgeEval` +
`SmoothBridgeEval` ONLY — **ZERO Mathlib imports**) bridging certified 1D SOS channel
bounds (`SOSChannelEval.checkU1DEnv`) from `YuQ9.Ell.InteriorAnchorsEnds` to:
1. **Pointwise Lorenz cut validity** (`checkLeafLorenzPointwise` / `checkShardLorenzPointwise`),
2. **Leaf-sum Lorenz validity** (`checkLeafLorenzSum` / `checkSmoothShardLorenzSum`) for smooth
   leaves without rebuilding `LowBeta`,
3. **Frozen-dual slack patching** (`checkLeafLorenzOrPatch` / `checkShardLorenzOrPatch`) for the
   few standard leaves where one channel is slightly looser than the Python `u.rhs` while the
   leaf's total dual expectation gap remains strictly negative (`evalDualExpectGap = true`) against
   the **already-compiled** `Poly3DSpec` entries!

Soundness proofs live in `YuQ9/Interior/LorenzAdapterSound.lean`.
-/

set_option autoImplicit false

namespace YuQ9.Interior.LorenzAdapter

open YuQ9.Ell.PolySOSEval (PolySOSCertKron)
open YuQ9.Ell.SqrtIdealSOSEval (SqrtSOSCertKron)
open YuQ9.Ell.SOSChannelEval (QVal qValid qNonneg qLe qEq U1DEnvCert ChannelKind channelMuHi checkU1DEnv)
open YuQ9.Cert (QInt qAddN qSubN qMulN)
open YuQ9.Cert.Base97Eval (RatPair)
open YuQ9.Cert.LeafPolyBridge (LorenzChan LorenzCutUse CertLeafData FourierCutEntry
  rpToQ checkCertLeaf)
open YuQ9.Interior.SmoothBridge (SmoothLeafData)

/-- Compact verified summary of a single `U1DEnvCert` at anchor correlation ceiling `rAnc`:
certifies `∀ μ' ≤ mu, U_Phi Φ_env tau μ' ≤ uBound` for every channel (`b`, `1-b`, `u`, `v`, `f`). -/
structure U1DSummary where
  rAnc   : QVal
  mu     : QVal
  tau    : QVal
  uBound : QVal
  deriving Repr

/-- Extract the 4-`QVal` summary from a `U1DEnvCert` at anchor `rAnc`. -/
def certToSummary (rAnc : QVal) (c : U1DEnvCert) : U1DSummary :=
  ⟨rAnc, c.mu, c.tau, c.uBound⟩

/-- Pure-kernel check that a list of `U1DEnvCert`s all pass `checkU1DEnv` for `(polyCerts, sqrtCerts)`. -/
def checkU1DList (polyCerts : List YuQ9.Ell.PolySOSEval.PolySOSCertKron)
    (sqrtCerts : List SqrtSOSCertKron) (cs : List U1DEnvCert) : Bool :=
  cs.all (checkU1DEnv polyCerts sqrtCerts)

/-- Convert `QInt` (`Part3DEval`) to `QVal` (`PolySOSEval`). -/
def qIntToQVal (q : QInt) : QVal := ⟨q.n, q.d⟩

/-- Convert `RatPair` (`Base97Eval`) to `QVal` (`PolySOSEval`). -/
def rpToQVal (q : RatPair) : QVal := ⟨q.1, q.2⟩

/-- Convert `QVal` (`PolySOSEval`) to `RatPair` (`Base97Eval`). -/
def qValToRP (q : QVal) : RatPair := (q.num, q.den)

/-- Convert `QVal` (`PolySOSEval`) to `QInt` (`Part3DEval`). -/
def qValToQInt (q : QVal) : QInt := ⟨q.num, q.den⟩

/-- Map `LeafPolyBridge.LorenzChan` to `SOSChannelEval.ChannelKind`. -/
def lorenzChanToKind : LorenzChan → ChannelKind
  | .b       => .chB
  | .oneSubB => .chOneSubB
  | .u       => .chU
  | .v       => .chV
  | .f       => .chF

/-- Target upper mean `μ_hi` for each of the 5 channels on `[bLo, bHi]` (`.f` uses `1/2`). -/
def channelMuQ (ch : LorenzChan) (bLo bHi : QInt) : QVal :=
  channelMuHi (lorenzChanToKind ch) (qIntToQVal bLo) (qIntToQVal bHi)

/-- Domain sanity on a leaf box's `(rHi, bLo, bHi)`: `0 ≤ rHi`, `0 ≤ bLo ≤ bHi ≤ 1`. -/
def boxDomOk (rHi bLo bHi : QInt) : Bool :=
  YuQ9.Cert.band (qNonneg (qIntToQVal rHi))
    (YuQ9.Cert.band (qLe ⟨0, 1⟩ (qIntToQVal bLo))
      (YuQ9.Cert.band (qLe (qIntToQVal bLo) (qIntToQVal bHi))
        (qLe (qIntToQVal bHi) ⟨1, 1⟩)))

/-- Check whether `U1DSummary` `s` validly bounds channel cut `u` on `[0, rHi] × [bLo, bHi]`:
`rHi ≤ s.rAnc`, `channelMuQ u.ch bLo bHi ≤ s.mu`, `u.tau = s.tau`, `0 ≤ u.w`, and `u.rhs` valid. -/
def summaryCoversCut (rHi bLo bHi : QInt) (u : LorenzCutUse) (s : U1DSummary) : Bool :=
  YuQ9.Cert.band (qLe (qIntToQVal rHi) s.rAnc)
    (YuQ9.Cert.band (qLe (channelMuQ u.ch bLo bHi) s.mu)
      (YuQ9.Cert.band (qEq (rpToQVal u.tau) s.tau)
        (YuQ9.Cert.band (qNonneg (rpToQVal u.w))
          (qValid (rpToQVal u.rhs)))))

/-- Scan `summaries` and return a matching `s` with minimal `s.uBound` (if any exists). -/
def findBestSummaryAux (rHi bLo bHi : QInt) (u : LorenzCutUse) :
    List U1DSummary → Option U1DSummary → Option U1DSummary
  | [], best => best
  | s :: rest, best =>
    if summaryCoversCut rHi bLo bHi u s then
      match best with
      | none => findBestSummaryAux rHi bLo bHi u rest (some s)
      | some b =>
        if qLe s.uBound b.uBound then
          findBestSummaryAux rHi bLo bHi u rest (some s)
        else
          findBestSummaryAux rHi bLo bHi u rest (some b)
    else
      findBestSummaryAux rHi bLo bHi u rest best

def findBestSummary (rHi bLo bHi : QInt) (u : LorenzCutUse)
    (summaries : List U1DSummary) : Option U1DSummary :=
  findBestSummaryAux rHi bLo bHi u summaries none

/-! ## 1. Pointwise Lorenz Cut Verification (`checkLeafLorenzPointwise`) -/

/-- Pure-kernel pointwise check: every Lorenz cut `u ∈ lf.lorenz` is bounded by some
`s ∈ summaries` with `s.uBound ≤ u.rhs`. -/
def checkLeafLorenzPointwise (summaries : List U1DSummary) (lf : CertLeafData) : Bool :=
  if lf.lorenz.isEmpty then true
  else
    YuQ9.Cert.band (boxDomOk lf.box.rHi lf.box.bLo lf.box.bHi)
      (lf.lorenz.all fun u =>
        match findBestSummary lf.box.rHi lf.box.bLo lf.box.bHi u summaries with
        | none => false
        | some s => qLe s.uBound (rpToQVal u.rhs))

/-- Check that every leaf in a standard shard passes pointwise Lorenz verification. -/
def checkShardLorenzPointwise (summaries : List U1DSummary) (lfs : List CertLeafData) : Bool :=
  lfs.all (checkLeafLorenzPointwise summaries)

/-! ## 2. Leaf-Sum Lorenz Verification (`checkLeafLorenzSum`, for Smooth Leaves!) -/

/-- Accumulate exact rational `∑ u.w * (s.uBound - u.rhs)` over `lorenz` via `findBestSummary`. -/
def foldLorenzDelta (summaries : List U1DSummary) (rHi bLo bHi : QInt) :
    List LorenzCutUse → QInt → Option QInt
  | [], acc => some acc
  | u :: rest, acc =>
    match findBestSummary rHi bLo bHi u summaries with
    | none => none
    | some s =>
      let diff := qSubN (qValToQInt s.uBound) (rpToQ u.rhs)
      let term := qMulN (rpToQ u.w) diff
      foldLorenzDelta summaries rHi bLo bHi rest (qAddN acc term)

/-- Pure-kernel leaf-sum Lorenz check: every `u ∈ lf.lorenz` is covered by `summaries` and
`∑ u.w * s.uBound ≤ ∑ u.w * u.rhs` (`delta ≤ 0`) in exact rational arithmetic! -/
def checkLeafLorenzSum (summaries : List U1DSummary) (lf : CertLeafData) : Bool :=
  if lf.lorenz.isEmpty then true
  else
    if !boxDomOk lf.box.rHi lf.box.bLo lf.box.bHi then false
    else
      match foldLorenzDelta summaries lf.box.rHi lf.box.bLo lf.box.bHi lf.lorenz QInt.zero with
      | none => false
      | some delta => YuQ9.Cert.qLe delta QInt.zero

/-- Check that every smooth leaf in a shard passes leaf-sum Lorenz verification. -/
def checkSmoothShardLorenzSum (summaries : List U1DSummary) (lfs : List SmoothLeafData) : Bool :=
  lfs.all fun lf => checkLeafLorenzSum summaries lf.base

/-- Check that all smooth shards of a slab pass leaf-sum Lorenz verification. -/
def checkSmoothShardsLorenzSum (summaries : List U1DSummary)
    (shs : List (List SmoothLeafData)) : Bool :=
  shs.all (checkSmoothShardLorenzSum summaries)

/-! ## 3. Frozen-Dual Slack Patching (`checkShardLorenzOrPatch`, for Standard Shards!) -/

/-- Replace each `u.rhs` in `lorenz` with the certified `s.uBound` from `summaries`. -/
def patchLorenzList (summaries : List U1DSummary) (rHi bLo bHi : QInt) :
    List LorenzCutUse → Option (List LorenzCutUse)
  | [] => some []
  | u :: rest =>
    match findBestSummary rHi bLo bHi u summaries with
    | none => none
    | some s =>
      match patchLorenzList summaries rHi bLo bHi rest with
      | none => none
      | some rest' => some ({ u with rhs := qValToRP s.uBound } :: rest')

/-- Hybrid single-leaf checker: fast-path `checkLeafLorenzPointwise` (`< 1 ms`), falling back on
the few pointwise-exceeding leaves to `checkCertLeaf` with `u.rhs := s.uBound` against the exact
same already-compiled `Poly3DSpec` triple `(sM1, s0, sP1)`! -/
def checkLeafLorenzOrPatch (summaries : List U1DSummary) (fTable : List FourierCutEntry)
    (allow1 allow2 : Bool) (lf : CertLeafData)
    (sM1 s0 sP1 : YuQ9.Cert.Poly3D.Poly3DSpec) : Bool :=
  if checkLeafLorenzPointwise summaries lf then true
  else
    if !boxDomOk lf.box.rHi lf.box.bLo lf.box.bHi then false
    else
      match patchLorenzList summaries lf.box.rHi lf.box.bLo lf.box.bHi lf.lorenz with
      | none => false
      | some lor' =>
        checkCertLeaf fTable allow1 allow2 { lf with lorenz := lor' } sM1 s0 sP1

/-- Lockstep shard checker combining pointwise fast-path + frozen-dual slack patching against
an already-compiled `Poly3D` shard `entries` WITHOUT rebuilding `Poly3DCert`! -/
def checkShardLorenzOrPatch (summaries : List U1DSummary) (fTable : List FourierCutEntry)
    (allow1 allow2 : Bool) :
    List CertLeafData →
    List (Nat × Int × YuQ9.Cert.Poly3D.Poly3DSpec × YuQ9.Cert.Poly3D.Poly3DCert) → Bool
  | [], [] => true
  | lf :: lfs, (id1, c1, s1, _) :: (id2, c2, s2, _) :: (id3, c3, s3, _) :: es =>
    YuQ9.Cert.band (Nat.beq lf.lid id1)
    (YuQ9.Cert.band (Nat.beq lf.lid id2)
    (YuQ9.Cert.band (Nat.beq lf.lid id3)
    (YuQ9.Cert.band (YuQ9.Cert.intBeq c1 (-1))
    (YuQ9.Cert.band (YuQ9.Cert.intBeq c2 0)
    (YuQ9.Cert.band (YuQ9.Cert.intBeq c3 1)
    (YuQ9.Cert.band (checkLeafLorenzOrPatch summaries fTable allow1 allow2 lf s1 s2 s3)
                    (checkShardLorenzOrPatch summaries fTable allow1 allow2 lfs es)))))))
  | _, _ => false

end YuQ9.Interior.LorenzAdapter


