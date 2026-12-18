-- Prove2me | Definitions.hex_8e.hex_66.Def_YuQ9_Cert_Ball96Ext
-- name    : YuQ9_Cert_Ball96Ext
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T03:10:31.104098+00:00
-- url     : https://prove2.me/theorems/8e6637bd-ae69-5856-90fa-1ecbd93fd2f7
-- title:
--   YuQ9.Cert.Ball96Ext: verbatim lift of upstream YuQ9/Cert/Ball96Ext.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Ball96Ext.lean (37218 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*), Mathlib module imports are kept as they are, and the body is otherwise byte-identical to upstream: 76 public constants, 5 private. Absolute-value bars were left exactly as upstream wrote them, because no module in this card's import closure defines its own abs (the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream). Verified against the 530-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_2d.hex_e9.Def_YuHalf_Cert_Ball96
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Ball96Ext`: Transcendental 96-Bit Ball Arithmetic (Computational Core)

Pure Lean 4 core (`Init` + `YuHalf.Cert.Ball96` only — **ZERO Mathlib imports**) so every
computational certificate using `decide +kernel` runs at full GMP speed.

Extends `YuHalf.Cert.B` with proved-sound operations (soundness proofs in
`YuQ9/Cert/Ball96ExtSound.lean`):
* `B.powNat`, `B.scalePow2`: exact/outward natural powers and `2^k` (`k : Int`) bit-shifts.
* High-precision (~88–92 bit) pre-evaluated constants verified by `decide +kernel`:
  `B.ln2Ball` (`2 · artanh(1/3)`), `B.piBall` (Machin's `16 · arctan(1/5) - 4 · arctan(1/239)`),
  `B.halfPiBall`, `B.twoPiBall`, `B.sqrt2Ball`, `B.sqrtPiBall`, `B.invSqrtPiBall`,
  `B.sqrt2DivPiBall`.
* `B.exp`: `Real.exp x` on `(-∞, 69]` (covering `[-64, 64]` with ~88-bit precision via
  `x = k · ln 2 + r`, `|r| ≤ 1/2`, degree-24 Taylor Horner + `2^k` shift, and `[0, 2⁻⁹⁵]` for
  `x ≤ -67`), using endpoint monotonicity for zero wrapping on intervals.
* `B.log`: `Real.log x` on `(0, ∞)` via power-of-2 reduction `x = m · 2^k` (`m ∈ [3/4, 3/2]`)
  and 22-term `artanh` series on `|u| ≤ 1/5`, using endpoint monotonicity for zero wrapping.
* `B.sin`, `B.cos`, `B.cos2pi`: `π/2` quadrant reduction + degree-34/35 alternating Taylor
  series on `|r| ≤ 2`, clamped to `[-1, 1]` (safe on arbitrary wide balls).
* `B.rpow`: `x ^ y = exp (y * log x)` for strictly positive `x`.
* `B.h2Ball`: binary entropy `h2 p = -(p ln p + (1 - p) ln(1 - p))` on `[0, 1]` using
  unimodality at `1/2` and exact boundary handling at `0, 1/2, 1`.
* `B.erfc`, `B.erf`, `B.Phi`, `B.PhiNeg`: complementary error function and standard Gaussian CDF
  across all `ℝ` via endpoint monotonicity, symmetry, Taylor series (`N = 48 / 64 / 96` on
  `[0, 2]`, `(2, 3]`, `(3, 4.5]`), alternating asymptotic bracket `[S₁₆, S₁₇]` on `(4.5, 9]`,
  and `[0, 2⁻⁹⁵]` tail on `(9, ∞)`.
-/

namespace YuHalf.Cert
namespace B

/-! ## Utility Constants & Basic Operations -/

/-- Exact `[-1, 1]`. -/
def unitSym : B := ⟨cO, cS, true⟩

/-- Exact `[0, 1]` (`mid = 1/2`, `rad = 1/2`). -/
def unitPos : B := ⟨Nat.add cO (Nat.shiftRight cS 1), Nat.shiftRight cS 1, true⟩

/-- Exact `-1`. -/
def negOne : B := ⟨Nat.sub cO cS, 0, true⟩

/-- Exact `-2`. -/
def negTwo : B := ⟨Nat.sub cO (Nat.shiftLeft cS 1), 0, true⟩

/-- Exact `-1/2`. -/
def negHalf : B := ⟨Nat.sub cO (Nat.shiftRight cS 1), 0, true⟩

/-- Exact `9/2`. -/
def nineHalves : B := ⟨Nat.add cO (Nat.add (Nat.shiftLeft cS 2) (Nat.shiftRight cS 1)), 0, true⟩

/-- Exact `9`. -/
def nine : B := ⟨Nat.add cO (Nat.mul 9 cS), 0, true⟩

/-- Exact `-67`. -/
def neg67 : B := ⟨Nat.sub cO (Nat.mul 67 cS), 0, true⟩

/-- Structural natural power `x ^ n` (propagates `a.ok`). -/
def powNat (a : B) : Nat → B
  | 0 => ⟨Nat.add cO cS, 0, a.ok⟩
  | 1 => a
  | n + 1 => B.withStrict (powNat a n) fun p => B.mul p a

/-- Exact/outward scaling by `2 ^ k` (`k : Int`), sound for all `a : B` and `k : Int`. -/
def scalePow2 (a : B) (k : Int) : B :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  match k with
  | Int.ofNat n =>
    let pS := Nat.shiftLeft mPos n
    let nS := Nat.shiftLeft mNeg n
    let M' := Nat.sub (Nat.add cO pS) nS
    let R' := Nat.add (Nat.shiftLeft a.R n) (Nat.sub nS (Nat.add cO pS))
    ⟨M', R', a.ok⟩
  | Int.negSucc n =>
    let s := Nat.add n 1
    let pS := Nat.shiftRight mPos s
    let nS := Nat.shiftRight mNeg s
    let M' := Nat.sub (Nat.add cO pS) nS
    let R' := Nat.add (Nat.add (Nat.shiftRight a.R s) 2) (Nat.sub nS (Nat.add cO pS))
    ⟨M', R', a.ok⟩

/-! ## Pre-Evaluated Rational Coefficient Tables (Kernel-Verified) -/

/-- Pre-evaluated `B.ofRat 1 (k + 1)` for `k = 0..24`. -/
def invNatB : Nat → B
  | 0  => ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
  | 1  => ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
  | 2  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 3  => ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
  | 4  => ⟨6277101735386680763835789423223512048605208311982743302963, 1, true⟩
  | 5  => ⟨6277101735386680763835789423220871109854732834062958504618, 1, true⟩
  | 6  => ⟨6277101735386680763835789423218984725032964635548826505801, 1, true⟩
  | 7  => ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
  | 8  => ⟨6277101735386680763835789423216469545270607037529983840711, 1, true⟩
  | 9  => ⟨6277101735386680763835789423215589232353781878223388907929, 1, true⟩
  | 10 => ⟨6277101735386680763835789423214868976330924929699811235653, 1, true⟩
  | 11 => ⟨6277101735386680763835789423214268762978544139263496508757, 1, true⟩
  | 12 => ⟨6277101735386680763835789423213760890141914239663537893691, 1, true⟩
  | 13 => ⟨6277101735386680763835789423213325570567660040006430509348, 1, true⟩
  | 14 => ⟨6277101735386680763835789423212948293603306400303604109585, 1, true⟩
  | 15 => ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
  | 16 => ⟨6277101735386680763835789423212326896250253346675419451151, 1, true⟩
  | 17 => ⟨6277101735386680763835789423212067980686481240997009176803, 1, true⟩
  | 18 => ⟨6277101735386680763835789423211836319392579883284747352387, 1, true⟩
  | 19 => ⟨6277101735386680763835789423211627824228068661343711710412, 1, true⟩
  | 20 => ⟨6277101735386680763835789423211439185745891841492298510531, 1, true⟩
  | 21 => ⟨6277101735386680763835789423211267696216640187081922874274, 1, true⟩
  | 22 => ⟨6277101735386680763835789423211111118820366937402884249867, 1, true⟩
  | 23 => ⟨6277101735386680763835789423210967589540449791863765510826, 1, true⟩
  | 24 => ⟨6277101735386680763835789423210835542602926017967776270909, 1, true⟩
  | k  => B.ofRat 1 (Nat.add k 1)

private theorem invNatB_fin : ∀ kf : Fin 25,
    invNatB kf.val = B.ofRat 1 (Nat.add kf.val 1) := by
  decide +kernel

theorem invNatB_eq (k : Nat) : invNatB k = B.ofRat 1 (Nat.add k 1) := by
  by_cases h : k < 25
  · exact invNatB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 25 := ⟨k - 25, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat 1 (2 * k + 1)` for `k = 0..31`. -/
def invOddB : Nat → B
  | 0  => ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
  | 1  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 2  => ⟨6277101735386680763835789423223512048605208311982743302963, 1, true⟩
  | 3  => ⟨6277101735386680763835789423218984725032964635548826505801, 1, true⟩
  | 4  => ⟨6277101735386680763835789423216469545270607037529983840711, 1, true⟩
  | 5  => ⟨6277101735386680763835789423214868976330924929699811235653, 1, true⟩
  | 6  => ⟨6277101735386680763835789423213760890141914239663537893691, 1, true⟩
  | 7  => ⟨6277101735386680763835789423212948293603306400303604109585, 1, true⟩
  | 8  => ⟨6277101735386680763835789423212326896250253346675419451151, 1, true⟩
  | 9  => ⟨6277101735386680763835789423211836319392579883284747352387, 1, true⟩
  | 10 => ⟨6277101735386680763835789423211439185745891841492298510531, 1, true⟩
  | 11 => ⟨6277101735386680763835789423211111118820366937402884249867, 1, true⟩
  | 12 => ⟨6277101735386680763835789423210835542602926017967776270909, 1, true⟩
  | 13 => ⟨6277101735386680763835789423210600792491772642152684288834, 1, true⟩
  | 14 => ⟨6277101735386680763835789423210398421706295594036225683597, 1, true⟩
  | 15 => ⟨6277101735386680763835789423210222163280234939225116575810, 1, true⟩
  | 16 => ⟨6277101735386680763835789423210067269511878606209293420481, 1, true⟩
  | 17 => ⟨6277101735386680763835789423209930077888477282680992911477, 1, true⟩
  | 18 => ⟨6277101735386680763835789423209807717791930156290887052094, 1, true⟩
  | 19 => ⟨6277101735386680763835789423209697907448875042863868973161, 1, true⟩
  | 20 => ⟨6277101735386680763835789423209598810310020428307779487294, 1, true⟩
  | 21 => ⟨6277101735386680763835789423209508931509663917431326232671, 1, true⟩
  | 22 => ⟨6277101735386680763835789423209427041936005763077224378459, 1, true⟩
  | 23 => ⟨6277101735386680763835789423209352121687765323987301405456, 1, true⟩
  | 24 => ⟨6277101735386680763835789423209283317378156757476147654739, 1, true⟩
  | 25 => ⟨6277101735386680763835789423209219909484988078534496158981, 1, true⟩
  | 26 => ⟨6277101735386680763835789423209161287093190620645044776109, 1, true⟩
  | 27 => ⟨6277101735386680763835789423209106928148069341511189857447, 1, true⟩
  | 28 => ⟨6277101735386680763835789423209056383865763590737605459393, 1, true⟩
  | 29 => ⟨6277101735386680763835789423209009266314461619677484410359, 1, true⟩
  | 30 => ⟨6277101735386680763835789423208965238438654859834420479294, 1, true⟩
  | 31 => ⟨6277101735386680763835789423208924005983534243473455845441, 1, true⟩
  | k  => B.ofRat 1 (Nat.add (Nat.mul 2 k) 1)

private theorem invOddB_fin : ∀ kf : Fin 32,
    invOddB kf.val = B.ofRat 1 (Nat.add (Nat.mul 2 kf.val) 1) := by
  decide +kernel

theorem invOddB_eq (k : Nat) : invOddB k = B.ofRat 1 (Nat.add (Nat.mul 2 k) 1) := by
  by_cases h : k < 32
  · exact invOddB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 32 := ⟨k - 32, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat 1 ((2 * k + 1) * (2 * k + 2))` for `k = 0..17`. -/
def cosRatioB : Nat → B
  | 0  => ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
  | 1  => ⟨6277101735386680763835789423214268762978544139263496508757, 1, true⟩
  | 2  => ⟨6277101735386680763835789423210307354852830922383819311240, 1, true⟩
  | 3  => ⟨6277101735386680763835789423209081204718681593349633512009, 1, true⟩
  | 4  => ⟨6277101735386680763835789423208546729019180603770629445677, 1, true⟩
  | 5  => ⟨6277101735386680763835789423208266629454736234900349239792, 1, true⟩
  | 6  => ⟨6277101735386680763835789423208101735676609644121141897238, 1, true⟩
  | 7  => ⟨6277101735386680763835789423207996533446164879204007612689, 1, true⟩
  | 8  => ⟨6277101735386680763835789423207925331666127550142444787243, 1, true⟩
  | 9  => ⟨6277101735386680763835789423207874911266866666405070154870, 1, true⟩
  | 10 => ⟨6277101735386680763835789423207837905631607098874410149152, 1, true⟩
  | 11 => ⟨6277101735386680763835789423207809945382272590003153251936, 1, true⟩
  | 12 => ⟨6277101735386680763835789423207788305583146620368024580511, 1, true⟩
  | 13 => ⟨6277101735386680763835789423207771215259120344381486290608, 1, true⟩
  | 14 => ⟨6277101735386680763835789423207757482955820116116440885252, 1, true⟩
  | 15 => ⟨6277101735386680763835789423207746283201664178675318327362, 1, true⟩
  | 16 => ⟨6277101735386680763835789423207737029437929655103600951354, 1, true⟩
  | 17 => ⟨6277101735386680763835789423207729295596414384414505579523, 1, true⟩
  | k  => B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 2))

private theorem cosRatioB_fin : ∀ kf : Fin 18,
    cosRatioB kf.val =
      B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 kf.val) 1) (Nat.add (Nat.mul 2 kf.val) 2)) := by
  decide +kernel

theorem cosRatioB_eq (k : Nat) :
    cosRatioB k = B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 1) (Nat.add (Nat.mul 2 k) 2)) := by
  by_cases h : k < 18
  · exact cosRatioB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 18 := ⟨k - 18, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat 1 ((2 * k + 2) * (2 * k + 3))` for `k = 0..17`. -/
def sinRatioB : Nat → B
  | 0  => ⟨6277101735386680763835789423220871109854732834062958504618, 1, true⟩
  | 1  => ⟨6277101735386680763835789423211627824228068661343711710412, 1, true⟩
  | 2  => ⟨6277101735386680763835789423209552800924123642978166511713, 1, true⟩
  | 3  => ⟨6277101735386680763835789423208766807248386893597278178872, 1, true⟩
  | 4  => ⟨6277101735386680763835789423208386672125212392987612185171, 1, true⟩
  | 5  => ⟨6277101735386680763835789423208174288938985344063993127962, 1, true⟩
  | 6  => ⟨6277101735386680763835789423208043693066709084166860912659, 1, true⟩
  | 7  => ⟨6277101735386680763835789423207957696111599063352246071536, 1, true⟩
  | 8  => ⟨6277101735386680763835789423207898077396256802176296337312, 1, true⟩
  | 9  => ⟨6277101735386680763835789423207855054584532264315447712777, 1, true⟩
  | 10 => ⟨6277101735386680763835789423207822993498628694143073137303, 1, true⟩
  | 11 => ⟨6277101735386680763835789423207798463039879218360023752813, 1, true⟩
  | 12 => ⟨6277101735386680763835789423207779276732717644375136427355, 1, true⟩
  | 13 => ⟨6277101735386680763835789423207763987731067592663041340421, 1, true⟩
  | 14 => ⟨6277101735386680763835789423207751607674951427622737248326, 1, true⟩
  | 15 => ⟨6277101735386680763835789423207741442771403043268573853758, 1, true⟩
  | 16 => ⟨6277101735386680763835789423207732994390182557352768583442, 1, true⟩
  | 17 => ⟨6277101735386680763835789423207725896704843630903669305651, 1, true⟩
  | k  => B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 2) (Nat.add (Nat.mul 2 k) 3))

private theorem sinRatioB_fin : ∀ kf : Fin 18,
    sinRatioB kf.val =
      B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 kf.val) 2) (Nat.add (Nat.mul 2 kf.val) 3)) := by
  decide +kernel

theorem sinRatioB_eq (k : Nat) :
    sinRatioB k = B.ofRat 1 (Nat.mul (Nat.add (Nat.mul 2 k) 2) (Nat.add (Nat.mul 2 k) 3)) := by
  by_cases h : k < 18
  · exact sinRatioB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 18 := ⟨k - 18, by omega⟩
    rfl

/-- Pre-evaluated `B.ofRat (2 * m - 1) ((2 * m + 1) * m)` for `m = k + 1`, `k = 0..95`. -/
def erfRatioExtB : Nat → B
  | 0  => ⟨6277101735386680763835789423234075803607110223661882496341, 1, true⟩
  | 1  => ⟨6277101735386680763835789423231434864856634745742097697996, 1, true⟩
  | 2  => ⟨6277101735386680763835789423226530264320037429605354501071, 1, true⟩
  | 3  => ⟨6277101735386680763835789423223071892146795732329445836572, 1, true⟩
  | 4  => ⟨6277101735386680763835789423220631024513780517888432613860, 1, true⟩
  | 5  => ⟨6277101735386680763835789423218839618508213235663124044353, 1, true⟩
  | 6  => ⟨6277101735386680763835789423217475617175550076737520906747, 1, true⟩
  | 7  => ⟨6277101735386680763835789423216404816379664011110381272124, 1, true⟩
  | 8  => ⟨6277101735386680763835789423215542900095001606680936543046, 1, true⟩
  | 9  => ⟨6277101735386680763835789423214834678425074598817736108402, 1, true⟩
  | 10 => ⟨6277101735386680763835789423214242666745831930983656738022, 1, true⟩
  | 11 => ⟨6277101735386680763835789423213740575228449043679539549088, 1, true⟩
  | 12 => ⟨6277101735386680763835789423213309447620465440019130235854, 1, true⟩
  | 13 => ⟨6277101735386680763835789423212935284052811447210403199248, 1, true⟩
  | 14 => ⟨6277101735386680763835789423212607527312922467668793167863, 1, true⟩
  | 15 => ⟨6277101735386680763835789423212318069583306570345473646343, 1, true⟩
  | 16 => ⟨6277101735386680763835789423212060583098944895120483168965, 1, true⟩
  | 17 => ⟨6277101735386680763835789423211830058276528495238470005781, 1, true⟩
  | 18 => ⟨6277101735386680763835789423211622478198209399242659514464, 1, true⟩
  | 19 => ⟨6277101735386680763835789423211434584807302162959337212972, 1, true⟩
  | 20 => ⟨6277101735386680763835789423211263708088052939304937394361, 1, true⟩
  | 21 => ⟨6277101735386680763835789423211107639322671976298905613769, 1, true⟩
  | 22 => ⟨6277101735386680763835789423210964535725983469618252346166, 1, true⟩
  | 23 => ⟨6277101735386680763835789423210832847767466349112756082339, 1, true⟩
  | 24 => ⟨6277101735386680763835789423210711263132315407242139339222, 1, true⟩
  | 25 => ⟨6277101735386680763835789423210598663045916751588323875354, 1, true⟩
  | 26 => ⟨6277101735386680763835789423210494087895793834964006115163, 1, true⟩
  | 27 => ⟨6277101735386680763835789423210396709923335731787120300658, 1, true⟩
  | 28 => ⟨6277101735386680763835789423210305811346839995745642932048, 1, true⟩
  | 29 => ⟨6277101735386680763835789423210220766697077628025793580147, 1, true⟩
  | 30 => ⟨6277101735386680763835789423210141028449191145740637780161, 1, true⟩
  | 31 => ⟨6277101735386680763835789423210066115255431720073838969084, 1, true⟩
  | 32 => ⟨6277101735386680763835789423209995602245922690933315542643, 1, true⟩
  | 33 => ⟨6277101735386680763835789423209929112985755150610141693063, 1, true⟩
  | 34 => ⟨6277101735386680763835789423209866312767741456252346196024, 1, true⟩
  | 35 => ⟨6277101735386680763835789423209806902989156345517741370001, 1, true⟩
  | 36 => ⟨6277101735386680763835789423209750616413541497308837651048, 1, true⟩
  | 37 => ⟨6277101735386680763835789423209697213159282930902693363297, 1, true⟩
  | 38 => ⟨6277101735386680763835789423209646477288203660625898480496, 1, true⟩
  | 39 => ⟨6277101735386680763835789423209598213892055099609062282055, 1, true⟩
  | 40 => ⟨6277101735386680763835789423209552246594173079299496475863, 1, true⟩
  | 41 => ⟨6277101735386680763835789423209508415398905567719010464682, 1, true⟩
  | 42 => ⟨6277101735386680763835789423209466574833633837592997687389, 1, true⟩
  | 43 => ⟨6277101735386680763835789423209426592337988998440193431098, 1, true⟩
  | 44 => ⟨6277101735386680763835789423209388346862738723107703722073, 1, true⟩
  | 45 => ⟨6277101735386680763835789423209351727647189024342719061629, 1, true⟩
  | 46 => ⟨6277101735386680763835789423209316633149125115997337891928, 1, true⟩
  | 47 => ⟨6277101735386680763835789423209282970105545975407201754150, 1, true⟩
  | 48 => ⟨6277101735386680763835789423209250652705918347112266581166, 1, true⟩
  | 49 => ⟨6277101735386680763835789423209219601862536072072303988358, 1, true⟩
  | 50 => ⟨6277101735386680763835789423209189744564936959426331855173, 1, true⟩
  | 51 => ⟨6277101735386680763835789423209161013307294863286769865805, 1, true⟩
  | 52 => ⟨6277101735386680763835789423209133345579343234174371687077, 1, true⟩
  | 53 => ⟨6277101735386680763835789423209106683412757463513050687324, 1, true⟩
  | 54 => ⟨6277101735386680763835789423209080972976074496519349220608, 1, true⟩
  | 55 => ⟨6277101735386680763835789423209056164212197944696791051847, 1, true⟩
  | 56 => ⟨6277101735386680763835789423209032210513356492541543355975, 1, true⟩
  | 57 => ⟨6277101735386680763835789423209009068429078167544384874565, 1, true⟩
  | 58 => ⟨6277101735386680763835789423208986697403333784799947437292, 1, true⟩
  | 59 => ⟨6277101735386680763835789423208965059537506609226242740181, 1, true⟩
  | 60 => ⟨6277101735386680763835789423208944119376276007551975179028, 1, true⟩
  | 61 => ⟨6277101735386680763835789423208923843713872155886486887849, 1, true⟩
  | 62 => ⟨6277101735386680763835789423208904201418476309630787792959, 1, true⟩
  | 63 => ⟨6277101735386680763835789423208885163272814694812191015039, 1, true⟩
  | 64 => ⟨6277101735386680763835789423208866701829230382755234415373, 1, true⟩
  | 65 => ⟨6277101735386680763835789423208848791277722114346098110240, 1, true⟩
  | 66 => ⟨6277101735386680763835789423208831407325616600561319349313, 1, true⟩
  | 67 => ⟨6277101735386680763835789423208814527087695256140196860823, 1, true⟩
  | 68 => ⟨6277101735386680763835789423208798128985730922959531908495, 1, true⟩
  | 69 => ⟨6277101735386680763835789423208782192656507698053244503685, 1, true⟩
  | 70 => ⟨6277101735386680763835789423208766698867499862035263676394, 1, true⟩
  | 71 => ⟨6277101735386680763835789423208751629439476114988543783480, 1, true⟩
  | 72 => ⟨6277101735386680763835789423208736967175374578650136821422, 1, true⟩
  | 73 => ⟨6277101735386680763835789423208722695794863775465871168138, 1, true⟩
  | 74 => ⟨6277101735386680763835789423208708799874066295351578711447, 1, true⟩
  | 75 => ⟨6277101735386680763835789423208695264789976180186138497803, 1, true⟩
  | 76 => ⟨6277101735386680763835789423208682076669149113810646345690, 1, true⟩
  | 77 => ⟨6277101735386680763835789423208669222340287093355672542644, 1, true⟩
  | 78 => ⟨6277101735386680763835789423208656689290377059064956923548, 1, true⟩
  | 79 => ⟨6277101735386680763835789423208644465624076564780600777500, 1, true⟩
  | 80 => ⟨6277101735386680763835789423208632540026069491146800594544, 1, true⟩
  | 81 => ⟨6277101735386680763835789423208620901726141481938369151765, 1, true⟩
  | 82 => ⟨6277101735386680763835789423208609540466748606263539220478, 1, true⟩
  | 83 => ⟨6277101735386680763835789423208598446472874051422200322962, 1, true⟩
  | 84 => ⟨6277101735386680763835789423208587610423986725719852120574, 1, true⟩
  | 85 => ⟨6277101735386680763835789423208577023427932753358274062264, 1, true⟩
  | 86 => ⟨6277101735386680763835789423208566676996606198513537508193, 1, true⟩
  | 87 => ⟨6277101735386680763835789423208556563023259159094162285835, 1, true⟩
  | 88 => ⟨6277101735386680763835789423208546673761323794709094915834, 1, true⟩
  | 89 => ⟨6277101735386680763835789423208537001804630049524147733713, 1, true⟩
  | 90 => ⟨6277101735386680763835789423208527540068912932310334366076, 1, true⟩
  | 91 => ⟨6277101735386680763835789423208518281774512340690804110011, 1, true⟩
  | 92 => ⟨6277101735386680763835789423208509220430176668226601681593, 1, true⟩
  | 93 => ⟨6277101735386680763835789423208500349817888903381629510009, 1, true⟩
  | 94 => ⟨6277101735386680763835789423208491663978640699895568258093, 1, true⟩
  | 95 => ⟨6277101735386680763835789423208483157199086040776662259793, 1, true⟩
  | k  =>
    let m := Nat.add k 1
    B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m)

private theorem erfRatioExtB_fin : ∀ kf : Fin 96,
    erfRatioExtB kf.val =
      let m := Nat.add kf.val 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  decide +kernel

theorem erfRatioExtB_eq (k : Nat) :
    erfRatioExtB k =
      let m := Nat.add k 1
      B.ofRat (Int.ofNat (Nat.sub (Nat.mul 2 m) 1)) (Nat.mul (Nat.add (Nat.mul 2 m) 1) m) := by
  by_cases h : k < 96
  · exact erfRatioExtB_fin ⟨k, h⟩
  · obtain ⟨d, rfl⟩ : ∃ d, k = d + 96 := ⟨k - 96, by omega⟩
    rfl

/-! ## Odd-Denominator Horner (`artanh` & `arctan`) and High-Precision Constants -/

/-- Backward Horner loop for `∑_{j=0}^{k-1} w^j / (2*j + 1)` starting from `acc = B.zero`. -/
def oddSeriesHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.add (invOddB k) (B.mul w acc)) fun nxt => oddSeriesHorner w k nxt

/-- Certified `Real.log 2 = 2 · artanh(1/3)` via 32-term series (`R` padded by `1 > 2⁻¹⁰⁵ · 2⁹⁶`). -/
def ln2Raw : B :=
  let u := B.ofRat 1 3
  let w := B.ofRat 1 9
  let s := oddSeriesHorner w 32 B.zero
  let v := B.scalePow2 (B.mul u s) 1
  ⟨v.M, Nat.add v.R 1, v.ok⟩

/-- Certified `Real.arctan (1 / 5)` via 22-term alternating series (`|err| ≤ 5⁻⁴⁵/45 < 2⁻⁹⁶`). -/
def atanInv5Raw : B :=
  let u := B.ofRat 1 5
  let nw := B.ofRat (-1) 25
  let s := oddSeriesHorner nw 22 B.zero
  let v := B.mul u s
  ⟨v.M, Nat.add v.R 1, v.ok⟩

/-- Certified `Real.arctan (1 / 239)` via 7-term alternating series (`|err| ≤ 239⁻¹⁵/15 < 2⁻⁹⁶`). -/
def atanInv239Raw : B :=
  let u := B.ofRat 1 239
  let nw := B.ofRat (-1) 57121
  let s := oddSeriesHorner nw 7 B.zero
  let v := B.mul u s
  ⟨v.M, Nat.add v.R 1, v.ok⟩

/-- Certified `Real.pi = 16 · arctan(1/5) - 4 · arctan(1/239)` (~89-bit accuracy). -/
def piRaw : B :=
  B.sub (B.scalePow2 atanInv5Raw 4) (B.scalePow2 atanInv239Raw 2)

/-- Raw derived constants. -/
def halfPiRaw     : B := B.scalePow2 piRaw (-1)
def twoPiRaw      : B := B.scalePow2 piRaw 1
def sqrt2Raw      : B := B.sqrt B.two
def sqrtPiRaw     : B := B.sqrt piRaw
def invSqrtPiRaw  : B := B.inv sqrtPiRaw
def sqrt2DivPiRaw : B := B.sqrt (B.div B.two piRaw)

/-- Pre-evaluated high-precision constants (verified equal to their raw definitions by `decide +kernel`). -/
def ln2Ball        : B := ⟨6277101735386680763835789423262583193570062917815175984024, 5, true⟩
def piBall         : B := ⟨6277101735386680763835789423456569029414586529694556457512, 60, true⟩
def halfPiBall     : B := ⟨6277101735386680763835789423332117722758470987079295485204, 32, true⟩
def twoPiBall      : B := ⟨6277101735386680763835789423705471642726817614925078402128, 120, true⟩
def sqrt2Ball      : B := ⟨6277101735386680763835789423319711958051927724301498389350, 2, true⟩
def sqrtPiBall     : B := ⟨6277101735386680763835789423348094677850931320519461458443, 19, true⟩
def invSqrtPiBall  : B := ⟨6277101735386680763835789423252366120116532196763239746176, 9, true⟩
def sqrt2DivPiBall : B := ⟨6277101735386680763835789423270881343753267286081275552385, 13, true⟩

theorem ln2Ball_eq        : ln2Ball = ln2Raw               := by decide +kernel
theorem piBall_eq         : piBall = piRaw                 := by decide +kernel
theorem halfPiBall_eq     : halfPiBall = halfPiRaw         := by decide +kernel
theorem twoPiBall_eq      : twoPiBall = twoPiRaw           := by decide +kernel
theorem sqrt2Ball_eq      : sqrt2Ball = sqrt2Raw           := by decide +kernel
theorem sqrtPiBall_eq     : sqrtPiBall = sqrtPiRaw         := by decide +kernel
theorem invSqrtPiBall_eq  : invSqrtPiBall = invSqrtPiRaw   := by decide +kernel
theorem sqrt2DivPiBall_eq : sqrt2DivPiBall = sqrt2DivPiRaw := by decide +kernel

/-! ## Exponential `exp` on `(-∞, 69]` (covering `[-64, 64]`) -/

/-- Backward Horner loop for `∑_{j=0}^{k} r^j / j!` starting from `acc = B.one`. -/
def expHorner (r : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.add B.one (B.mul (B.mul r (invNatB k)) acc)) fun nxt =>
      expHorner r k nxt

/-- Certified `Real.exp r` for `r ∈ [-1/2, 1/2]` via degree-24 Taylor polynomial (`R += 1`). -/
def expSmall (r : B) : B :=
  let okDom := band (B.le negHalf r) (B.le r B.half)
  let poly := expHorner r 24 B.one
  ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩

/-- Untrusted integer hint `k ≈ round(a.mid / ln 2)` clamped to `[-100, 100]` (`2³² / ln 2 ≈ 6196328019`). -/
def expHintK (a : B) : Int :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  let invLn2_32 : Nat := 6196328019
  let half64 : Nat := Nat.shiftLeft 1 63
  bsel (Nat.beq mNeg 0)
    (let q := Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mPos 64) invLn2_32) half64) 64
     Int.ofNat (natMin q 100))
    (let q := Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mNeg 64) invLn2_32) half64) 64
     Int.negOfNat (natMin q 100))

/-- Point/narrow-ball enclosure of `Real.exp x` via `x = k · ln 2 + r` (or `[0, 2⁻⁹⁵]` for `x ≤ -67`). -/
def expPt (p : B) : B :=
  bsel (B.le p neg67)
    (B.fromNonnegBounds 0 1 p.ok)
    (let k := expHintK p
     let r := B.sub p (B.mul (B.ofInt k) ln2Ball)
     B.scalePow2 (expSmall r) k)

/-- Monotone endpoint enclosure of `Real.exp x` for arbitrary balls `a ⊆ (-∞, 69]`. -/
def exp (a : B) : B :=
  bsel (Nat.beq a.R 0) (expPt a)
    (B.withStrict (expPt a.lowerBall) fun lo =>
     B.withStrict (expPt a.upperBall) fun hi =>
     B.hull lo hi)

/-! ## Natural Logarithm `log` on `(0, ∞)` -/

/-- Untrusted bit length `⌊log₂ X⌋` for `X > 0` up to `2⁵¹²`. -/
def bitLenNat (X : Nat) : Nat :=
  let s8 := bsel (Nat.blt (Nat.shiftRight X 256) 1) 0 256
  let X8 := Nat.shiftRight X s8
  let s7 := bsel (Nat.blt (Nat.shiftRight X8 128) 1) 0 128
  let X7 := Nat.shiftRight X8 s7
  let s6 := bsel (Nat.blt (Nat.shiftRight X7 64) 1) 0 64
  let X6 := Nat.shiftRight X7 s6
  let s5 := bsel (Nat.blt (Nat.shiftRight X6 32) 1) 0 32
  let X5 := Nat.shiftRight X6 s5
  let s4 := bsel (Nat.blt (Nat.shiftRight X5 16) 1) 0 16
  let X4 := Nat.shiftRight X5 s4
  let s3 := bsel (Nat.blt (Nat.shiftRight X4 8) 1) 0 8
  let X3 := Nat.shiftRight X4 s3
  let s2 := bsel (Nat.blt (Nat.shiftRight X3 4) 1) 0 4
  let X2 := Nat.shiftRight X3 s2
  let s1 := bsel (Nat.blt (Nat.shiftRight X2 2) 1) 0 2
  let X1 := Nat.shiftRight X2 s1
  let s0 := bsel (Nat.blt (Nat.shiftRight X1 1) 1) 0 1
  Nat.add s8 (Nat.add s7 (Nat.add s6 (Nat.add s5 (Nat.add s4 (Nat.add s3 (Nat.add s2 (Nat.add s1 s0)))))))

/-- Certified enclosure of `Real.log (X / 2^96)` for `X > 0` via `m = X / 2^e ∈ [3/4, 3/2]`
and 22-term `artanh` series on `u = (X - 2^e)/(X + 2^e) ∈ [-1/5, 1/5]`. -/
def logPtNat (X : Nat) : B :=
  bsel (Nat.beq X cS) B.zero
    (let b := bitLenNat X
     let p2b := Nat.shiftLeft 1 b
     let e := bsel (Nat.blt (Nat.mul 2 X) (Nat.mul 3 p2b)) b (Nat.add b 1)
     let p2e := Nat.shiftLeft 1 e
     let okLo := bsel (Nat.blt (Nat.mul 4 X) (Nat.mul 3 p2e)) false true
     let okHi := bsel (Nat.blt (Nat.mul 3 p2e) (Nat.mul 2 X)) false true
     let okDom := band (Nat.blt 0 X) (band okLo okHi)
     let uB := B.ofRat (Int.sub (Int.ofNat X) (Int.ofNat p2e)) (Nat.add X p2e)
     let wB := B.sq uB
     let s := oddSeriesHorner wB 22 B.zero
     let twoUS := B.scalePow2 (B.mul uB s) 1
     let logM : B := ⟨twoUS.M, Nat.add twoUS.R 1, band okDom twoUS.ok⟩
     let k : Int := Int.sub (Int.ofNat e) 96
     B.add logM (B.mul (B.ofInt k) ln2Ball))

/-- Monotone endpoint enclosure of `Real.log x` on strictly positive balls (`B.pos a = true`). -/
def log (a : B) : B :=
  let okPos := B.pos a
  let lo := B.loNat a
  let hi := B.hiNat a
  bsel okPos
    (bsel (Nat.beq lo hi)
      (logPtNat lo)
      (B.withStrict (logPtNat lo) fun lB =>
       B.withStrict (logPtNat hi) fun hB =>
       B.hull lB hB))
    ⟨0, 0, false⟩

/-! ## Trigonometric Functions `sin`, `cos`, and `cos2pi` -/

/-- Backward Horner loop for `∑_{j=0}^{k} (-w)^j / (2*j)!` starting from `acc = B.one`. -/
def cosHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul w (cosRatioB k)) acc)) fun nxt =>
      cosHorner w k nxt

/-- Backward Horner loop for `∑_{j=0}^{k} (-w)^j / (2*j + 1)!` starting from `acc = B.one`. -/
def sinHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul w (sinRatioB k)) acc)) fun nxt =>
      sinHorner w k nxt

/-- Certified `Real.cos r` for `r ∈ [-2, 2]` (`|err| ≤ 2³⁶ / 36! < 2⁻⁹⁶`), clamped to `[-1, 1]`. -/
def cosSmall (r : B) : B :=
  let okDom := band (B.le negTwo r) (B.le r B.two)
  let w := B.sq r
  let poly := cosHorner w 17 B.one
  B.inter ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩ unitSym

/-- Certified `Real.sin r` for `r ∈ [-2, 2]` (`|err| ≤ 2³⁷ / 37! < 2⁻⁹⁶`), clamped to `[-1, 1]`. -/
def sinSmall (r : B) : B :=
  let okDom := band (B.le negTwo r) (B.le r B.two)
  let w := B.sq r
  let poly := B.mul r (sinHorner w 17 B.one)
  B.inter ⟨poly.M, Nat.add poly.R 1, band okDom poly.ok⟩ unitSym

/-- Untrusted quadrant hint `k ≈ round(a.mid / (π / 2))` (`2³² · (2 / π) ≈ 2734260679`). -/
def quadHintK (a : B) : Int :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  let invHalfPi_32 : Nat := 2734260679
  let half64 : Nat := Nat.shiftLeft 1 63
  bsel (Nat.beq mNeg 0)
    (Int.ofNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mPos 64) invHalfPi_32) half64) 64))
    (Int.negOfNat (Nat.shiftRight (Nat.add (Nat.mul (Nat.shiftRight mNeg 64) invHalfPi_32) half64) 64))

/-- Certified `Real.sin x` for all `x ∈ ℝ` via `π/2` quadrant reduction (falls back to `[-1, 1]`). -/
def sin (a : B) : B :=
  let k := quadHintK a
  let r := B.sub a (B.mul (B.ofInt k) halfPiBall)
  let okR := band (B.le negTwo r) (B.le r B.two)
  bsel okR
    (match Int.toNat (Int.emod k 4) with
     | 0 => sinSmall r
     | 1 => cosSmall r
     | 2 => B.neg (sinSmall r)
     | _ => B.neg (cosSmall r))
    ⟨cO, cS, a.ok⟩

/-- Certified `Real.cos x` for all `x ∈ ℝ` via `π/2` quadrant reduction (falls back to `[-1, 1]`). -/
def cos (a : B) : B :=
  let k := quadHintK a
  let r := B.sub a (B.mul (B.ofInt k) halfPiBall)
  let okR := band (B.le negTwo r) (B.le r B.two)
  bsel okR
    (match Int.toNat (Int.emod k 4) with
     | 0 => cosSmall r
     | 1 => B.neg (sinSmall r)
     | 2 => B.neg (cosSmall r)
     | _ => sinSmall r)
    ⟨cO, cS, a.ok⟩

/-- Untrusted integer hint `k ≈ round(4 · a.mid)` for `cos(2π a)`. -/
def quad4HintK (a : B) : Int :=
  let mPos := Nat.sub a.M cO
  let mNeg := Nat.sub cO a.M
  let half94 : Nat := Nat.shiftLeft 1 93
  bsel (Nat.beq mNeg 0)
    (Int.ofNat (Nat.shiftRight (Nat.add mPos half94) 94))
    (Int.negOfNat (Nat.shiftRight (Nat.add mNeg half94) 94))

/-- Certified `Real.cos (2 * Real.pi * x)` with zero `π`-cancellation on large multiples of `1/4`. -/
def cos2pi (a : B) : B :=
  let k := quad4HintK a
  let r := B.mul twoPiBall (B.sub a (B.ofRat k 4))
  let okR := band (B.le negTwo r) (B.le r B.two)
  bsel okR
    (match Int.toNat (Int.emod k 4) with
     | 0 => cosSmall r
     | 1 => B.neg (sinSmall r)
     | 2 => B.neg (cosSmall r)
     | _ => sinSmall r)
    ⟨cO, cS, a.ok⟩

/-! ## Real Power `rpow` and Binary Entropy `h2Ball` -/

/-- Certified `x ^ y = exp (y * log x)` for strictly positive `x` (`B.pos a = true`). -/
def rpow (a b : B) : B :=
  B.exp (B.mul b (B.log a))

/-- Point enclosure of binary entropy `h2 q = -(q ln q + (1 - q) ln(1 - q))` for `q ∈ [0, 1]`. -/
def h2Pt (q : B) : B :=
  bsel (bor (B.exactEq q B.zero) (B.exactEq q B.one))
    ⟨cO, 0, q.ok⟩
    (bsel (B.exactEq q B.half)
      ⟨ln2Ball.M, ln2Ball.R, q.ok⟩
      (let q1 := B.sub B.one q
       B.neg (B.add (B.mul q (B.log q)) (B.mul q1 (B.log q1)))))

/-- Unimodal enclosure of binary entropy `h2 p` on any ball `p ⊆ [0, 1]`. -/
def h2Ball (p : B) : B :=
  let okDom := band (B.nonneg p) (B.le p B.one)
  bsel okDom
    (let pLo := p.lowerBall
     let pHi := p.upperBall
     bsel (B.exactEq pLo pHi)
       (h2Pt pLo)
       (B.withStrict (h2Pt pLo) fun vLo =>
        B.withStrict (h2Pt pHi) fun vHi =>
        let lo := B.min vLo vHi
        let hi := bsel (band (B.lt pLo B.half) (B.lt B.half pHi)) ln2Ball (B.max vLo vHi)
        B.hull lo hi))
    ⟨0, 0, false⟩

/-! ## Complementary Error Function `erfc`, `erf`, and Gaussian CDF `Phi` / `PhiNeg` -/

/-- Backward Horner loop for `∑_{j=0}^{k} (-w)^j / ((2*j + 1) * j!)`. -/
def erfIntExtHorner (w : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul w (erfRatioExtB k)) acc)) fun nxt =>
      erfIntExtHorner w k nxt

/-- Certified `∫₀ᵖ exp(-t²) dt` via `n + 1` Taylor terms with radius pad `pad`. -/
def erfIntSeries (p : B) (n : Nat) (pad : Nat) : B :=
  let w := B.sq p
  let q := erfIntExtHorner w n B.one
  let poly := B.mul p q
  ⟨poly.M, Nat.add poly.R pad, poly.ok⟩

/-- Backward Horner loop for asymptotic series `∑_{j=0}^{k} (-1)^j (2j - 1)!! z^j` (`z = 1/(2p²)`). -/
def erfcAsympHorner (z : B) : Nat → B → B
  | 0, acc => acc
  | k + 1, acc =>
    B.withStrict (B.sub B.one (B.mul (B.mul (B.ofInt (Int.ofNat (Nat.add (Nat.mul 2 k) 1))) z) acc)) fun nxt =>
      erfcAsympHorner z k nxt

/-- Certified `erfc(p)` for nonnegative `p` (`B.nonneg p = true`):
* `p = 0`: exact `1`.
* `p ≤ 2`: 48-term Taylor (`pad = 1`, ~90-bit accuracy).
* `p ≤ 3`: 64-term Taylor (`pad = 32`, ~88-bit accuracy).
* `p ≤ 4.5`: 96-term Taylor (`pad = 2³⁴`, ~62-bit abs accuracy).
* `p ≤ 9` (with `p > 0`): alternating asymptotic bracket `[S₁₆(p), S₁₇(p)]`.
* `p ≥ 9`: `[0, 2⁻⁹⁵]`. -/
def erfcNonnegPt (p : B) : B :=
  bsel (B.nonneg p)
    (bsel (B.exactEq p B.zero)
      ⟨Nat.add cO cS, 0, p.ok⟩
      (let twoDivSqrtPi := B.scalePow2 invSqrtPiBall 1
       bsel (B.le p B.two)
         (B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeries p 47 1))) unitPos)
         (bsel (B.le p B.three)
           (B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeries p 63 32))) unitPos)
           (bsel (B.le p nineHalves)
             (B.inter (B.sub B.one (B.mul twoDivSqrtPi (erfIntSeries p 95 (Nat.shiftLeft 1 34)))) unitPos)
             (bsel (B.le nine p)
               (B.fromNonnegBounds 0 1 p.ok)
               (bsel (B.pos p)
                 (let p2 := B.sq p
                  let z := B.inv (B.scalePow2 p2 1)
                  let aLo := erfcAsympHorner z 15 B.one
                  let aHi := erfcAsympHorner z 16 B.one
                  let pref := B.mul (B.exp (B.neg p2)) (B.div invSqrtPiBall p)
                  B.inter (B.mul pref (B.hull aLo aHi)) unitPos)
                 ⟨unitPos.M, unitPos.R, p.ok⟩))))))
    ⟨0, 0, false⟩

/-- Point/narrow-ball enclosure of `erfc(p)` for any `p : B` using `erfc(-x) = 2 - erfc(x)`. -/
def erfcPt (p : B) : B :=
  bsel (B.nonneg p)
    (erfcNonnegPt p)
    (bsel (B.nonpos p)
      (B.sub B.two (erfcNonnegPt (B.neg p)))
      (B.withStrict (erfcNonnegPt p.upperBall) fun lo =>
       B.withStrict (B.sub B.two (erfcNonnegPt (B.neg p.lowerBall))) fun hi =>
       B.hull lo hi))

/-- Antitone endpoint enclosure of `erfc(x) = (2/√π) ∫_x^∞ exp(-t²) dt` across all `ℝ`. -/
def erfc (a : B) : B :=
  bsel (Nat.beq a.R 0) (erfcPt a)
    (B.withStrict (erfcPt a.upperBall) fun lo =>
     B.withStrict (erfcPt a.lowerBall) fun hi =>
     B.hull lo hi)

/-- Certified `erf(x) = 1 - erfc(x)`. -/
def erf (a : B) : B := B.sub B.one (B.erfc a)

/-- Certified Gaussian upper tail `Φ(-x) = (1/2) erfc(x / √2)`. -/
def PhiNeg (a : B) : B := B.scalePow2 (B.erfc (B.div a sqrt2Ball)) (-1)

/-- Certified standard Gaussian CDF `Φ(x) = (1/2) erfc(-x / √2)`. -/
def Phi (a : B) : B := B.scalePow2 (B.erfc (B.div (B.neg a) sqrt2Ball)) (-1)

end B
end YuHalf.Cert


