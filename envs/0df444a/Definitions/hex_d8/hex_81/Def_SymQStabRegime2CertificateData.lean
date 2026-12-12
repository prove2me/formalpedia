-- Prove2me | Definitions.hex_d8.hex_81.Def_SymQStabRegime2CertificateData
-- name    : SymQStabRegime2CertificateData
-- status  : Definition
-- author  : @bhiaibogf
-- created : 2026-12-12T01:03:58.104372+00:00
-- url     : https://prove2.me/theorems/d881ec38-56b7-5f63-816f-2ae458f2dff4
-- title:
--   Computational data for the half-order continuation certificate
-- statement:
--   Fixed-point interval arithmetic, the bisection checker for the 98 correlation cells in Lemma 4.12, and the quadrature table used to enclose the calibration map.
-- source:
--   Javanmard, Mirrokni and Woodruff, arXiv:2612.11578, Lemma 4.12 and Appendix D.2. Lean source: https://github.com/google-research/symmetric-q-stability-lean/tree/v1.0.0/browse/QStab/Stage2/Cont/Cert (Apache-2.0).

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

-- Assembled from release v1.0.0 of symmetric-q-stability-lean (see the source citation).
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# C-B5 certificate: interval arithmetic core (computational, no Mathlib)

Fixed-point outward-rounded intervals for the kernel checker of `(C)` Lemma `continuationcert`
(`QStab/Stage2/Cont/CertIface.lean`, contract `continuation_cert`; design `scratch/cb5/DESIGN.md`).

* `Iv`: an interval `[lo/S, hi/S]` with `Int` endpoints at scale `S = 2^64` and a validity flag `ok`
  (`ok = false` means "no information", e.g. the explicit value `Iv.bad`). Among the arithmetic primitives on
  valid operands only `inv` produces it, namely for an interval that is not strictly positive (it then returns
  `Iv.bad`); the other primitives propagate the operands' flags, and the elementary evaluators below inherit
  this. The integration evaluators also conjoin admissibility guards into `ok` (`pieceI`: `a ≤ lo ≤ hi`;
  `topI`: `t_K ≤ s0_lo`; `FI`: `s_hi ≤ s0_lo` and `k ≤ K`), so they can return `ok = false` on valid inputs, e.g.
  `(pieceI 1 0 0).ok = false` and `(FI jtab (Iv.pt 1)).ok = false` (regressions in `IvTest.lean`).
  The real semantics (`Iv.mem`, in `IvSound.lean`) is *weak*: `I.mem x :↔ (I.ok = true → lo/S ≤ x ≤ hi/S)`,
  so every operation is sound without side conditions and the final tests `posB`/`negB` demand `ok`.
* All operations round outward (floor for lower ends, ceil for upper ends) and call the kernel-accelerated
  `Nat`/`Int` primitives directly. `isqrt` is Newton's iteration with fuel from a decision-tree guess; its
  result is only *proposed*: `sqrtLoN`/`sqrtHiN` validate it a posteriori (`r² ≤ N`, resp. `N ≤ r²`) with
  trivially valid fallbacks.
* Elementary evaluators: `sigM`, `sigP` (`σ_∓ = (1 ∓ x)/2`), `rs` (`σ^{-1/2}`), `phiOf`, `dphiOf`, `ddphiOf`
  (`φ, φ', φ''` from `σ_∓^{-1/2}`), `DI` (`D(x) = √(1+√(1-x²))`), `eI` (`e(s)`), `sOfI` (`s(x)`), `s0I`.
* J-table interface: `JT` (binary search tree of numerators of partial midpoint/trapezoid sums at the
  grid `t_k = k/4096`), `stepOK`/`tabOK` (kernel step checks), `pieceI`/`topI` (partial and top pieces),
  `FI` (enclosure of `F` on an interval `X ⊆ [0, 1)`), `FsupI` (enclosure of `F(1) = J(s0)`).
-/

set_option autoImplicit false

namespace QStab.Cont.Cert

/-- The scale `S = 2^64`. -/
def S : Nat := 18446744073709551616

/-- `S^2 = 2^128`. -/
def S2 : Nat := 340282366920938463463374607431768211456

/-! ## `Int` helpers (constructor cases, no instances) -/

/-- `a ≤ b`. -/
def ile : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.ble a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.ble b a

/-- `a < b`. -/
def ilt : Int → Int → Bool
  | Int.ofNat a, Int.ofNat b => Nat.blt a b
  | Int.ofNat _, Int.negSucc _ => false
  | Int.negSucc _, Int.ofNat _ => true
  | Int.negSucc a, Int.negSucc b => Nat.blt b a

/-- Minimum. -/
def imin (a b : Int) : Int := cond (ile a b) a b

/-- Maximum. -/
def imax (a b : Int) : Int := cond (ile a b) b a

/-- `⌊x / S⌋`. -/
def fdS : Int → Int
  | Int.ofNat n => Int.ofNat (Nat.div n S)
  | Int.negSucc n => Int.negSucc (Nat.div n S)

/-- `⌈x / S⌉`. -/
def cdS : Int → Int
  | Int.ofNat n => Int.ofNat (Nat.div (Nat.add n 18446744073709551615) S)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.succ n) S)

/-- `⌊x / d⌋` (meaningful for `d > 0`). -/
def fdN (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div n d)
  | Int.negSucc n => Int.negSucc (Nat.div n d)

/-- `⌈x / d⌉` (meaningful for `d > 0`). -/
def cdN (x : Int) (d : Nat) : Int :=
  match x with
  | Int.ofNat n => Int.ofNat (Nat.div (Nat.add n (Nat.sub d 1)) d)
  | Int.negSucc n => Int.negOfNat (Nat.div (Nat.succ n) d)

/-! ## Intervals -/

/-- The interval `[lo/S, hi/S]` (meaningful only when `ok = true`). -/
structure Iv where
  /-- lower numerator -/
  lo : Int
  /-- upper numerator -/
  hi : Int
  /-- validity flag -/
  ok : Bool

namespace Iv

/-- The exact point `n / S`. -/
def pt (n : Nat) : Iv := ⟨Int.ofNat n, Int.ofNat n, true⟩

/-- The interval `[lo/S, hi/S]` (valid). -/
def cst (lo hi : Int) : Iv := ⟨lo, hi, true⟩

/-- No information. -/
def bad : Iv := ⟨0, 0, false⟩

/-- The point `1`. -/
def one : Iv := pt S

/-- Sum. -/
def add (a b : Iv) : Iv := ⟨Int.add a.lo b.lo, Int.add a.hi b.hi, a.ok && b.ok⟩

/-- Difference. -/
def sub (a b : Iv) : Iv := ⟨Int.sub a.lo b.hi, Int.sub a.hi b.lo, a.ok && b.ok⟩

/-- Negation. -/
def neg (a : Iv) : Iv := ⟨Int.neg a.hi, Int.neg a.lo, a.ok⟩

/-- Doubling. -/
def dbl (a : Iv) : Iv := ⟨Int.add a.lo a.lo, Int.add a.hi a.hi, a.ok⟩

/-- Product (four corner products, outward rounded). -/
def mul (a b : Iv) : Iv :=
  let p1 := Int.mul a.lo b.lo
  let p2 := Int.mul a.lo b.hi
  let p3 := Int.mul a.hi b.lo
  let p4 := Int.mul a.hi b.hi
  ⟨fdS (imin (imin p1 p2) (imin p3 p4)), cdS (imax (imax p1 p2) (imax p3 p4)), a.ok && b.ok⟩

/-- Square. -/
def sq (a : Iv) : Iv :=
  let p1 := Int.mul a.lo a.lo
  let p2 := Int.mul a.hi a.hi
  cond (ile 0 a.lo) ⟨fdS p1, cdS p2, a.ok⟩
    (cond (ile a.hi 0) ⟨fdS p2, cdS p1, a.ok⟩ ⟨0, cdS (imax p1 p2), a.ok⟩)

/-- Inverse of a positive interval (`ok = false` unless `0 < lo` and `0 < hi`). -/
def inv (a : Iv) : Iv :=
  match a.lo, a.hi with
  | Int.ofNat (Nat.succ n), Int.ofNat (Nat.succ m) =>
      ⟨Int.ofNat (Nat.div S2 (Nat.succ m)), Int.ofNat (Nat.div (Nat.add S2 n) (Nat.succ n)), a.ok⟩
  | _, _ => bad

/-- Newton's iteration `x ↦ ⌊(x + ⌊n/x⌋)/2⌋` for the floor square root, while it decreases. -/
def isqrtAux : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | fuel + 1, n, x =>
    let y := Nat.shiftRight (Nat.add x (Nat.div n x)) 1
    cond (Nat.blt y x) (isqrtAux fuel n y) x

/-- Initial guess `2^(2i+2) ≥ √n` for `n ∈ [2^(4i), 2^(4i+4))` (decision tree for `2^64 ≤ n < 2^192`). -/
def guess (n : Nat) : Nat :=
  cond (Nat.blt n 18446744073709551616) 4294967296
  (cond (Nat.ble 6277101735386680763835789423207666416102355444464034512896 n) (Nat.succ n)
  (cond (Nat.blt n 340282366920938463463374607431768211456)
    (cond (Nat.blt n 79228162514264337593543950336)
      (cond (Nat.blt n 1208925819614629174706176)
        (cond (Nat.blt n 4722366482869645213696)
          (cond (Nat.blt n 295147905179352825856)
            (17179869184)
            (68719476736))
          (cond (Nat.blt n 75557863725914323419136)
            (274877906944)
            (1099511627776)))
        (cond (Nat.blt n 309485009821345068724781056)
          (cond (Nat.blt n 19342813113834066795298816)
            (4398046511104)
            (17592186044416))
          (cond (Nat.blt n 4951760157141521099596496896)
            (70368744177664)
            (281474976710656))))
      (cond (Nat.blt n 5192296858534827628530496329220096)
        (cond (Nat.blt n 20282409603651670423947251286016)
          (cond (Nat.blt n 1267650600228229401496703205376)
            (1125899906842624)
            (4503599627370496))
          (cond (Nat.blt n 324518553658426726783156020576256)
            (18014398509481984)
            (72057594037927936)))
        (cond (Nat.blt n 1329227995784915872903807060280344576)
          (cond (Nat.blt n 83076749736557242056487941267521536)
            (288230376151711744)
            (1152921504606846976))
          (cond (Nat.blt n 21267647932558653966460912964485513216)
            (4611686018427387904)
            (18446744073709551616)))))
    (cond (Nat.blt n 1461501637330902918203684832716283019655932542976)
      (cond (Nat.blt n 22300745198530623141535718272648361505980416)
        (cond (Nat.blt n 87112285931760246646623899502532662132736)
          (cond (Nat.blt n 5444517870735015415413993718908291383296)
            (73786976294838206464)
            (295147905179352825856))
          (cond (Nat.blt n 1393796574908163946345982392040522594123776)
            (1180591620717411303424)
            (4722366482869645213696)))
        (cond (Nat.blt n 5708990770823839524233143877797980545530986496)
          (cond (Nat.blt n 356811923176489970264571492362373784095686656)
            (18889465931478580854784)
            (75557863725914323419136))
          (cond (Nat.blt n 91343852333181432387730302044767688728495783936)
            (302231454903657293676544)
            (1208925819614629174706176))))
      (cond (Nat.blt n 95780971304118053647396689196894323976171195136475136)
        (cond (Nat.blt n 374144419156711147060143317175368453031918731001856)
          (cond (Nat.blt n 23384026197294446691258957323460528314494920687616)
            (4835703278458516698824704)
            (19342813113834066795298816))
          (cond (Nat.blt n 5986310706507378352962293074805895248510699696029696)
            (77371252455336267181195264)
            (309485009821345068724781056)))
        (cond (Nat.blt n 24519928653854221733733552434404946937899825954937634816)
          (cond (Nat.blt n 1532495540865888858358347027150309183618739122183602176)
            (1237940039285380274899124224)
            (4951760157141521099596496896))
          (cond (Nat.blt n 392318858461667547739736838950479151006397215279002157056)
            (19807040628566084398385987584)
            (79228162514264337593543950336)))))))

/-- Proposed floor square root (never trusted). -/
def isqrt (n : Nat) : Nat := cond (Nat.beq n 0) 0 (isqrtAux 80 n (guess n))

/-- Validated lower root: `r` with `r² ≤ n·S` (so `r/S ≤ √(n/S)`). -/
def sqrtLoN (n : Nat) : Nat :=
  let N := Nat.mul n S
  let r := isqrt N
  cond (Nat.ble (Nat.mul r r) N) r 0

/-- Validated upper root: `r` with `n·S ≤ r²` (so `√(n/S) ≤ r/S`). -/
def sqrtHiN (n : Nat) : Nat :=
  let N := Nat.mul n S
  let r := isqrt N
  cond (Nat.ble N (Nat.mul r r)) r
    (cond (Nat.ble N (Nat.mul (Nat.succ r) (Nat.succ r))) (Nat.succ r) (Nat.succ N))

/-- Square root (`Real.sqrt` is monotone on `ℝ`, negative parts clamp to `0`). -/
def sqrt (a : Iv) : Iv :=
  ⟨Int.ofNat (sqrtLoN a.lo.toNat), Int.ofNat (sqrtHiN a.hi.toNat), a.ok⟩

/-- Division by a positive natural number `d`. -/
def divNat (a : Iv) (d : Nat) : Iv := ⟨fdN a.lo d, cdN a.hi d, a.ok⟩

/-- Multiplication by a natural number. -/
def mulNat (a : Iv) (n : Nat) : Iv := ⟨Int.mul a.lo (Int.ofNat n), Int.mul a.hi (Int.ofNat n), a.ok⟩

/-- Intersection of two enclosures of the same number (keeps the valid one if only one is valid). -/
def meet (a b : Iv) : Iv := cond a.ok (cond b.ok ⟨imax a.lo b.lo, imin a.hi b.hi, true⟩ a) b

/-- Monotone hull `[a.lo, b.hi]` (for `f` nondecreasing, `a ∋ f(l)`, `b ∋ f(h)`). -/
def hullUp (a b : Iv) : Iv := ⟨a.lo, b.hi, a.ok && b.ok⟩

/-- Antitone hull `[b.lo, a.hi]` (for `f` nonincreasing, `a ∋ f(l)`, `b ∋ f(h)`). -/
def hullDn (a b : Iv) : Iv := ⟨b.lo, a.hi, a.ok && b.ok⟩

/-- Certified positivity. -/
def posB (a : Iv) : Bool := a.ok && ilt 0 a.lo

/-- Certified negativity. -/
def negB (a : Iv) : Bool := a.ok && ilt a.hi 0

/-- Certified nonnegativity. -/
def nonnegB (a : Iv) : Bool := a.ok && ile 0 a.lo

end Iv

open Iv

/-! ## Elementary evaluators -/

/-- `σ_-(x) = (1 - x)/2`. -/
def sigM (X : Iv) : Iv := divNat (sub one X) 2

/-- `σ_+(x) = (1 + x)/2`. -/
def sigP (X : Iv) : Iv := divNat (add one X) 2

/-- `σ^{-1/2} = 1/√σ`. -/
def rs (A : Iv) : Iv := inv (sqrt A)

/-- Cube. -/
def cube (A : Iv) : Iv := mul (sq A) A

/-- Fifth power. -/
def pow5 (A : Iv) : Iv := mul (sq (sq A)) A

/-- `φ = (σ_-^{-1/2} - σ_+^{-1/2})/4` from `A ∋ σ_-^{-1/2}`, `B ∋ σ_+^{-1/2}`. -/
def phiOf (A B : Iv) : Iv := divNat (sub A B) 4

/-- `φ' = (σ_-^{-3/2} + σ_+^{-3/2})/16`. -/
def dphiOf (A B : Iv) : Iv := divNat (add (cube A) (cube B)) 16

/-- `φ'' = 3 (σ_-^{-5/2} - σ_+^{-5/2})/64`. -/
def ddphiOf (A B : Iv) : Iv := divNat (mulNat (sub (pow5 A) (pow5 B)) 3) 64

/-- `D(x) = √(1 + √(1 - x²))`. -/
def DI (X : Iv) : Iv := sqrt (add one (sqrt (sub one (sq X))))

/-- `e(s) = 2 √(1 + s^6 / ((1 - s^4) √(1 - s^4)))`. -/
def eI (X : Iv) : Iv :=
  let s2 := sq X
  let s4 := sq s2
  let om := sub one s4
  dbl (sqrt (add one (mul (mul s4 s2) (inv (mul om (sqrt om))))))

/-- `s(x) = √(√((1 - x)/2))`. -/
def sOfI (X : Iv) : Iv := sqrt (sqrt (sigM X))

/-- `s0 = √(√(1/2))`. -/
def s0I : Iv := sqrt (sqrt (pt 9223372036854775808))

/-! ## The J-table and the enclosure of `F` -/

/-- Grid size `N = 4096`. -/
def NG : Nat := 4096

/-- Grid step numerator `S / N = 2^52`. -/
def GS : Nat := 4503599627370496

/-- `K = ⌊s0 N⌋ = 3444`. -/
def KT : Nat := 3444

/-- Grid point numerator `k S / N`. -/
def gridN (k : Nat) : Nat := Nat.mul k GS

/-- Midpoint numerator `(2k+1) S / (2N)`. -/
def midN (k : Nat) : Nat := Nat.mul (Nat.add (Nat.mul 2 k) 1) 2251799813685248

/-- A binary search tree of table entries: `get k` returns `(lo_k, hi_k)`, numerators (scale `S`) of
lower/upper bounds for `J(t_k)` (only the differences `lo_{k'} - lo_k`, `hi_{k'} - hi_k` are used). -/
inductive JT where
  /-- an entry -/
  | leaf (lo hi : Nat)
  /-- indices `< split` go left -/
  | node (split : Nat) (l r : JT)

/-- Table lookup. -/
def JT.get : JT → Nat → Nat × Nat
  | .leaf lo hi, _ => (lo, hi)
  | .node s l r, k => cond (Nat.blt k s) (JT.get l k) (JT.get r k)

/-- Step `k` given `e0 ∋ e(t_k)`, `e1 ∋ e(t_{k+1})`: `lo_{k+1} - lo_k ≤ ⌊e_lo(m_k)/N⌋` (midpoint rule) and
`hi_{k+1} - hi_k ≥ ⌈(e_hi(t_k) + e_hi(t_{k+1}))/(2N)⌉` (trapezoid rule). -/
def stepOK' (t : JT) (k : Nat) (e0 e1 : Iv) : Bool :=
  let a := JT.get t k
  let b := JT.get t (Nat.succ k)
  let em := eI (pt (midN k))
  em.ok && e0.ok && e1.ok &&
  Nat.ble b.1 (Nat.add a.1 (Nat.div em.lo.toNat 4096)) &&
  Nat.ble (Nat.add a.2 (Nat.div (Nat.add (Nat.add e0.hi.toNat e1.hi.toNat) 8191) 8192)) b.2

/-- Step `k` of the table check. -/
def stepOK (t : JT) (k : Nat) : Bool :=
  stepOK' t k (eI (pt (gridN k))) (eI (pt (gridN (Nat.succ k))))

/-- Steps `k, …, k + n - 1`, sharing the grid-point evaluations (`e0 ∋ e(t_k)`). -/
def tabOK (t : JT) : Nat → Nat → Iv → Bool
  | 0, _, _ => true
  | n + 1, k, e0 =>
    let e1 := eI (pt (gridN (Nat.succ k)))
    stepOK' t k e0 e1 && tabOK t n (Nat.succ k) e1

/-- `a + 2 ⌊(b - a)/2⌋`. -/
def evenDown (a b : Nat) : Nat := Nat.add a (Nat.mul 2 (Nat.div (Nat.sub b a) 2))

/-- Enclosure of `∫_{a/S}^{s} e` for every `s ∈ [lo/S, hi/S]` (needs `a ≤ lo ≤ hi ≤ s0·S`): midpoint rule on
`[a, evenDown a lo]` (lower) and trapezoid rule on `[a, hi]` (upper). -/
def pieceI (a lo hi : Nat) : Iv :=
  let b := evenDown a lo
  let em := eI (pt (Nat.div (Nat.add a b) 2))
  let ea := eI (pt a)
  let eh := eI (pt hi)
  ⟨fdS (Int.mul em.lo (Int.ofNat (Nat.sub b a))),
   cdN (Int.mul (Int.add ea.hi eh.hi) (Int.ofNat (Nat.sub hi a))) 36893488147419103232,
   em.ok && ea.ok && eh.ok && Nat.ble a lo && Nat.ble lo hi⟩

/-- Enclosure of the top piece `∫_{t_K}^{s0} e`: midpoint rule on `[t_K, evenDown t_K s0_lo]` and trapezoid
rule on `[t_K, s0]` with the exact end value `e(s0) = 2√2 = √8`. -/
def topI : Iv :=
  let s0 := s0I
  let tK := Nat.mul KT GS
  let b := evenDown tK s0.lo.toNat
  let em := eI (pt (Nat.div (Nat.add tK b) 2))
  let eK := eI (pt tK)
  let e8 := sqrt (pt 147573952589676412928)
  ⟨fdS (Int.mul em.lo (Int.ofNat (Nat.sub b tK))),
   cdN (Int.mul (Int.add eK.hi e8.hi) (Int.ofNat (Nat.sub s0.hi.toNat tK))) 36893488147419103232,
   s0.ok && em.ok && eK.ok && e8.ok && Nat.ble tK s0.lo.toNat⟩

/-- Enclosure of `F(1) = J(s0) = (J(t_K) - J(t_0)) + ∫_{t_K}^{s0} e`. -/
def FsupI (t : JT) : Iv :=
  let z := JT.get t KT
  let a := JT.get t 0
  add ⟨Int.subNatNat z.1 a.1, Int.subNatNat z.2 a.2, true⟩ topI

/-- Enclosure of `F(x)` for every `x ∈ X ⊆ [0, 1)`: `F(0) = 0`; otherwise, with `s = s(x) ∈ [s_lo, s_hi]`,
`k = ⌊s_lo N⌋`, `F(x) = ∫_s^{s0} e = (J(t_K) - J(t_k)) + ∫_{t_K}^{s0} e - ∫_{t_k}^{s} e`. -/
def FI (t : JT) (X : Iv) : Iv :=
  cond (ile X.hi 0) ⟨0, 0, X.ok⟩
  (let sI := sOfI X
   let slo := sI.lo.toNat
   let shi := sI.hi.toNat
   let k := Nat.div slo GS
   let z := JT.get t KT
   let a := JT.get t k
   let r := sub (add ⟨Int.subNatNat z.1 a.1, Int.subNatNat z.2 a.2, true⟩ topI) (pieceI (Nat.mul k GS) slo shi)
   ⟨r.lo, r.hi, r.ok && X.ok && sI.ok && Nat.ble shi s0I.lo.toNat && Nat.ble k KT⟩)

end QStab.Cont.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: the kernel checker (computational, no Mathlib)

`checkCell t m₁ m₂ : Bool` checks every item of `CertAt ρ_a ρ_b ρ` (`QStab/Stage2/Cont/CertDefs.lean`) for the
correlation cell `[ρ_a, ρ_b] = [1/4 + 29 m₁/25600, 1/4 + 29 m₂/25600]`, given the J-table `t` (design:
`scratch/cb5/DESIGN.md`; soundness: `CheckerSound.lean`).

* `PD` (point data at an exact point `x = n/S ∈ [0, 1)`): enclosures of `F, φ, φ', φ'', F', D` at `x`,
  with derived `uAux = x F' - F`, `vAux = φ + x φ' - 2 F F'`, `K = x φ`.
* `XD` (x-data): the same quantities enclosed on a point, a box `[l, h] ⊆ [0, 1)` (monotone hulls of the
  endpoint data) or a tail box `[l, 1)` (only `x`, `F ∈ [F(l), F(1)]`, `D ∈ [1, D(l)]`).
* `RD` (ρ-data): enclosures of `F, M, Φ(M), p_*, λ, α, D` (and on the cell also of the ρ-derivatives
  `M', Φ(M)', p_*', λ', α'`), at the cell centre `ρ_m` (`centerRD`) or on the whole cell (`cellRD`, refined
  by the ρ-mean-value form about `ρ_m` in `refine`).
* Value tests `vt` (boxes inside `[0, 1)`) and `vtT` (tail boxes): `f(ρ, x) ∈ f(ρ_m, ·)|_X + ∂_ρ f · (ρ - ρ_m)`,
  with `f(ρ_m, ·)|_X` enclosed (A) naturally or by the x-mean-value form about (B) the midpoint, (C) the left
  or (D) the right endpoint. Natural tests for `Q_w''`, `(Ξ_±)'`; `Γ''` by `Gamma2_lower_bound_on_Icc`.
* Coverage: `bis` / `bisT` bisect each x-range (fuel-bounded) until the leaf test passes.
-/

set_option autoImplicit false

namespace QStab.Cont.Cert

open Iv

/-! ## Constants -/

/-- `5/4` (exact). -/
def c54 : Iv := pt 23058430092136939520
/-- `5/2` (exact). -/
def c52 : Iv := pt 46116860184273879040
/-- `25/22` (enclosure). -/
def c2522 : Iv := cst 20962209174669945018 20962209174669945019
/-- `25/44` (enclosure). -/
def c2544 : Iv := cst 10481104587334972509 10481104587334972510
/-- `2` (exact). -/
def c2 : Iv := pt 36893488147419103232
/-- `3` (exact). -/
def c3 : Iv := pt 55340232221128654848
/-- `4` (exact). -/
def c4 : Iv := pt 73786976294838206464

/-- Multiplication by the rational weight `wn / wd`. -/
def wmul (wn wd : Nat) (a : Iv) : Iv := divNat (mulNat a wn) wd

/-! ## Point data -/

/-- Point data at `x = n/S`. -/
structure PD where
  /-- the point numerator -/
  n : Nat
  /-- `F(x)` -/
  f : Iv
  /-- `φ(x)` -/
  ph : Iv
  /-- `φ'(x)` -/
  pp : Iv
  /-- `φ''(x)` -/
  ppp : Iv
  /-- `F'(x)` -/
  fp : Iv
  /-- `D(x)` -/
  dd : Iv

/-- Point data from the elementary evaluators. -/
def pdOf (t : JT) (n : Nat) : PD :=
  let X := pt n
  let A := rs (sigM X)
  let B := rs (sigP X)
  let pp := dphiOf A B
  ⟨n, FI t X, phiOf A B, pp, ddphiOf A B, sqrt pp, DI X⟩

/-- `uAux(x) = x F'(x) - F(x)`. -/
def PD.u (p : PD) : Iv := sub (mul (pt p.n) p.fp) p.f

/-- `vAux(x) = φ(x) + x φ'(x) - 2 F(x) F'(x)`. -/
def PD.v (p : PD) : Iv := sub (add p.ph (mul (pt p.n) p.pp)) (dbl (mul p.f p.fp))

/-- `K(x) = x φ(x)`. -/
def PD.k (p : PD) : Iv := mul (pt p.n) p.ph

/-! ## x-data -/

/-- Enclosures over a set of abscissae. -/
structure XD where
  /-- `x` -/
  x : Iv
  /-- `F(x)` -/
  f : Iv
  /-- `φ(x)` -/
  ph : Iv
  /-- `φ'(x)` -/
  pp : Iv
  /-- `φ''(x)` -/
  ppp : Iv
  /-- `F'(x)` -/
  fp : Iv
  /-- `D(x)` -/
  dd : Iv
  /-- `uAux(x)` -/
  u : Iv
  /-- `vAux(x)` -/
  v : Iv

/-- x-data at a point. -/
def PD.xd (p : PD) : XD := ⟨pt p.n, p.f, p.ph, p.pp, p.ppp, p.fp, p.dd, p.u, p.v⟩

/-- x-data on the box `[a.n/S, b.n/S]` (monotone hulls; `D` is decreasing). -/
def boxXD (a b : PD) : XD :=
  ⟨cst (Int.ofNat a.n) (Int.ofNat b.n), hullUp a.f b.f, hullUp a.ph b.ph, hullUp a.pp b.pp,
   hullUp a.ppp b.ppp, hullUp a.fp b.fp, hullDn a.dd b.dd, hullUp a.u b.u, hullUp a.v b.v⟩

/-- x-data on the tail box `[a.n/S, 1)`: `F ∈ [F(l), F(1)]`, `D ∈ [D(1), D(l)] = [1, D(l)]`. -/
def tailXD (a : PD) (fs : Iv) : XD :=
  ⟨cst (Int.ofNat a.n) (Int.ofNat S), hullUp a.f fs, bad, bad, bad, bad,
   ⟨Int.ofNat S, a.dd.hi, a.dd.ok⟩, bad, bad⟩

/-! ## ρ-data -/

/-- Enclosures of the correlation-dependent quantities. -/
structure RD where
  /-- `ρ` -/
  r : Iv
  /-- `F(ρ)` -/
  f : Iv
  /-- `M(ρ)` -/
  M : Iv
  /-- `Φ(M(ρ))` -/
  PM : Iv
  /-- `p_*(ρ)` -/
  ps : Iv
  /-- `λ(ρ)` -/
  lam : Iv
  /-- `α(ρ)` -/
  al : Iv
  /-- `D(ρ)` -/
  dd : Iv
  /-- `M'(ρ)` -/
  dM : Iv
  /-- `Φ(M)'(ρ)` -/
  dPM : Iv
  /-- `p_*'(ρ)` -/
  dps : Iv
  /-- `λ'(ρ)` -/
  dlam : Iv
  /-- `α'(ρ)` -/
  dal : Iv

/-! ### Building blocks (each mirrors one real function; see `CheckerSound.lean`) -/

/-- `M = F^2`. -/
def MOf (f : Iv) : Iv := sq f
/-- `M' = 2 F F'`. -/
def dMOf (f fp : Iv) : Iv := dbl (mul f fp)
/-- `p_* = vAux / M'`. -/
def psOf (v dM : Iv) : Iv := mul v (inv dM)
/-- `λ = M' / φ`. -/
def lamOf (dM ph : Iv) : Iv := mul dM (inv ph)
/-- `α = F / ρ`. -/
def alOf (f r : Iv) : Iv := mul f (inv r)
/-- `F'' = φ'' / (2 F')`. -/
def ddFOf (ppp fp : Iv) : Iv := mul ppp (inv (dbl fp))
/-- `p_*' = ((φ''/F') (uAux - p_* F) - 2 p_* φ') / M'`. -/
def dpsOf (ppp fp u ps f pp dM : Iv) : Iv :=
  mul (sub (mul (mul ppp (inv fp)) (sub u (mul ps f))) (dbl (mul ps pp))) (inv dM)
/-- `λ' = (2 φ' + 2 F F'') / φ - λ φ' / φ`. -/
def dlamOf (pp f fpp ph lam : Iv) : Iv :=
  sub (mul (add (dbl pp) (dbl (mul f fpp))) (inv ph)) (mul (mul lam pp) (inv ph))
/-- `α' = uAux / ρ^2`. -/
def dalOf (u r : Iv) : Iv := mul u (inv (sq r))
/-- `Θ = F(x)^2 - M`. -/
def thOf (f M : Iv) : Iv := sub (sq f) M
/-- `Θ' = 2 F F'`. -/
def t1Of (f fp : Iv) : Iv := dbl (mul f fp)
/-- `R = F(x) - α x`. -/
def ROf (f al x : Iv) : Iv := sub f (mul al x)
/-- `R' = F'(x) - α`. -/
def R1Of (fp al : Iv) : Iv := sub fp al
/-- `Z = λ (D(x) - D(ρ))`. -/
def ZOf (lam ddx ddr : Iv) : Iv := mul lam (sub ddx ddr)

/-- ρ-data at the point `ρ = p.n/S` (derivative fields unused). -/
def centerRD (p : PD) : RD :=
  let r := pt p.n
  let M := MOf p.f
  let dM := dMOf p.f p.fp
  ⟨r, p.f, M, sub p.k M, psOf p.v dM, lamOf dM p.ph, alOf p.f r, p.dd, dM, bad, bad, bad, bad⟩

/-- Natural ρ-data on the cell `[a.n/S, b.n/S]` (monotone hulls of the endpoint data). -/
def cellRD (a b : PD) : RD :=
  let bx := boxXD a b
  let M := MOf bx.f
  let dM := dMOf bx.f bx.fp
  let ps := psOf bx.v dM
  let lam := lamOf dM bx.ph
  ⟨bx.x, bx.f, M, sub (hullUp a.k b.k) M, ps, lam, alOf bx.f bx.x, bx.dd,
   dM, mul ps dM, dpsOf bx.ppp bx.fp bx.u ps bx.f bx.pp dM,
   dlamOf bx.pp bx.f (ddFOf bx.ppp bx.fp) bx.ph lam, dalOf bx.u bx.x⟩

/-- ρ-mean-value refinement about the centre: `v(ρ) ∈ v(ρ_m) + v'(cell) · (ρ - ρ_m)`, intersected with the
natural enclosure (`d ∋ ρ - ρ_m`). -/
def refine (c m : RD) (d : Iv) : RD :=
  ⟨c.r, c.f, meet c.M (add m.M (mul c.dM d)), meet c.PM (add m.PM (mul c.dPM d)),
   meet c.ps (add m.ps (mul c.dps d)), meet c.lam (add m.lam (mul c.dlam d)),
   meet c.al (add m.al (mul c.dal d)), c.dd, c.dM, c.dPM, c.dps, c.dlam, c.dal⟩

/-! ## Value-test formulas: value, x-derivative, ρ-derivative -/

/-- `Γ = x φ(x) - (1 + p_*) F(x)^2 - Φ(M) + p_* M`. -/
def valG (r : RD) (z : XD) : Iv :=
  add (sub (sub (mul z.x z.ph) (mul (add one r.ps) (sq z.f))) r.PM) (mul r.ps r.M)
/-- `Γ' = vAux - 2 p_* F F'`. -/
def dxG (r : RD) (z : XD) : Iv := sub z.v (dbl (mul r.ps (mul z.f z.fp)))
/-- `∂_ρ Γ = -p_*' Θ`. -/
def drG (r : RD) (z : XD) : Iv := neg (mul r.dps (thOf z.f r.M))

/-- `l_M = Φ(M) + p_* Θ`. -/
def valL (r : RD) (z : XD) : Iv := add r.PM (mul r.ps (thOf z.f r.M))
/-- `l_M' = p_* Θ'`. -/
def dxL (r : RD) (z : XD) : Iv := mul r.ps (t1Of z.f z.fp)
/-- `∂_ρ l_M = p_*' Θ`. -/
def drL (r : RD) (z : XD) : Iv := mul r.dps (thOf z.f r.M)

/-- `Q_w = 5/4 - (1/5)(Θ - 5/2)^2 - w R^2 + Z`, `w = wn/wd`. -/
def valQ (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  add (sub (sub c54 (divNat (sq (sub (thOf z.f r.M) c52)) 5)) (wmul wn wd (sq (ROf z.f r.al z.x))))
    (ZOf r.lam z.dd r.dd)
/-- `Q_w' = Θ' - 2 w R R' - λ φ - 2 C_0 Θ Θ'`. -/
def dxQ (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  let t1 := t1Of z.f z.fp
  sub (sub (sub t1 (dbl (wmul wn wd (mul (ROf z.f r.al z.x) (R1Of z.fp r.al))))) (mul r.lam z.ph))
    (divNat (dbl (mul (thOf z.f r.M) t1)) 5)
/-- `∂_ρ Q_w = 2 w R α' x + λ' (D(x) - D(ρ)) + 2 C_0 Θ M'`. -/
def drQ (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  add (add (dbl (wmul wn wd (mul (mul (ROf z.f r.al z.x) r.dal) z.x))) (ZOf r.dlam z.dd r.dd))
    (divNat (dbl (mul (thOf z.f r.M) r.dM)) 5)

/-- `P_0 - Φ(M)/π_0 = (α x)(2F - α x) - M + Z - 250 Φ(M)/3`. -/
def valP (r : RD) (z : XD) : Iv :=
  let ax := mul r.al z.x
  sub (add (sub (mul ax (sub (dbl z.f) ax)) r.M) (ZOf r.lam z.dd r.dd)) (divNat (mulNat r.PM 250) 3)
/-- `P_0' = Θ' - 2 R R' - λ φ`. -/
def dxP (r : RD) (z : XD) : Iv :=
  sub (sub (t1Of z.f z.fp) (dbl (mul (ROf z.f r.al z.x) (R1Of z.fp r.al)))) (mul r.lam z.ph)
/-- `∂_ρ (P_0 - Φ(M)/π_0) = 2 R α' x + λ' (D(x) - D(ρ)) - 250 Φ(M)'/3`. -/
def drP (r : RD) (z : XD) : Iv :=
  sub (add (dbl (mul (mul (ROf z.f r.al z.x) r.dal) z.x)) (ZOf r.dlam z.dd r.dd))
    (divNat (mulNat r.dPM 250) 3)

/-- `Ξ_+ = k_0 Θ - R = (11/25)(F - 25/22)^2 - 25/44 - (11/25) M + α x`. -/
def valXm (r : RD) (z : XD) : Iv :=
  add (sub (sub (wmul 11 25 (sq (sub z.f c2522))) c2544) (wmul 11 25 r.M)) (mul r.al z.x)
/-- `(Ξ_+)' = ((22/25) F - 1) F' + α`. -/
def dxXm (r : RD) (z : XD) : Iv := add (mul (sub (wmul 22 25 z.f) one) z.fp) r.al
/-- `∂_ρ Ξ_+ = -k_0 M' + α' x`. -/
def drXm (r : RD) (z : XD) : Iv := add (neg (wmul 11 25 r.dM)) (mul r.dal z.x)

/-- `Ξ_- = k_0 Θ + R = (11/25)(F + 25/22)^2 - 25/44 - (11/25) M - α x`. -/
def valXp (r : RD) (z : XD) : Iv :=
  sub (sub (sub (wmul 11 25 (sq (add z.f c2522))) c2544) (wmul 11 25 r.M)) (mul r.al z.x)
/-- `(Ξ_-)' = ((22/25) F + 1) F' - α`. -/
def dxXp (r : RD) (z : XD) : Iv := sub (mul (add (wmul 22 25 z.f) one) z.fp) r.al
/-- `∂_ρ Ξ_- = -k_0 M' - α' x`. -/
def drXp (r : RD) (z : XD) : Iv := sub (neg (wmul 11 25 r.dM)) (mul r.dal z.x)

/-- `Q_w'' = Θ'' - 2 w (R'^2 + R F'') - λ φ' - 2 C_0 (Θ'^2 + Θ Θ'')`, `Θ'' = 2φ' + 2 F F''`. -/
def valQxx (wn wd : Nat) (r : RD) (z : XD) : Iv :=
  let t1 := t1Of z.f z.fp
  let fpp := ddFOf z.ppp z.fp
  let t2 := add (dbl z.pp) (dbl (mul z.f fpp))
  sub (sub (sub t2 (dbl (wmul wn wd (add (sq (R1Of z.fp r.al)) (mul (ROf z.f r.al z.x) fpp)))))
      (mul r.lam z.pp))
    (divNat (dbl (add (sq t1) (mul (thOf z.f r.M) t2))) 5)

/-! ## Leaf tests -/

/-- Value test on the box `[a, b]` (midpoint data `m`) for `f` with value `val`, x-derivative `dx`,
ρ-derivative `dr`; `pos = true` certifies `f > 0`, `pos = false` certifies `f < 0`. -/
def vt (val dx dr : RD → XD → Iv) (pos : Bool) (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  let bx := boxXD a b
  let DR := mul (dr cr bx) dR
  let good := fun (v : Iv) => cond pos (posB (add v DR)) (negB (add v DR))
  good (val cm bx) ||
  (let DX := dx cm bx
   good (add (val cm m.xd) (mul DX (cst (Int.subNatNat a.n m.n) (Int.subNatNat b.n m.n)))) ||
   good (add (val cm a.xd) (mul DX (cst 0 (Int.subNatNat b.n a.n)))) ||
   good (add (val cm b.xd) (mul DX (cst (Int.subNatNat a.n b.n) 0))))

/-- Value test on the tail box `[a, 1)` (natural enclosure only). -/
def vtT (val dr : RD → XD → Iv) (pos : Bool) (cm cr : RD) (dR : Iv) (fs : Iv) (a : PD) : Bool :=
  let bx := tailXD a fs
  let v := add (val cm bx) (mul (dr cr bx) dR)
  cond pos (posB v) (negB v)

/-- `Γ'' > 0` on the box `[a, b]` via `Gamma2_lower_bound_on_Icc`. -/
def testGxx (cr : RD) (a _m b : PD) : Bool :=
  let ph := cst cr.ps.hi cr.ps.hi
  let U := sub a.u (mul ph b.f)
  cr.ps.ok && nonnegB U &&
    posB (sub (mul (mul a.ppp (inv b.fp)) (cst U.lo U.lo)) (dbl (mul ph b.pp)))

/-- `Q_{7/5}'' > 0` on the box (natural over cell × box). -/
def testQxx (cr : RD) (a _m b : PD) : Bool := posB (valQxx 7 5 cr (boxXD a b))

/-- `(Ξ_±)' > 0` on the box (natural over cell × box). -/
def testKAd (cr : RD) (a _m b : PD) : Bool :=
  let bx := boxXD a b
  posB (dxXm cr bx) && posB (dxXp cr bx)

/-- On `[0, b]`: `l_M < 0` or `Γ > 0` on the whole box. -/
def testTPl (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  vt valL dxL drL false cm cr dR a m b || vt valG dxG drG true cm cr dR a m b

/-- `Q_w > 0` on the box. -/
def testQ (wn wd : Nat) (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  vt (valQ wn wd) (dxQ wn wd) (drQ wn wd) true cm cr dR a m b

/-- `Ξ_± < 0` (`pos = false`) or `Ξ_± > 0` (`pos = true`) on the box. -/
def testKA (pos : Bool) (cm cr : RD) (dR : Iv) (a m b : PD) : Bool :=
  vt valXm dxXm drXm pos cm cr dR a m b && vt valXp dxXp drXp pos cm cr dR a m b

/-! ## Coverage by bisection -/

/-- Bisect `[a, b]` until `test` passes (depth at most `fuel`). -/
def bis (t : JT) (test : PD → PD → PD → Bool) : Nat → PD → PD → Bool
  | 0, _, _ => false
  | n + 1, a, b =>
    let m := pdOf t (Nat.div (Nat.add a.n b.n) 2)
    test a m b || (bis t test n a m && bis t test n m b)

/-- Bisect the tail `[a, 1)`: tail test on `[a, 1)`, else `[a, m]` by `bis` and recurse on `[m, 1)`. -/
def bisT (t : JT) (testT : PD → Bool) (test : PD → PD → PD → Bool) : Nat → PD → Bool
  | 0, _ => false
  | n + 1, a =>
    let m := pdOf t (Nat.div (Nat.add a.n S) 2)
    testT a || (bis t test n a m && bisT t testT test n m)

/-! ## Scalar items -/

/-- Item (i) and the tail inequality of item (ii), from the refined cell data `cr`, `fs ∋ F(1)` and the
point data at `y_1^- ≤ 199/200 ≤ y_1^+`. -/
def scalarOK (cr : RD) (fs : Iv) (y1a y1b : PD) : Bool :=
  let ps := cr.ps
  let qlo := sub cr.M cr.PM
  let mu := wmul 11 25 (sqrt (mul cr.PM (inv (divNat qlo 5))))
  let cb0 := add (dbl (sqrt c3)) (dbl mu)
  let cb := divNat (add cb0 (sqrt (add (sq cb0) c4))) 2
  let t1 := mul ps (inv (divNat (mul (add one ps) qlo) 5))
  let t2 := mul (mul ps (sq cb)) (inv (sub one ps))
  let tail := add (sub (sub (hullUp y1a.k y1b.k) (mul (add one ps) (sq fs))) cr.PM) (mul ps cr.M)
  posB ps && posB (sub one ps) && posB cr.PM && posB qlo && posB (sub c2 (add t1 t2)) && posB tail

/-! ## The cell checker -/

/-- Bisection depth. -/
def depth : Nat := 24

/-- `⌊p S / q⌋`. -/
def flS (p q : Nat) : Nat := Nat.div (Nat.mul p S) q

/-- `⌈p S / q⌉`. -/
def ceS (p q : Nat) : Nat := Nat.div (Nat.add (Nat.mul p S) (Nat.sub q 1)) q

/-- All items of `CertAt` for the cell `[1/4 + 29 m₁/25600, 1/4 + 29 m₂/25600]`. -/
def checkCell (t : JT) (m1 m2 : Nat) : Bool :=
  let rlo := flS (Nat.add 6400 (Nat.mul 29 m1)) 25600
  let rhi := ceS (Nat.add 6400 (Nat.mul 29 m2)) 25600
  let rm := Nat.div (Nat.add rlo rhi) 2
  let dR := cst (Int.subNatNat rlo rm) (Int.subNatNat rhi rm)
  let cm := centerRD (pdOf t rm)
  let cr := refine (cellRD (pdOf t rlo) (pdOf t rhi)) cm dR
  let fs := FsupI t
  let p0 := pdOf t 0
  let pbL := pdOf t (flS (Nat.add 5888 (Nat.mul 29 m1)) 25600)
  let pbH := pdOf t (ceS (Nat.add 5888 (Nat.mul 29 m1)) 25600)
  let pcL := pdOf t (flS (Nat.add 6912 (Nat.mul 29 m2)) 25600)
  let pcH := pdOf t (ceS (Nat.add 6912 (Nat.mul 29 m2)) 25600)
  let pxL := pdOf t (flS 23 25)
  let pxH := pdOf t (ceS 23 25)
  scalarOK cr fs (pdOf t (flS 199 200)) (pdOf t (ceS 199 200)) &&
  bis t (testGxx cr) depth pbL (pdOf t (ceS 199 200)) &&
  bis t (testTPl cm cr dR) depth p0 pbH &&
  bisT t (vtT valP drP true cm cr dR fs) (vt valP dxP drP true cm cr dR) depth pxL &&
  bis t (testQxx cr) depth pbL pcH &&
  bis t (testQ 7 5 cm cr dR) depth p0 pbH &&
  bis t (testQ 7 5 cm cr dR) depth pcL pxH &&
  bisT t (vtT (valQ 21 500) (drQ 21 500) true cm cr dR fs) (testQ 21 500 cm cr dR) depth pxL &&
  bis t (testKAd cr) depth pbL pcH &&
  bis t (testKA false cm cr dR) depth p0 pbH &&
  bisT t (fun a => vtT valXm drXm true cm cr dR fs a && vtT valXp drXp true cm cr dR fs a)
    (testKA true cm cr dR) depth pcL

end QStab.Cont.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: `J`-table data, part A (generated)

Entries `k ∈ [0, 1722)` of the `J`-table `jtab` (`QStab/Stage2/Cont/Cert/JData.lean`): numerators (scale `S = 2^64`)
of the greedy partial midpoint sums `lo_k` and trapezoid sums `hi_k` of `stepOK'`
(`lo_{k+1} = lo_k + ⌊em.lo.toNat/4096⌋`, `hi_{k+1} = hi_k + ⌈(e0.hi.toNat + e1.hi.toNat)/8192⌉`), as a balanced
binary search tree. Generated by `scratch/cb5_w5/GenJ.lean` (`#eval` of the functions of `Iv.lean`); validity
is not assumed here but checked in `JCheck*.lean`.
-/

namespace QStab.Cont.Cert

set_option maxRecDepth 20000 in
/-- `J`-table entries `k ∈ [0, 1722)` (generated). -/
def jtabA : JT :=
  (.node 861 (.node 430 (.node 215 (.node 107 (.node 53 (.node 26 (.node 13 (.node 6 (.node 3 (.node 1
  (.leaf 0 0) (.node 2 (.leaf 9007199254740992 9007199254740993) (.leaf 18014398509481984 18014398509481986) )
  ) (.node 4 (.leaf 27021597764222976 27021597764222979) (.node 5 (.leaf 36028797018963968 36028797018963972)
  (.leaf 45035996273704960 45035996273704965) ) ) ) (.node 9 (.node 7
  (.leaf 54043195528445952 54043195528445958) (.node 8 (.leaf 63050394783186944 63050394783186951)
  (.leaf 72057594037927936 72057594037927944) ) ) (.node 11 (.node 10
  (.leaf 81064793292668928 81064793292668937) (.leaf 90071992547409920 90071992547409930) ) (.node 12
  (.leaf 99079191802150913 99079191802150924) (.leaf 108086391056891907 108086391056891919) ) ) ) ) (.node 19
  (.node 16 (.node 14 (.leaf 117093590311632902 117093590311632915) (.node 15
  (.leaf 126100789566373899 126100789566373913) (.leaf 135107988821114899 135107988821114915) ) ) (.node 17
  (.leaf 144115188075855904 144115188075855921) (.node 18 (.leaf 153122387330596915 153122387330596933)
  (.leaf 162129586585337934 162129586585337953) ) ) ) (.node 22 (.node 20
  (.leaf 171136785840078964 171136785840078984) (.node 21 (.leaf 180143985094820008 180143985094820029)
  (.leaf 189151184349561070 189151184349561093) ) ) (.node 24 (.node 23
  (.leaf 198158383604302156 198158383604302180) (.leaf 207165582859043271 207165582859043297) ) (.node 25
  (.leaf 216172782113784423 216172782113784451) (.leaf 225179981368525621 225179981368525651) ) ) ) ) )
  (.node 39 (.node 32 (.node 29 (.node 27 (.leaf 234187180623266875 234187180623266907) (.node 28
  (.leaf 243194379878008197 243194379878008232) (.leaf 252201579132749601 252201579132749639) ) ) (.node 30
  (.leaf 261208778387491104 261208778387491145) (.node 31 (.leaf 270215977642232724 270215977642232769)
  (.leaf 279223176896974483 279223176896974532) ) ) ) (.node 35 (.node 33
  (.leaf 288230376151716406 288230376151716460) (.node 34 (.leaf 297237575406458521 297237575406458580)
  (.leaf 306244774661200860 306244774661200925) ) ) (.node 37 (.node 36
  (.leaf 315251973915943460 315251973915943531) (.leaf 324259173170686360 324259173170686438) ) (.node 38
  (.leaf 333266372425429607 333266372425429692) (.leaf 342273571680173251 342273571680173344) ) ) ) )
  (.node 46 (.node 42 (.node 40 (.leaf 351280770934917348 351280770934917450) (.node 41
  (.leaf 360287970189661962 360287970189662073) (.leaf 369295169444407162 369295169444407284) ) ) (.node 44
  (.node 43 (.leaf 378302368699153025 378302368699153159) (.leaf 387309567953899636 387309567953899783) )
  (.node 45 (.leaf 396316767208647089 396316767208647250) (.leaf 405323966463395486 405323966463395662) ) ) )
  (.node 49 (.node 47 (.leaf 414331165718144939 414331165718145132) (.node 48
  (.leaf 423338364972895571 423338364972895782) (.leaf 432345564227647516 432345564227647746) ) ) (.node 51
  (.node 50 (.leaf 441352763482400920 441352763482401171) (.leaf 450359962737155941 450359962737156214) )
  (.node 52 (.leaf 459367161991912750 459367161991913048) (.leaf 468374361246671534 468374361246671858) ) ) )
  ) ) ) (.node 80 (.node 66 (.node 59 (.node 56 (.node 54 (.leaf 477381560501432494 477381560501432847)
  (.node 55 (.leaf 486388759756195848 486388759756196231) (.leaf 495395959010961830 495395959010962246) ) )
  (.node 57 (.leaf 504403158265730693 504403158265731144) (.node 58
  (.leaf 513410357520502708 513410357520503196) (.leaf 522417556775278167 522417556775278695) ) ) ) (.node 62
  (.node 60 (.leaf 531424756030057382 531424756030057953) (.node 61
  (.leaf 540431955284840689 540431955284841306) (.leaf 549439154539628447 549439154539629113) ) ) (.node 64
  (.node 63 (.leaf 558446353794421039 558446353794421757) (.leaf 567453553049218874 567453553049219647) )
  (.node 65 (.leaf 576460752304022389 576460752304023221) (.leaf 585467951558832049 585467951558832944) ) ) )
  ) (.node 73 (.node 69 (.node 67 (.leaf 594475150813648350 594475150813649312) (.node 68
  (.leaf 603482350068471818 603482350068472851) (.leaf 612489549323303013 612489549323304121) ) ) (.node 71
  (.node 70 (.leaf 621496748578142529 621496748578143717) (.leaf 630503947832990996 630503947832992268) )
  (.node 72 (.leaf 639511147087849082 639511147087850443) (.leaf 648518346342717493 648518346342718949) ) ) )
  (.node 76 (.node 74 (.leaf 657525545597596978 657525545597598533) (.node 75
  (.leaf 666532744852488327 666532744852489987) (.leaf 675539944107392375 675539944107394146) ) ) (.node 78
  (.node 77 (.leaf 684547143362310004 684547143362311892) (.leaf 693554342617242143 693554342617244155) )
  (.node 79 (.leaf 702561541872189773 702561541872191915) (.leaf 711568741127153925 711568741127156204) ) ) )
  ) ) (.node 93 (.node 86 (.node 83 (.node 81 (.leaf 720575940382135687 720575940382138110) (.node 82
  (.leaf 729583139637136201 729583139637138775) (.leaf 738590338892156669 738590338892159402) ) ) (.node 84
  (.leaf 747597538147198354 747597538147201254) (.node 85 (.leaf 756604737402262581 756604737402265656)
  (.leaf 765611936657350741 765611936657353999) ) ) ) (.node 89 (.node 87
  (.leaf 774619135912464293 774619135912467743) (.node 88 (.leaf 783626335167604766 783626335167608417)
  (.leaf 792633534422773762 792633534422777624) ) ) (.node 91 (.node 90
  (.leaf 801640733677972959 801640733677977041) (.leaf 810647932933204111 810647932933208424) ) (.node 92
  (.leaf 819655132188469055 819655132188473609) (.leaf 828662331443769710 828662331443774515) ) ) ) )
  (.node 100 (.node 96 (.node 94 (.leaf 837669530699108081 837669530699113149) (.node 95
  (.leaf 846676729954486264 846676729954491606) (.leaf 855683929209906445 855683929209912073) ) ) (.node 98
  (.node 97 (.leaf 864691128465370906 864691128465376833) (.leaf 873698327720882028 873698327720888266) )
  (.node 99 (.leaf 882705526976442291 882705526976448853) (.leaf 891712726232054282 891712726232061181) ) ) )
  (.node 103 (.node 101 (.leaf 900719925487720693 900719925487727944) (.node 102
  (.leaf 909727124743444330 909727124743451946) (.leaf 918734323999228111 918734323999236107) ) ) (.node 105
  (.node 104 (.leaf 927741523255075073 927741523255083465) (.leaf 936748722510988374 936748722510997178) )
  (.node 106 (.leaf 945755921766971298 945755921766980530) (.leaf 954763121023027257 954763121023036933) ) ) )
  ) ) ) ) (.node 161 (.node 134 (.node 120 (.node 113 (.node 110 (.node 108
  (.leaf 963770320279159796 963770320279169933) (.node 109 (.leaf 972777519535372596 972777519535383211)
  (.leaf 981784718791669477 981784718791680589) ) ) (.node 111 (.leaf 990791918048054405 990791918048066033)
  (.node 112 (.leaf 999799117304531494 999799117304543656) (.leaf 1008806316561105009 1008806316561117725) ) )
  ) (.node 116 (.node 114 (.leaf 1017813515817779373 1017813515817792663) (.node 115
  (.leaf 1026820715074559169 1026820715074573054) (.leaf 1035827914331449146 1035827914331463646) ) )
  (.node 118 (.node 117 (.leaf 1044835113588454221 1044835113588469358)
  (.leaf 1053842312845579486 1053842312845595283) ) (.node 119 (.leaf 1062849512102830212 1062849512102846691)
  (.leaf 1071856711360211852 1071856711360229038) ) ) ) ) (.node 127 (.node 123 (.node 121
  (.leaf 1080863910617730049 1080863910617747965) (.node 122 (.leaf 1089871109875390637 1089871109875409308)
  (.leaf 1098878309133199649 1098878309133219100) ) ) (.node 125 (.node 124
  (.leaf 1107885508391163320 1107885508391183578) (.leaf 1116892707649288093 1116892707649309184) ) (.node 126
  (.leaf 1125899906907580625 1125899906907602576) (.leaf 1134907106166047790 1134907106166070629) ) ) )
  (.node 130 (.node 128 (.leaf 1143914305424696685 1143914305424720441) (.node 129
  (.leaf 1152921504683534637 1152921504683559339) (.leaf 1161928703942569208 1161928703942594886) ) )
  (.node 132 (.node 131 (.leaf 1170935903201808198 1170935903201834883)
  (.leaf 1179943102461259655 1179943102461287378) ) (.node 133 (.leaf 1188950301720931877 1188950301720960670)
  (.leaf 1197957500980833419 1197957500980863316) ) ) ) ) ) (.node 147 (.node 140 (.node 137 (.node 135
  (.leaf 1206964700240973101 1206964700241004135) (.node 136 (.leaf 1215971899501360010 1215971899501392216)
  (.leaf 1224979098762003510 1224979098762036923) ) ) (.node 138
  (.leaf 1233986298022913246 1233986298022947902) (.node 139 (.leaf 1242993497284099151 1242993497284135086)
  (.leaf 1252000696545571452 1252000696545608704) ) ) ) (.node 143 (.node 141
  (.leaf 1261007895807340677 1261007895807379285) (.node 142 (.leaf 1270015095069417662 1270015095069457665)
  (.leaf 1279022294331813556 1279022294331854994) ) ) (.node 145 (.node 144
  (.leaf 1288029493594539829 1288029493594582743) (.leaf 1297036692857608279 1297036692857652710) ) (.node 146
  (.leaf 1306043892121031039 1306043892121077030) (.leaf 1315051091384820582 1315051091384868177) ) ) ) )
  (.node 154 (.node 150 (.node 148 (.leaf 1324058290648989733 1324058290649038976) (.node 149
  (.leaf 1333065489913551670 1333065489913602607) (.leaf 1342072689178519937 1342072689178572614) ) )
  (.node 152 (.node 151 (.leaf 1351079888443908447 1351079888443962911)
  (.leaf 1360087087709731493 1360087087709787793) ) (.node 153 (.leaf 1369094286976003753 1369094286976061939)
  (.leaf 1378101486242740301 1378101486242800422) ) ) ) (.node 157 (.node 155
  (.leaf 1387108685509956611 1387108685510018719) (.node 156 (.leaf 1396115884777668568 1396115884777732715)
  (.leaf 1405123084045892475 1405123084045958714) ) ) (.node 159 (.node 158
  (.leaf 1414130283314645060 1414130283314713445) (.leaf 1423137482583943486 1423137482584014073) ) (.node 160
  (.leaf 1432144681853805360 1432144681853878205) (.leaf 1441151881124248740 1441151881124323900) ) ) ) ) ) )
  (.node 188 (.node 174 (.node 167 (.node 164 (.node 162 (.leaf 1450159080395292143 1450159080395369677)
  (.node 163 (.leaf 1459166279666954555 1459166279667034523) (.leaf 1468173478939255441 1468173478939337903) )
  ) (.node 165 (.leaf 1477180678212214751 1477180678212299769) (.node 166
  (.leaf 1486187877485852931 1486187877485940569) (.leaf 1495195076760190932 1495195076760281254) ) ) )
  (.node 170 (.node 168 (.leaf 1504202276035250220 1504202276035343291) (.node 169
  (.leaf 1513209475311052783 1513209475311148670) (.leaf 1522216674587621143 1522216674587719914) ) )
  (.node 172 (.node 171 (.leaf 1531223873864978364 1531223873865080089)
  (.leaf 1540231073143148064 1540231073143252812) ) (.node 173 (.leaf 1549238272422154421 1549238272422262264)
  (.leaf 1558245471702022186 1558245471702133197) ) ) ) ) (.node 181 (.node 177 (.node 175
  (.leaf 1567252670982776694 1567252670982890946) (.node 176 (.leaf 1576259870264443870 1576259870264561439)
  (.leaf 1585267069547050244 1585267069547171207) ) ) (.node 179 (.node 178
  (.leaf 1594274268830622958 1594274268830747393) (.leaf 1603281468115189779 1603281468115317765) ) (.node 180
  (.leaf 1612288667400779108 1612288667400910725) (.leaf 1621295866687419991 1621295866687555322) ) ) )
  (.node 184 (.node 182 (.leaf 1630303065975142131 1630303065975281260) (.node 183
  (.leaf 1639310265263975899 1639310265264118910) (.leaf 1648317464553952344 1648317464554099323) ) )
  (.node 186 (.node 185 (.leaf 1657324663845103205 1657324663845254240)
  (.leaf 1666331863137460922 1666331863137616102) ) (.node 187 (.leaf 1675339062431058649 1675339062431218065)
  (.leaf 1684346261725930264 1684346261726094007) ) ) ) ) ) (.node 201 (.node 194 (.node 191 (.node 189
  (.leaf 1693353461022110381 1693353461022278545) (.node 190 (.leaf 1702360660319634363 1702360660319807043)
  (.leaf 1711367859618538333 1711367859618715626) ) ) (.node 192
  (.leaf 1720375058918859187 1720375058919041191) (.node 193 (.leaf 1729382258220634607 1729382258220821421)
  (.leaf 1738389457523903070 1738389457524094796) ) ) ) (.node 197 (.node 195
  (.leaf 1747396656828703866 1747396656828900606) (.node 196 (.leaf 1756403856135077105 1756403856135278964)
  (.leaf 1765411055443063735 1765411055443270819) ) ) (.node 199 (.node 198
  (.leaf 1774418254752705551 1774418254752917968) (.leaf 1783425454064045210 1783425454064263069) ) (.node 200
  (.leaf 1792432653377126245 1792432653377349657) (.leaf 1801439852691993076 1801439852692222154) ) ) ) )
  (.node 208 (.node 204 (.node 202 (.leaf 1810447052008691026 1810447052008925884) (.node 203
  (.leaf 1819454251327266333 1819454251327507087) (.leaf 1828461450647766164 1828461450648012933) ) )
  (.node 206 (.node 205 (.leaf 1837468649970238631 1837468649970491534)
  (.leaf 1846475849294732802 1846475849294991961) ) (.node 207 (.leaf 1855483048621298717 1855483048621564255)
  (.leaf 1864490247949987401 1864490247950259444) ) ) ) (.node 211 (.node 209
  (.leaf 1873497447280850882 1873497447281129556) (.node 210 (.leaf 1882504646613942201 1882504646614227635)
  (.leaf 1891511845949315429 1891511845949607754) ) ) (.node 213 (.node 212
  (.leaf 1900519045287025683 1900519045287325031) (.leaf 1909526244627129139 1909526244627435644) ) (.node 214
  (.leaf 1918533443969683049 1918533443969996847) (.leaf 1927540643314745754 1927540643315066984) ) ) ) ) ) )
  ) ) (.node 322 (.node 268 (.node 241 (.node 228 (.node 221 (.node 218 (.node 216
  (.leaf 1936547842662376703 1936547842662705505) (.node 217 (.leaf 1945555042012636465 1945555042012972981)
  (.leaf 1954562241365586747 1954562241365931121) ) ) (.node 219
  (.leaf 1963569440721290409 1963569440721642788) (.node 220 (.leaf 1972576640079811482 1972576640080172014)
  (.leaf 1981583839441215181 1981583839441584016) ) ) ) (.node 224 (.node 222
  (.leaf 1990591038805567924 1990591038805945215) (.node 223 (.leaf 1999598238172937348 1999598238173323248)
  (.leaf 2008605437543392324 2008605437543786990) ) ) (.node 226 (.node 225
  (.leaf 2017612636917002976 2017612636917406567) (.leaf 2026619836293840698 2026619836294253375) ) (.node 227
  (.leaf 2035627035673978169 2035627035674400095) (.leaf 2044634235057489373 2044634235057920713) ) ) ) )
  (.node 234 (.node 231 (.node 229 (.leaf 2053641434444449614 2053641434444890536) (.node 230
  (.leaf 2062648633834935536 2062648633835386209) (.leaf 2071655833229025138 2071655833229485734) ) )
  (.node 232 (.leaf 2080663032626797795 2080663032627268487) (.node 233
  (.leaf 2089670232028334273 2089670232028815238) (.leaf 2098677431433716750 2098677431434208167) ) ) )
  (.node 237 (.node 235 (.leaf 2107684630843028833 2107684630843530882) (.node 236
  (.leaf 2116691830256355576 2116691830256868441) (.leaf 2125699029673783500 2125699029674307367) ) )
  (.node 239 (.node 238 (.leaf 2134706229095400612 2134706229095935668)
  (.leaf 2143713428521296422 2143713428521842858) ) (.node 240 (.leaf 2152720627951561965 2152720627952119974)
  (.leaf 2161727827386289818 2161727827386859595) ) ) ) ) ) (.node 254 (.node 247 (.node 244 (.node 242
  (.leaf 2170735026825574121 2170735026826155864) (.node 243 (.leaf 2179742226269510596 2179742226270104506)
  (.leaf 2188749425718196568 2188749425718802847) ) ) (.node 245
  (.leaf 2197756625171730982 2197756625172349836) (.node 246 (.leaf 2206763824630214428 2206763824630846064)
  (.leaf 2215771024093749157 2215771024094393785) ) ) ) (.node 250 (.node 248
  (.leaf 2224778223562439103 2224778223563096936) (.node 249 (.leaf 2233785423036389904 2233785423037061159)
  (.leaf 2242792622515708924 2242792622516393819) ) ) (.node 252 (.node 251
  (.leaf 2251799822000505272 2251799822001204027) (.leaf 2260807021490889824 2260807021491602662) ) (.node 253
  (.leaf 2269814220986975244 2269814220987702392) (.leaf 2278821420488876006 2278821420489617693) ) ) ) )
  (.node 261 (.node 257 (.node 255 (.leaf 2287828619996708416 2287828619997464874) (.node 256
  (.leaf 2296835819510590634 2296835819511362097) (.leaf 2305843019030642695 2305843019031429400) ) )
  (.node 259 (.node 258 (.leaf 2314850218556986532 2314850218557788719)
  (.leaf 2323857418089745998 2323857418090563910) ) (.node 260 (.leaf 2332864617629046889 2332864617629880772)
  (.leaf 2341871817175016967 2341871817175867070) ) ) ) (.node 264 (.node 262
  (.leaf 2350879016727785982 2350879016728652557) (.node 263 (.leaf 2359886216287485697 2359886216288368997)
  (.leaf 2368893415854249909 2368893415855150191) ) ) (.node 266 (.node 265
  (.leaf 2377900615428214473 2377900615429131998) (.leaf 2386907815009517327 2386907815010452359) ) (.node 267
  (.leaf 2395915014598298516 2395915014599251320) (.leaf 2404922214194700213 2404922214195671058) ) ) ) ) ) )
  (.node 295 (.node 281 (.node 274 (.node 271 (.node 269 (.leaf 2413929413798866746 2413929413799855905)
  (.node 270 (.leaf 2422936613410944622 2422936613411952371) (.leaf 2431943813031082552 2431943813032109169) )
  ) (.node 272 (.leaf 2440951012659431473 2440951012660477240) (.node 273
  (.leaf 2449958212296144577 2449958212297209778) (.leaf 2458965411941377333 2458965411942462256) ) ) )
  (.node 277 (.node 275 (.leaf 2467972611595287513 2467972611596392449) (.node 276
  (.leaf 2476979811258035219 2476979811259160463) (.leaf 2485987010929782907 2485987010930928756) ) )
  (.node 279 (.node 278 (.leaf 2494994210610695413 2494994210611862168)
  (.leaf 2504001410300939980 2504001410302127946) ) (.node 280 (.leaf 2513008610000686285 2513008610001895768)
  (.leaf 2522015809710106462 2522015809711337773) ) ) ) ) (.node 288 (.node 284 (.node 282
  (.leaf 2531023009429375132 2531023009430628586) (.node 283 (.leaf 2540030209158669430 2540030209159945344)
  (.leaf 2549037408898169028 2549037408899467723) ) ) (.node 286 (.node 285
  (.leaf 2558044608648056167 2558044608649377967) (.leaf 2567051808408515682 2567051808409860915) ) (.node 287
  (.leaf 2576059008179735030 2576059008181104027) (.leaf 2585066207961904317 2585066207963297413) ) ) )
  (.node 291 (.node 289 (.leaf 2594073407755216328 2594073407756633861) (.node 290
  (.leaf 2603080607559866553 2603080607561308865) (.leaf 2612087807376053217 2612087807377520653) ) )
  (.node 293 (.node 292 (.leaf 2621095007203977307 2621095007205470216)
  (.leaf 2630102207043842603 2630102207045361338) ) (.node 294 (.leaf 2639109406895855705 2639109406897400622)
  (.leaf 2648116606760226064 2648116606761797522) ) ) ) ) ) (.node 308 (.node 301 (.node 298 (.node 296
  (.leaf 2657123806637166008 2657123806638764372) (.node 297 (.leaf 2666131006526890776 2666131006528516413)
  (.leaf 2675138206429618546 2675138206431271827) ) ) (.node 299
  (.leaf 2684145406345570463 2684145406347251763) (.node 300 (.leaf 2693152606274970671 2693152606276680369)
  (.leaf 2702159806218046345 2702159806219784823) ) ) ) (.node 304 (.node 302
  (.leaf 2711167006175027719 2711167006176795363) (.node 303 (.leaf 2720174206146148117 2720174206147945318)
  (.leaf 2729181406131643986 2729181406133471137) ) ) (.node 306 (.node 305
  (.leaf 2738188606131754925 2738188606133612424) (.leaf 2747195806146723717 2747195806148611967) ) (.node 307
  (.leaf 2756203006176796363 2756203006178715770) (.leaf 2765210206222222110 2765210206224173084) ) ) ) )
  (.node 315 (.node 311 (.node 309 (.leaf 2774217406283253487 2774217406285236441) (.node 310
  (.leaf 2783224606360146333 2783224606362161686) (.leaf 2792231806453159833 2792231806455208007) ) )
  (.node 313 (.node 312 (.leaf 2801239006562556548 2801239006564637970)
  (.leaf 2810246206688602452 2810246206690717552) ) (.node 314 (.leaf 2819253406831566960 2819253406833716173)
  (.leaf 2828260606991722965 2828260606993906730) ) ) ) (.node 318 (.node 316
  (.leaf 2837267807169346871 2837267807171565630) (.node 317 (.leaf 2846275007364718624 2846275007366972825)
  (.leaf 2855282207578121750 2855282207580411844) ) ) (.node 320 (.node 319
  (.leaf 2864289407809843386 2864289407812169829) (.leaf 2873296608060174317 2873296608062537569) ) (.node 321
  (.leaf 2882303808329409009 2882303808331809534) (.leaf 2891311008617845643 2891311008620283910) ) ) ) ) ) )
  ) (.node 376 (.node 349 (.node 335 (.node 328 (.node 325 (.node 323
  (.leaf 2900318208925786153 2900318208928262635) (.node 324 (.leaf 2909325409253536258 2909325409256051433)
  (.leaf 2918332609601405500 2918332609603959851) ) ) (.node 326
  (.leaf 2927339809969707279 2927339809972301292) (.node 327 (.leaf 2936347010358758888 2936347010361393055)
  (.leaf 2945354210768881551 2945354210771556368) ) ) ) (.node 331 (.node 329
  (.leaf 2954361411200400458 2954361411203116425) (.node 330 (.leaf 2963368611653644801 2963368611656402423)
  (.leaf 2972375812128947813 2972375812131747600) ) ) (.node 333 (.node 332
  (.leaf 2981383012626646804 2981383012629489270) (.leaf 2990390213147083198 2990390213149968861) ) (.node 334
  (.leaf 2999397413690602570 2999397413693531954) (.leaf 3008404614257554686 3008404614260528319) ) ) ) )
  (.node 342 (.node 338 (.node 336 (.leaf 3017411814848293538 3017411814851311954) (.node 337
  (.leaf 3026419015463177384 3026419015466241122) (.leaf 3035426216102568788 3035426216105678390) ) )
  (.node 340 (.node 339 (.leaf 3044433416766834655 3044433416769990669)
  (.leaf 3053440617456346272 3053440617459549251) ) (.node 341 (.leaf 3062447818171479348 3062447818174729849)
  (.leaf 3071455018912614051 3071455018915912637) ) ) ) (.node 345 (.node 343
  (.leaf 3080462219680135051 3080462219683482288) (.node 344 (.leaf 3089469420474431555 3089469420477828016)
  (.leaf 3098476621295897351 3098476621299343614) ) ) (.node 347 (.node 346
  (.leaf 3107483822144930848 3107483822148427496) (.leaf 3116491023021935116 3116491023025482736) ) (.node 348
  (.leaf 3125498223927317924 3125498223930917109) (.leaf 3134505424861491786 3134505424865143134) ) ) ) ) )
  (.node 362 (.node 355 (.node 352 (.node 350 (.leaf 3143512625824873999 3143512625828578113) (.node 351
  (.leaf 3152519826817886686 3152519826821644174) (.leaf 3161527027840956835 3161527027844768311) ) )
  (.node 353 (.leaf 3170534228894516345 3170534228898382428) (.node 354
  (.leaf 3179541429979002066 3179541429982923380) (.leaf 3188548631094855841 3188548631098833015) ) ) )
  (.node 358 (.node 356 (.leaf 3197555832242524549 3197555832246558219) (.node 357
  (.leaf 3206563033422460150 3206563033426550956) (.leaf 3215570234635119726 3215570234639268314) ) )
  (.node 360 (.node 359 (.leaf 3224577435880965524 3224577435885172545)
  (.leaf 3233584637160465002 3233584637164731113) ) (.node 361 (.leaf 3242591838474090871 3242591838478416734)
  (.leaf 3251599039822321141 3251599039826707423) ) ) ) ) (.node 369 (.node 365 (.node 363
  (.leaf 3260606241205639162 3260606241210086537) (.node 364 (.leaf 3269613442624533672 3269613442629042819)
  (.leaf 3278620644079498842 3278620644084070445) ) ) (.node 367 (.node 366
  (.leaf 3287627845571034318 3287627845575669068) (.leaf 3296635047099645270 3296635047104343863) ) (.node 368
  (.leaf 3305642248665842435 3305642248670605573) (.leaf 3314649450270142165 3314649450274970555) ) ) )
  (.node 372 (.node 370 (.leaf 3323656651913066472 3323656651917960827) (.node 371
  (.leaf 3332663853595143074 3332663853600104114) (.leaf 3341671055316905443 3341671055321933893) ) )
  (.node 374 (.node 373 (.leaf 3350678257078892851 3350678257083989442)
  (.leaf 3359685458881650418 3359685458886815887) ) (.node 375 (.leaf 3368692660725729158 3368692660730964247)
  (.leaf 3377699862611686028 3377699862616991486) ) ) ) ) ) ) (.node 403 (.node 389 (.node 382 (.node 379
  (.node 377 (.leaf 3386707064540083976 3386707064545460558) (.node 378
  (.leaf 3395714266511491989 3395714266516940455) (.leaf 3404721468526485140 3404721468532006258) ) )
  (.node 380 (.leaf 3413728670585644639 3413728670591239182) (.node 381
  (.leaf 3422735872689557880 3422735872695226628) (.leaf 3431743074838818493 3431743074844562231) ) ) )
  (.node 385 (.node 383 (.leaf 3440750277034026391 3440750277039845911) (.node 384
  (.leaf 3449757479275787820 3449757479281683920) (.leaf 3458764681564715411 3458764681570688895) ) )
  (.node 387 (.node 386 (.leaf 3467771883901428228 3467771883907479906)
  (.leaf 3476779086286551819 3476779086292682508) ) (.node 388 (.leaf 3485786288720718268 3485786288726928791)
  (.leaf 3494793491204566246 3494793491210857433) ) ) ) ) (.node 396 (.node 392 (.node 390
  (.leaf 3503800693738741061 3503800693745113748) (.node 391 (.leaf 3512807896323894711 3512807896330349741)
  (.leaf 3521815098960685935 3521815098967224157) ) ) (.node 394 (.node 393
  (.leaf 3530822301649780266 3530822301656402536) (.leaf 3539829504391850083 3539829504398557263) ) (.node 395
  (.leaf 3548836707187574663 3548836707194367622) (.leaf 3557843910037640235 3557843910044519849) ) ) )
  (.node 399 (.node 397 (.leaf 3566851112942740034 3566851112949707185) (.node 398
  (.leaf 3575858315903574352 3575858315910629929) (.leaf 3584865518920850594 3584865518927995493) ) )
  (.node 401 (.node 400 (.leaf 3593872721995283331 3593872722002518455)
  (.leaf 3602879925127594356 3602879925134920614) ) (.node 402 (.leaf 3611887128318512736 3611887128325931044)
  (.leaf 3620894331568774868 3620894331576286149) ) ) ) ) ) (.node 416 (.node 409 (.node 406 (.node 404
  (.leaf 3629901534879124535 3629901534886729720) (.node 405 (.leaf 3638908738250312962 3638908738258012987)
  (.leaf 3647915941683098868 3647915941690894678) ) ) (.node 407
  (.leaf 3656923145178248527 3656923145186141073) (.node 408 (.leaf 3665930348736535821 3665930348744526061)
  (.leaf 3674937552358742297 3674937552366831196) ) ) ) (.node 412 (.node 410
  (.leaf 3683944756045657224 3683944756053845755) (.node 411 (.leaf 3692951959798077652 3692951959806366794)
  (.leaf 3701959163616808467 3701959163625199207) ) ) (.node 414 (.node 413
  (.leaf 3710966367502662449 3710966367511155781) (.leaf 3719973571456460331 3719973571465057256) ) (.node 415
  (.leaf 3728980775479030857 3728980775487732384) (.leaf 3737987979571210839 3737987979580017985) ) ) ) )
  (.node 423 (.node 419 (.node 417 (.leaf 3746995183733845219 3746995183742759007) (.node 418
  (.leaf 3756002387967787126 3756002387976808586) (.leaf 3765009592273897934 3765009592283028105) ) )
  (.node 421 (.node 420 (.leaf 3774016796653047325 3774016796662287252)
  (.leaf 3783024001106113346 3783024001115464083) ) (.node 422 (.leaf 3792031205633982472 3792031205643445080)
  (.leaf 3801038410237549664 3801038410247125212) ) ) ) (.node 426 (.node 424
  (.leaf 3810045614917718432 3810045614927407995) (.node 425 (.leaf 3819052819675400894 3819052819685205557)
  (.leaf 3828060024511517840 3828060024521438693) ) ) (.node 428 (.node 427
  (.leaf 3837067229426998791 3837067229437036934) (.leaf 3846074434422782062 3846074434432938602) ) (.node 429
  (.leaf 3855081639499814826 3855081639510090878) (.leaf 3864088844659053175 3864088844669449861) ) ) ) ) ) )
  ) ) ) (.node 645 (.node 537 (.node 483 (.node 456 (.node 443 (.node 436 (.node 433 (.node 431
  (.leaf 3873096049901462182 3873096049911980633) (.node 432 (.leaf 3882103255228015966 3882103255238657321)
  (.leaf 3891110460639697755 3891110460650463161) ) ) (.node 434
  (.leaf 3900117666137499950 3900117666148390561) (.node 435 (.leaf 3909124871722424187 3909124871733441166)
  (.leaf 3918132077395481405 3918132077406625922) ) ) ) (.node 439 (.node 437
  (.leaf 3927139283157691908 3927139283168965142) (.node 438 (.leaf 3936146489010085430 3936146489021488568)
  (.leaf 3945153694953701202 3945153694965235440) ) ) (.node 441 (.node 440
  (.leaf 3954160900989588016 3954160901001254557) (.leaf 3963168107118804293 3963168107130604348) ) (.node 442
  (.leaf 3972175313342418146 3972175313354352935) (.leaf 3981182519661507448 3981182519673578201) ) ) ) )
  (.node 449 (.node 446 (.node 444 (.leaf 3990189726077159901 3990189726089367854) (.node 445
  (.leaf 3999196932590473100 3999196932602819498) (.leaf 4008204139202554601 4008204139215040698) ) )
  (.node 447 (.leaf 4017211345914521990 4017211345927149048) (.node 448
  (.leaf 4026218552727502950 4026218552740272240) (.leaf 4035225759642635330 4035225759655548131) ) ) )
  (.node 452 (.node 450 (.leaf 4044232966661067213 4044232966674124813) (.node 451
  (.leaf 4053240173783956985 4053240173797160680) (.leaf 4062247381012473405 4062247381025824501) ) )
  (.node 454 (.node 453 (.leaf 4071254588347795674 4071254588361295485)
  (.leaf 4080261795791113505 4080261795804763353) ) (.node 455 (.leaf 4089269003343627193 4089269003357428410)
  (.leaf 4098276211006547686 4098276211020501612) ) ) ) ) ) (.node 469 (.node 462 (.node 459 (.node 457
  (.leaf 4107283418781096655 4107283418795204640) (.node 458 (.leaf 4116290626668506567 4116290626682769969)
  (.leaf 4125297834670020753 4125297834684440939) ) ) (.node 460
  (.leaf 4134305042786893484 4134305042801471830) (.node 461 (.leaf 4143312251020390039 4143312251035127931)
  (.leaf 4152319459371786782 4152319459386685614) ) ) ) (.node 465 (.node 463
  (.leaf 4161326667842371230 4161326667857432405) (.node 464 (.leaf 4170333876433442129 4170333876448667060)
  (.leaf 4179341085146309526 4179341085161699635) ) ) (.node 467 (.node 466
  (.leaf 4188348293982294844 4188348293997851563) (.leaf 4197355502942730955 4197355502958455724) ) (.node 468
  (.leaf 4206362712028962255 4206362712044856524) (.leaf 4215369921242344738 4215369921258409966) ) ) ) )
  (.node 476 (.node 472 (.node 470 (.leaf 4224377130584246071 4224377130600483726) (.node 471
  (.leaf 4233384340056045669 4233384340072457230) (.leaf 4242391549659134772 4242391549675721726) ) )
  (.node 474 (.node 473 (.leaf 4251398759394916521 4251398759411680365)
  (.leaf 4260405969264806031 4260405969281748272) ) (.node 475 (.leaf 4269413179270230472 4269413179287352626)
  (.leaf 4278420389412629143 4278420389429932736) ) ) ) (.node 479 (.node 477
  (.leaf 4287427599693453551 4287427599710940118) (.node 478 (.leaf 4296434810114167487 4296434810131838574)
  (.leaf 4305442020676247105 4305442020694104266) ) ) (.node 481 (.node 480
  (.leaf 4314449231381180999 4314449231399225800) (.leaf 4323456442230470285 4323456442248704300) ) (.node 482
  (.leaf 4332463653225628675 4332463653244053489) (.leaf 4341470864368182559 4341470864386799767) ) ) ) ) ) )
  (.node 510 (.node 496 (.node 489 (.node 486 (.node 484 (.leaf 4350478075659671086 4350478075678482292)
  (.node 485 (.leaf 4359485287101646240 4359485287120653060) (.leaf 4368492498695672925 4368492498714876982) )
  ) (.node 487 (.leaf 4377499710443329040 4377499710462731970) (.node 488
  (.leaf 4386506922346205565 4386506922365809013) (.leaf 4395514134405906640 4395514134425712261) ) ) )
  (.node 492 (.node 490 (.leaf 4404521346624049646 4404521346644059106) (.node 491
  (.leaf 4413528559002265289 4413528559022480263) (.leaf 4422535771542197680 4422535771562619854) ) )
  (.node 494 (.node 493 (.leaf 4431542984245504419 4431542984266135489)
  (.leaf 4440550197113856677 4440550197134698350) ) (.node 495 (.leaf 4449557410148939280 4449557410169993274)
  (.leaf 4458564623352450794 4458564623373718836) ) ) ) ) (.node 503 (.node 499 (.node 497
  (.leaf 4467571836726103605 4467571836747587435) (.node 498 (.leaf 4476579050271624008 4476579050293325375)
  (.leaf 4485586263990752289 4485586264012672952) ) ) (.node 501 (.node 500
  (.leaf 4494593477885242810 4494593477907384539) (.leaf 4503600691956864095 4503600691979228671) ) (.node 502
  (.leaf 4512607906207398916 4512607906229988130) (.leaf 4521615120638644378 4521615120661460033) ) ) )
  (.node 506 (.node 504 (.leaf 4530622335252412006 4530622335275455916) (.node 505
  (.leaf 4539629550050527833 4539629550073801822) (.leaf 4548636765034832485 4548636765058338387) ) )
  (.node 508 (.node 507 (.leaf 4557643980207181269 4557643980230920931)
  (.leaf 4566651195569444261 4566651195593419540) ) (.node 509 (.leaf 4575658411123506396 4575658411147719160)
  (.leaf 4584665626871267553 4584665626895719682) ) ) ) ) ) (.node 523 (.node 516 (.node 513 (.node 511
  (.leaf 4593672842814642646 4593672842839336031) (.node 512 (.leaf 4602680058955561714 4602680058980498256)
  (.leaf 4611687275295970009 4611687275321151620) ) ) (.node 514
  (.leaf 4620694491837828085 4620694491863256690) (.node 515 (.leaf 4629701708583111892 4629701708608789426)
  (.leaf 4638708925533812862 4638708925559741272) ) ) ) (.node 519 (.node 517
  (.leaf 4647716142691938004 4647716142718119248) (.node 518 (.leaf 4656723360059509992 4656723360085946041)
  (.leaf 4665730577638567260 4665730577665260095) ) ) (.node 521 (.node 520
  (.leaf 4674737795431164092 4674737795458115706) (.leaf 4683745013439370715 4683745013466583112) ) (.node 522
  (.leaf 4692752231665273391 4692752231692748587) (.leaf 4701759450110974511 4701759450138714534) ) ) ) )
  (.node 530 (.node 526 (.node 524 (.leaf 4710766668778592688 4710766668806599578) (.node 525
  (.leaf 4719773887670262853 4719773887698538660) (.leaf 4728781106788136345 4728781106816683133) ) )
  (.node 528 (.node 527 (.leaf 4737788326134381010 4737788326163200854)
  (.leaf 4746795545711181293 4746795545740276280) ) (.node 529 (.leaf 4755802765520738335 4755802765550110564)
  (.leaf 4764809985565270068 4764809985594921650) ) ) ) (.node 533 (.node 531
  (.leaf 4773817205847011311 4773817205876944369) (.node 532 (.leaf 4782824426368213867 4782824426398430536)
  (.leaf 4791831647131146619 4791831647161649046) ) ) (.node 535 (.node 534
  (.leaf 4800838868138095628 4800838868168885973) (.leaf 4809846089391364231 4809846089422444664) ) (.node 536
  (.leaf 4818853310893273136 4818853310924645842) (.leaf 4827860532646160524 4827860532677827699) ) ) ) ) ) )
  ) (.node 591 (.node 564 (.node 550 (.node 543 (.node 540 (.node 538
  (.leaf 4836867754652382147 4836867754684345999) (.node 539 (.leaf 4845874976914311424 4845874976946574175)
  (.leaf 4854882199434339544 4854882199466903427) ) ) (.node 541
  (.leaf 4863889422214875564 4863889422247742826) (.node 542 (.leaf 4872896645258346510 4872896645291519409)
  (.leaf 4881903868567197477 4881903868600678285) ) ) ) (.node 546 (.node 544
  (.leaf 4890911092143891730 4890911092177682730) (.node 545 (.leaf 4899918315990910806 4899918316025014294)
  (.leaf 4908925540110754614 4908925540145172900) ) ) (.node 548 (.node 547
  (.leaf 4917932764505941538 4917932764540676945) (.leaf 4926939989179008541 4926939989214063404) ) (.node 549
  (.leaf 4935947214132511266 4935947214167887932) (.leaf 4944954439369024139 4944954439404724970) ) ) ) )
  (.node 557 (.node 553 (.node 551 (.leaf 4953961664891140474 4953961664927167843) (.node 552
  (.leaf 4962968890701472576 4962968890737828870) (.leaf 4971976116802651846 4971976116839339465) ) )
  (.node 555 (.node 554 (.leaf 4980983343197328884 4980983343234350242)
  (.leaf 4989990569888173597 4989990569925531120) ) (.node 556 (.leaf 4998997796877875303 4998997796915571431)
  (.leaf 5008005024169142836 5008005024207180022) ) ) ) (.node 560 (.node 558
  (.leaf 5017012251764704654 5017012251803085364) (.node 559 (.leaf 5026019479667308945 5026019479706035658)
  (.leaf 5035026707879723733 5035026707918798943) ) ) (.node 562 (.node 561
  (.leaf 5044033936404736988 5044033936444163201) (.leaf 5053041165245156732 5053041165284936467) ) (.node 563
  (.leaf 5062048394403811146 5062048394443946938) (.leaf 5071055623883548682 5071055623924043078) ) ) ) ) )
  (.node 577 (.node 570 (.node 567 (.node 565 (.leaf 5080062853687238170 5080062853728093731) (.node 566
  (.leaf 5089070083817768928 5089070083858988229) (.leaf 5098077314278050871 5098077314319636500) ) )
  (.node 568 (.leaf 5107084545071014622 5107084545112969181) (.node 569
  (.leaf 5116091776199611622 5116091776241937728) (.leaf 5125099007666814242 5125099007709514525) ) ) )
  (.node 573 (.node 571 (.leaf 5134106239475615894 5134106239518692998) (.node 572
  (.leaf 5143113471629031143 5143113471672487726) (.leaf 5152120704130095818 5152120704173934552) ) )
  (.node 575 (.node 574 (.leaf 5161127936981867125 5161127937026090697)
  (.leaf 5170135170187423763 5170135170232034872) ) (.node 576 (.leaf 5179142403749866032 5179142403794867394)
  (.leaf 5188149637672315952 5188149637717710296) ) ) ) ) (.node 584 (.node 580 (.node 578
  (.leaf 5197156871957917375 5197156872003707444) (.node 579 (.leaf 5206164106609836098 5206164106656024650)
  (.leaf 5215171341631259981 5215171341677849788) ) ) (.node 582 (.node 581
  (.leaf 5224178577025399061 5224178577072392909) (.leaf 5233185812795485668 5233185812842886358) ) (.node 583
  (.leaf 5242193048944774541 5242193048992584889) (.leaf 5251200285476542945 5251200285524765781) ) ) )
  (.node 587 (.node 585 (.leaf 5260207522394090788 5260207522442728957) (.node 586
  (.leaf 5269214759700740738 5269214759749797101) (.leaf 5278221997399838343 5278221997449315774) ) )
  (.node 589 (.node 588 (.leaf 5287229235494752146 5287229235544653535)
  (.leaf 5296236473988873807 5296236474039202057) ) (.node 590 (.leaf 5305243712885618219 5305243712936376250)
  (.leaf 5314250952188423630 5314250952239614376) ) ) ) ) ) ) (.node 618 (.node 604 (.node 597 (.node 594
  (.node 592 (.leaf 5323258191900751761 5323258191952378172) (.node 593
  (.leaf 5332265432026087929 5332265432078152969) (.leaf 5341272672567941166 5341272672620447815) ) )
  (.node 595 (.leaf 5350279913529844340 5350279913582795592) (.node 596
  (.leaf 5359287154915354276 5359287154968753142) (.leaf 5368294396728051881 5368294396781901386) ) ) )
  (.node 600 (.node 598 (.leaf 5377301638971542264 5377301639025845448) (.node 599
  (.leaf 5386308881649454859 5386308881704214778) (.leaf 5395316124765443548 5395316124820663274) ) )
  (.node 602 (.node 601 (.leaf 5404323368323186788 5404323368378869408)
  (.leaf 5413330612326387731 5413330612382536347) ) (.node 603 (.leaf 5422337856778774350 5422337856835392081)
  (.leaf 5431345101684099564 5431345101741189544) ) ) ) ) (.node 611 (.node 607 (.node 605
  (.leaf 5440352347046141365 5440352347103706744) (.node 606 (.leaf 5449359592868702942 5449359592926746885)
  (.leaf 5458366839155612808 5458366839214138496) ) ) (.node 609 (.node 608
  (.leaf 5467374085910724925 5467374085969735556) (.leaf 5476381333137918834 5476381333197417621) ) (.node 610
  (.leaf 5485388580841099781 5485388580901089953) (.leaf 5494395829024198845 5494395829084683647) ) ) )
  (.node 614 (.node 612 (.leaf 5503403077691173066 5503403077752155760) (.node 613
  (.leaf 5512410326846005575 5512410326907489438) (.leaf 5521417576492705723 5521417576554694048) ) )
  (.node 616 (.node 615 (.leaf 5530424826635309210 5530424826697805307)
  (.leaf 5539432077277878215 5539432077340885410) ) (.node 617 (.leaf 5548439328424501527 5548439328488023164)
  (.leaf 5557446580079294678 5557446580143334115) ) ) ) ) ) (.node 631 (.node 624 (.node 621 (.node 619
  (.leaf 5566453832246400070 5566453832310960683) (.node 620 (.leaf 5575461084929987112 5575461084995072293)
  (.leaf 5584468338134252348 5584468338199865505) ) ) (.node 622
  (.leaf 5593475591863419592 5593475591929564151) (.node 623 (.leaf 5602482846121740060 5602482846188419464)
  (.leaf 5611490100913492506 5611490100980710213) ) ) ) (.node 627 (.node 625
  (.leaf 5620497356242983354 5620497356310742840) (.node 626 (.leaf 5629504612114546832 5629504612182851589)
  (.leaf 5638511868532545109 5638511868601398647) ) ) (.node 629 (.node 628
  (.leaf 5647519125501368429 5647519125570774274) (.leaf 5656526383025435247 5656526383095396942) ) (.node 630
  (.leaf 5665533641109192366 5665533641179713471) (.leaf 5674540899757115072 5674540899828199166) ) ) ) )
  (.node 638 (.node 634 (.node 632 (.leaf 5683548158973707274 5683548159045357951) (.node 633
  (.leaf 5692555418763501639 5692555418835722511) (.leaf 5701562679131059732 5701562679203854429) ) )
  (.node 636 (.node 635 (.leaf 5710569940080972153 5710569940154344321)
  (.leaf 5719577201617858676 5719577201691811980) ) (.node 637 (.leaf 5728584463746368391 5728584463820906513)
  (.leaf 5737591726471179840 5737591726546306479) ) ) ) (.node 641 (.node 639
  (.leaf 5746598989797001161 5746598989872720034) (.node 640 (.leaf 5755606253728570226 5755606253804885067)
  (.leaf 5764613518270654783 5764613518347569345) ) ) (.node 643 (.node 642
  (.leaf 5773620783428052599 5773620783505570652) (.leaf 5782628049205591600 5782628049283716932) ) (.node 644
  (.leaf 5791635315608130016 5791635315686866433) (.leaf 5800642582640556523 5800642582719907848) ) ) ) ) ) )
  ) ) (.node 753 (.node 699 (.node 672 (.node 658 (.node 651 (.node 648 (.node 646
  (.leaf 5809649850307790384 5809649850387760459) (.node 647 (.leaf 5818657118614781598 5818657118695374282)
  (.leaf 5827664387566511040 5827664387647730211) ) ) (.node 649
  (.leaf 5836671657167990609 5836671657249840163) (.node 650 (.leaf 5845678927424263370 5845678927506747222)
  (.leaf 5854686198340403704 5854686198423525786) ) ) ) (.node 654 (.node 652
  (.leaf 5863693469921517451 5863693470005281714) (.node 653 (.leaf 5872700742172742058 5872700742257152470)
  (.leaf 5881708015099246725 5881708015184307275) ) ) (.node 656 (.node 655
  (.leaf 5890715288706232555 5890715288791947249) (.leaf 5899722562998932701 5899722563085305564) ) (.node 657
  (.leaf 5908729837982612514 5908729838069647589) (.leaf 5917737113662569692 5917737113750271041) ) ) ) )
  (.node 665 (.node 661 (.node 659 (.leaf 5926744390044134431 5926744390132506135) (.node 660
  (.leaf 5935751667132669573 5935751667221715731) (.leaf 5944758944933570758 5944758945023295489) ) )
  (.node 663 (.node 662 (.leaf 5953766223452266575 5953766223542674016)
  (.leaf 5962773502694218712 5962773502785313020) ) (.node 664 (.leaf 5971780782664922109 5971780782756707460)
  (.leaf 5980788063369905111 5980788063462385699) ) ) ) (.node 668 (.node 666
  (.leaf 5989795344814729619 5989795344907909658) (.node 667 (.leaf 5998802627004991245 5998802627098874968)
  (.leaf 6007809909946319464 6007809910040911124) ) ) (.node 670 (.node 669
  (.leaf 6016817193644377771 6016817193739681639) (.leaf 6025824478104863833 6025824478200884200) ) (.node 671
  (.leaf 6034831763333509645 6034831763430250822) (.leaf 6043839049336081688 6043839049433548004) ) ) ) ) )
  (.node 685 (.node 678 (.node 675 (.node 673 (.leaf 6052846336118381080 6052846336216576886) (.node 674
  (.leaf 6061853623686243739 6061853623785173404) (.leaf 6070860912045540535 6070860912145208448) ) )
  (.node 676 (.leaf 6079868201202177451 6079868201302588020) (.node 677
  (.leaf 6088875491162095739 6088875491263253392) (.leaf 6097882781931272079 6097882782033181265) ) ) )
  (.node 681 (.node 679 (.leaf 6106890073515718739 6106890073618383926) (.node 680
  (.leaf 6115897365921483733 6115897366024909410) (.leaf 6124904659154650984 6124904659258841659) ) )
  (.node 683 (.node 682 (.leaf 6133911953221340480 6133911953326300682)
  (.leaf 6142919248127708440 6142919248233442718) ) (.node 684 (.leaf 6151926543879947472 6151926543986460395)
  (.leaf 6160933840484286736 6160933840591582893) ) ) ) ) (.node 692 (.node 688 (.node 686
  (.leaf 6169941137946992106 6169941138055076107) (.node 687 (.leaf 6178948436274366335 6178948436383242810)
  (.leaf 6187955735472749216 6187955735582422816) ) ) (.node 690 (.node 689
  (.leaf 6196963035548517748 6196963035658993143) (.leaf 6205970336508086298 6205970336619368181) ) (.node 691
  (.leaf 6214977638357906769 6214977638469999852) (.leaf 6223984941104468763 6223984941217377779) ) ) )
  (.node 695 (.node 693 (.leaf 6232992244754299748 6232992244868029451) (.node 694
  (.leaf 6241999549313965224 6241999549428520390) (.leaf 6251006854790068892 6251006854905454316) ) )
  (.node 697 (.node 696 (.leaf 6260014161189252817 6260014161305473316)
  (.leaf 6269021468518197601 6269021468635258013) ) (.node 698 (.leaf 6278028776783622548 6278028776901527731)
  (.leaf 6287036085992285834 6287036086111040669) ) ) ) ) ) ) (.node 726 (.node 712 (.node 705 (.node 702
  (.node 700 (.leaf 6296043396150984677 6296043396270594065) (.node 701
  (.leaf 6305050707266555506 6305050707387024370) (.leaf 6314058019345874132 6314058019467207416) ) )
  (.node 703 (.leaf 6323065332395855920 6323065332518058589) (.node 704
  (.leaf 6332072646423455958 6332072646546532999) (.leaf 6341079961435669230 6341079961559625653) ) ) )
  (.node 708 (.node 706 (.leaf 6350087277439530791 6350087277564371626) (.node 707
  (.leaf 6359094594442115936 6359094594567846235) (.leaf 6368101912450540377 6368101912577165213) ) )
  (.node 710 (.node 709 (.leaf 6377109231471960413 6377109231599484882)
  (.leaf 6386116551513573109 6386116551642002329) ) (.node 711 (.leaf 6395123872582616469 6395123872711955578)
  (.leaf 6404131194686369610 6404131194816623770) ) ) ) ) (.node 719 (.node 715 (.node 713
  (.leaf 6413138517832152941 6413138517963327335) (.node 714 (.leaf 6422145842027328337 6422145842159428170)
  (.leaf 6431153167279299318 6431153167412329818) ) ) (.node 717 (.node 716
  (.leaf 6440160493595511226 6440160493729477643) (.leaf 6449167820983451403 6449167821118359009) ) (.node 718
  (.leaf 6458175149450649369 6458175149586503460) (.leaf 6467182479004677003 6467182479141482896) ) ) )
  (.node 722 (.node 720 (.leaf 6476189809653148721 6476189809790911755) (.node 721
  (.leaf 6485197141403721656 6485197141542447194) (.leaf 6494204474264095841 6494204474403789268) ) )
  (.node 724 (.node 723 (.leaf 6503211808242014389 6503211808382681112)
  (.leaf 6512219143345263672 6512219143486909122) ) (.node 725 (.leaf 6521226479581673509 6521226479724303139)
  (.leaf 6530233816959117343 6530233817102736630) ) ) ) ) ) (.node 739 (.node 732 (.node 729 (.node 727
  (.leaf 6539241155485512429 6539241155630126872) (.node 728 (.leaf 6548248495168820016 6548248495314435137)
  (.leaf 6557255836017045530 6557255836163666874) ) ) (.node 730
  (.leaf 6566263178038238761 6566263178185871897) (.node 731 (.leaf 6575270521240494048 6575270521389144568)
  (.leaf 6584277865631950465 6584277865781623984) ) ) ) (.node 735 (.node 733
  (.leaf 6593285211220792007 6593285211371494164) (.node 734 (.leaf 6602292558015247778 6602292558166984234)
  (.leaf 6611299906023592177 6611299906176368618) ) ) (.node 737 (.node 736
  (.leaf 6620307255254145088 6620307255407967223) (.leaf 6629314605715272068 6629314605870145630) ) (.node 738
  (.leaf 6638321957415384535 6638321957571315280) (.leaf 6647329310362939960 6647329310519933669) ) ) ) )
  (.node 746 (.node 742 (.node 740 (.leaf 6656336664566442056 6656336664724504533) (.node 741
  (.leaf 6665344020034440968 6665344020193578041) (.leaf 6674351376775533467 6674351376935750988) ) )
  (.node 744 (.node 743 (.leaf 6683358734798363139 6683358734959666984)
  (.leaf 6692366094111620579 6692366094274016648) ) (.node 745 (.leaf 6701373454724043583 6701373454887537801)
  (.leaf 6710380816644417343 6710380816809015659) ) ) ) (.node 749 (.node 747
  (.leaf 6719388179881574641 6719388180047283027) (.node 748 (.leaf 6728395544444396042 6728395544611220495)
  (.leaf 6737402910341810090 6737402910509756632) ) ) (.node 751 (.node 750
  (.leaf 6746410277582793504 6746410277751868182) (.leaf 6755417646176371374 6755417646346580259) ) (.node 752
  (.leaf 6764425016131617359 6764425016302966546) (.leaf 6773432387457653882 6773432387630149492) ) ) ) ) ) )
  ) (.node 807 (.node 780 (.node 766 (.node 759 (.node 756 (.node 754
  (.leaf 6782439760163652330 6782439760337300508) (.node 755 (.leaf 6791447134258833251 6791447134433640167)
  (.leaf 6800454509752466555 6800454509928438404) ) ) (.node 757
  (.leaf 6809461886653871711 6809461886831014713) (.node 758 (.leaf 6818469264972417949 6818469265150738349)
  (.leaf 6827476644717524460 6827476644897028528) ) ) ) (.node 762 (.node 760
  (.leaf 6836484025898660598 6836484026079354630) (.node 761 (.leaf 6845491408525346080 6845491408707236397)
  (.leaf 6854498792607151191 6854498792790244139) ) ) (.node 764 (.node 763
  (.leaf 6863506178153696984 6863506178337998935) (.leaf 6872513565174655487 6872513565360172838) ) (.node 765
  (.leaf 6881520953679749903 6881520953866489077) (.leaf 6890528343678754818 6890528343866722263) ) ) ) )
  (.node 773 (.node 769 (.node 767 (.leaf 6899535735181496405 6899535735370698595) (.node 768
  (.leaf 6908543128197852628 6908543128388296063) (.leaf 6917550522737753451 6917550522929444657) ) )
  (.node 771 (.node 770 (.leaf 6926557918811181044 6926557919004126572)
  (.leaf 6935565316428169989 6935565316622376417) ) (.node 772 (.leaf 6944572715598807491 6944572715794281422)
  (.leaf 6953580116333233583 6953580116529981647) ) ) ) (.node 776 (.node 774
  (.leaf 6962587518641641337 6962587518839670191) (.node 775 (.leaf 6971594922534277075 6971594922733593401)
  (.leaf 6980602328021440577 6980602328222051084) ) ) (.node 778 (.node 777
  (.leaf 6989609735113485293 6989609735315396716) (.leaf 6998617143820818554 6998617144024037654) ) (.node 779
  (.leaf 7007624554153901784 7007624554358435350) (.leaf 7016631966123250714 7016631966329105560) ) ) ) ) )
  (.node 793 (.node 786 (.node 783 (.node 781 (.leaf 7025639379739435592 7025639379946618560) (.node 782
  (.leaf 7034646795013081400 7034646795221599359) (.leaf 7043654211954868067 7043654212164727912) ) )
  (.node 784 (.leaf 7052661630575530684 7052661630786739337) (.node 785
  (.leaf 7061669050885859719 7061669051098424129) (.leaf 7070676472896701233 7070676473110628376) ) ) )
  (.node 789 (.node 787 (.leaf 7079683896618957098 7079683896834253978) (.node 788
  (.leaf 7088691322063585213 7088691322280258860) (.leaf 7097698749241599722 7097698749459657194) ) )
  (.node 791 (.node 790 (.leaf 7106706178164071233 7106706178383519615)
  (.leaf 7115713608842127036 7115713609062973441) ) (.node 792 (.leaf 7124721041286951323 7124721041509202891)
  (.leaf 7133728475509785408 7133728475733449308) ) ) ) ) (.node 800 (.node 796 (.node 794
  (.leaf 7142735911521927949 7142735911747011376) (.node 795 (.leaf 7151743349334735168 7151743349561245345)
  (.leaf 7160750788959621073 7160750789187565251) ) ) (.node 798 (.node 797
  (.leaf 7169758230408057681 7169758230637443139) (.leaf 7178765673691575240 7178765673922409285) ) (.node 799
  (.leaf 7187773118821762455 7187773119054052422) (.leaf 7196780565810266710 7196780566044019963) ) ) )
  (.node 803 (.node 801 (.leaf 7205788014668794294 7205788014904018224) (.node 802
  (.leaf 7214795465409110627 7214795465645812653) (.leaf 7223802918043040485 7223802918281228055) ) )
  (.node 805 (.node 804 (.leaf 7232810372582468226 7232810372822148817)
  (.leaf 7241817829039338020 7241817829280519136) ) (.node 806 (.leaf 7250825287425654075 7250825287668343249)
  (.leaf 7259832747753480865 7259832747997685659) ) ) ) ) ) ) (.node 834 (.node 820 (.node 813 (.node 810
  (.node 808 (.leaf 7268840210034943360 7268840210280671365) (.node 809
  (.leaf 7277847674282227256 7277847674529486092) (.leaf 7286855140507579206 7286855140756376521) ) )
  (.node 811 (.leaf 7295862608723307048 7295862608973650520) (.node 812
  (.leaf 7304870078941780040 7304870079193677374) (.leaf 7313877551175429089 7313877551428888021) ) ) )
  (.node 816 (.node 814 (.leaf 7322885025436746986 7322885025691775281) (.node 815
  (.leaf 7331892501738288640 7331892501994894091) (.leaf 7340899980092671308 7340899980350861738) ) )
  (.node 818 (.node 817 (.leaf 7349907460512574834 7349907460772358096)
  (.leaf 7358914943010741881 7358914943272125857) ) (.node 819 (.leaf 7367922427599978170 7367922427862970772)
  (.leaf 7376929914293152713 7376929914557761882) ) ) ) ) (.node 827 (.node 823 (.node 821
  (.leaf 7385937403103198053 7385937403369431760) (.node 822 (.leaf 7394944894043110499 7394944894310976745)
  (.leaf 7403952387125950367 7403952387395457182) ) ) (.node 825 (.node 824
  (.leaf 7412959882364842216 7412959882635997660) (.leaf 7421967379772975090 7421967380045787254) ) (.node 826
  (.leaf 7430974879363602756 7430974879638079761) (.leaf 7439982381150043948 7439982381426193944) ) ) )
  (.node 830 (.node 828 (.leaf 7448989885145682604 7448989885423513773) (.node 829
  (.leaf 7457997391363968112 7457997391643488665) (.leaf 7467004899818415550 7467004900099633729) ) )
  (.node 832 (.node 831 (.leaf 7476012410522605931 7476012410805530008)
  (.leaf 7485019923490186445 7485019923774824723) ) (.node 833 (.leaf 7494027438734870705 7494027439021231518)
  (.leaf 7503034956270438993 7503034956558530704) ) ) ) ) ) (.node 847 (.node 840 (.node 837 (.node 835
  (.leaf 7512042476110738503 7512042476400569507) (.node 836 (.leaf 7521049998269683589 7521049998561262313)
  (.leaf 7530057522761256013 7530057523054590914) ) ) (.node 838
  (.leaf 7539065049599505192 7539065049894604757) (.node 839 (.leaf 7548072578798548444 7548072579095421192)
  (.leaf 7557080110372571241 7557080110671225723) ) ) ) (.node 843 (.node 841
  (.leaf 7566087644335827456 7566087644636272253) (.node 842 (.leaf 7575095180702639614 7575095181004883338)
  (.leaf 7584102719487399141 7584102719791450437) ) ) (.node 845 (.node 844
  (.leaf 7593110260704566620 7593110261010434163) (.leaf 7602117804368672038 7602117804676364535) ) (.node 846
  (.leaf 7611125350494315042 7611125350803841233) (.leaf 7620132899096165191 7620132899407533847) ) ) ) )
  (.node 854 (.node 850 (.node 848 (.leaf 7629140450188962212 7629140450502182135) (.node 849
  (.leaf 7638148003787516252 7638148004102596277) (.leaf 7647155559906708136 7647155560223657129) ) )
  (.node 852 (.node 851 (.leaf 7656163118561489621 7656163118880316481)
  (.leaf 7665170679766883653 7665170680087597311) ) (.node 853 (.leaf 7674178243537984626 7674178243860594045)
  (.leaf 7683185809889958638 7683185810214472813) ) ) ) (.node 857 (.node 855
  (.leaf 7692193378838043750 7692193379164471710) (.node 856 (.leaf 7701200950397550247 7701200950725901052)
  (.leaf 7710208524583860896 7710208524914143638) ) ) (.node 859 (.node 858
  (.leaf 7719216101412431207 7719216101744655012) (.leaf 7728223680898789694 7728223681232963721) ) (.node 860
  (.leaf 7737231263058538138 7737231263394671578) (.leaf 7746238847907351850 7746238848245453926) ) ) ) ) ) )
  ) ) ) ) (.node 1291 (.node 1076 (.node 968 (.node 914 (.node 887 (.node 874 (.node 867 (.node 864 (.node 862
  (.leaf 7755246435460979931 7755246435801059901) (.node 863 (.leaf 7764254025735245540 7764254026077312693)
  (.leaf 7773261618746046155 7773261619090109815) ) ) (.node 865
  (.leaf 7782269214509353841 7782269214855423365) (.node 866 (.leaf 7791276813041215515 7791276813389300292)
  (.leaf 7800284414357753211 7800284414707862664) ) ) ) (.node 870 (.node 868
  (.leaf 7809292018475164349 7809292018827307935) (.node 869 (.leaf 7818299625409722003 7818299625763909212)
  (.leaf 7827307235177775168 7827307235534015524) ) ) (.node 872 (.node 871
  (.leaf 7836314847795749031 7836314848154052091) (.leaf 7845322463280145239 7845322463640520595) ) (.node 873
  (.leaf 7854330081647542171 7854330082009999449) (.leaf 7863337702914595210 7863337703279144069) ) ) ) )
  (.node 880 (.node 877 (.node 875 (.leaf 7872345327098037012 7872345327464687146) (.node 876
  (.leaf 7881352954214677782 7881352954583438918) (.leaf 7890360584281405544 7890360584652287444) ) )
  (.node 878 (.leaf 7899368217315186418 7899368217688198878) (.node 879
  (.leaf 7908375853333064892 7908375853708217742) (.leaf 7917383492352164099 7917383492729467204) ) ) )
  (.node 883 (.node 881 (.leaf 7926391134389686093 7926391134769149353) (.node 882
  (.leaf 7935398779462912124 7935398779844545473) (.leaf 7944406427589202917 7944406427973016325) ) )
  (.node 885 (.node 884 (.leaf 7953414078785998950 7953414079172002420)
  (.leaf 7962421733070820732 7962421733459024303) ) (.node 886 (.leaf 7971429390461269082 7971429390851682829)
  (.leaf 7980437050975025411 7980437051367659442) ) ) ) ) ) (.node 900 (.node 893 (.node 890 (.node 888
  (.leaf 7989444714629852001 7989444715024716460) (.node 889 (.leaf 7998452381443592287 7998452381840697353)
  (.leaf 8007460051434171139 8007460051833527027) ) ) (.node 891
  (.leaf 8016467724619595145 8016467725021212106) (.node 892 (.leaf 8025475401017952895 8025475401421841215)
  (.leaf 8034483080647415266 8034483081053585265) ) ) ) (.node 896 (.node 894
  (.leaf 8043490763526235703 8043490763934697739) (.node 895 (.leaf 8052498449672750511 8052498450083514976)
  (.leaf 8061506139105379135 8061506139518456458) ) ) (.node 898 (.node 897
  (.leaf 8070513831842624451 8070513832258025097) (.leaf 8079521527903073053 8079521528320807522) ) (.node 899
  (.leaf 8088529227305395540 8088529227725474370) (.leaf 8097536930068346808 8097536930490780572) ) ) ) )
  (.node 907 (.node 903 (.node 901 (.leaf 8106544636210766337 8106544636635565644) (.node 902
  (.leaf 8115552345751578482 8115552346178753979) (.leaf 8124560058709792767 8124560059139355135) ) )
  (.node 905 (.node 904 (.leaf 8133567775104504173 8133567775536464132)
  (.leaf 8142575494954893434 8142575495389261739) ) (.node 906 (.leaf 8151583218280227329 8151583218717014772)
  (.leaf 8160590945099858975 8160590945539076385) ) ) ) (.node 910 (.node 908
  (.leaf 8169598675433228124 8169598675874886368) (.node 909 (.leaf 8178606409299861457 8178606409743971438)
  (.leaf 8187614146719372881 8187614147165945539) ) ) (.node 912 (.node 911
  (.leaf 8196621887711463826 8196621888160510139) (.leaf 8205629632295923543 8205629632747454526) ) (.node 913
  (.leaf 8214637380492629401 8214637380946656106) (.leaf 8223645132321547187 8223645132778080703) ) ) ) ) ) )
  (.node 941 (.node 927 (.node 920 (.node 917 (.node 915 (.leaf 8232652887802731406 8232652888261782861)
  (.node 916 (.leaf 8241660646956325582 8241660647417906141) (.leaf 8250668409802562558 8250668410266683424) )
  ) (.node 918 (.leaf 8259676176361764800 8259676176828437214) (.node 919
  (.leaf 8268683946654344698 8268683947123579938) (.leaf 8277691720700804869 8277691721172614252) ) ) )
  (.node 923 (.node 921 (.leaf 8286699498521738464 8286699498996133344) (.node 922
  (.leaf 8295707280137829470 8295707280614821240) (.leaf 8304715065569853017 8304715066049453108) ) )
  (.node 925 (.node 924 (.leaf 8313722854838675684 8313722855320895566)
  (.leaf 8322730647965255808 8322730648450106989) ) (.node 926 (.leaf 8331738444970643789 8331738445458137815)
  (.leaf 8340746245875982400 8340746246366130856) ) ) ) ) (.node 934 (.node 930 (.node 928
  (.leaf 8349754050702507096 8349754051195321607) (.node 929 (.leaf 8358761859471546325 8358761859967038554)
  (.leaf 8367769672204521838 8367769672702703487) ) ) (.node 932 (.node 931
  (.leaf 8376777488922949001 8376777489423831810) (.leaf 8385785309648437107 8385785310152032856) ) (.node 933
  (.leaf 8394793134402689688 8394793134909010197) (.leaf 8403800963207504832 8403800963716561959) ) ) )
  (.node 937 (.node 935 (.leaf 8412808796084775494 8412808796596581137) (.node 936
  (.leaf 8421816633056489813 8421816633571055909) (.leaf 8430824474144731428 8430824474662069954) ) )
  (.node 939 (.node 938 (.leaf 8439832319371679795 8439832319891802768)
  (.leaf 8448840168759610503 8448840169282529980) ) (.node 940 (.leaf 8457848022330895595 8457848022856623672)
  (.leaf 8466855880108003885 8466855880636552698) ) ) ) ) ) (.node 954 (.node 947 (.node 944 (.node 942
  (.leaf 8475863742113501278 8475863742644883004) (.node 943 (.leaf 8484871608370051091 8484871608904277947)
  (.leaf 8493879478900414375 8493879479437498617) ) ) (.node 945
  (.leaf 8502887353727450235 8502887354267404161) (.node 946 (.leaf 8511895232874116155 8511895233416952103)
  (.leaf 8520903116363468321 8520903116909198669) ) ) ) (.node 950 (.node 948
  (.leaf 8529911004218661946 8529911004767299113) (.node 949 (.leaf 8538918896462951592 8538918897014508038)
  (.leaf 8547926793119691500 8547926793674179725) ) ) (.node 952 (.node 951
  (.leaf 8556934694212335914 8556934694769768460) (.leaf 8565942599764439411 8565942600324828859) ) (.node 953
  (.leaf 8574950509799657225 8574950510363016199) (.leaf 8583958424341745580 8583958424908086745) ) ) ) )
  (.node 961 (.node 957 (.node 955 (.leaf 8592966343414562018 8592966343983898081) (.node 956
  (.leaf 8601974267042065731 8601974267614409438) (.leaf 8610982195248317889 8610982195823682030) ) )
  (.node 959 (.node 958 (.leaf 8619990128057481975 8619990128635879381)
  (.leaf 8628998065493824118 8628998066075267661) ) (.node 960 (.leaf 8638006007581713424 8638006008166216018)
  (.leaf 8647013954345622314 8647013954933196915) ) ) ) (.node 964 (.node 962
  (.leaf 8656021905810126856 8656021906400786462) (.node 963 (.leaf 8665029861999907102 8665029862593664753)
  (.leaf 8674037822939747426 8674037823536616205) ) ) (.node 966 (.node 965
  (.leaf 8683045788654536861 8683045789254529892) (.leaf 8692053759169269435 8692053759772399885) ) (.node 967
  (.leaf 8701061734509044514 8701061735115325592) (.leaf 8710069714699067139 8710069715308512097) ) ) ) ) ) )
  ) (.node 1022 (.node 995 (.node 981 (.node 974 (.node 971 (.node 969
  (.leaf 8719077699764648367 8719077700377270501) (.node 970 (.leaf 8728085689731205615 8728085690347018262)
  (.leaf 8737093684624263000 8737093685243279540) ) ) (.node 972
  (.leaf 8746101684469451681 8746101685091685538) (.node 973 (.leaf 8755109689292510206 8755109689917974847)
  (.leaf 8764117699119284855 8764117699747993789) ) ) ) (.node 977 (.node 975
  (.leaf 8773125713975729985 8773125714607696765) (.node 976 (.leaf 8782133733887908378 8782133734523146600)
  (.leaf 8791141758881991586 8791141759520514890) ) ) (.node 979 (.node 978
  (.leaf 8800149788984260280 8800149789626082350) (.leaf 8809157824221104599 8809157824866239162) ) (.node 980
  (.leaf 8818165864619024499 8818165865267485325) (.leaf 8827173910204630103 8827173910856431007) ) ) ) )
  (.node 988 (.node 984 (.node 982 (.leaf 8836181961004642053 8836181961659796894) (.node 983
  (.leaf 8845190017045891861 8845190017704414542) (.leaf 8854198078355322263 8854198079017226731) ) )
  (.node 986 (.node 985 (.leaf 8863206144959987571 8863206145625287817)
  (.leaf 8872214216887054028 8872214217555764089) ) (.node 987 (.leaf 8881222294163800165 8881222294835934120)
  (.leaf 8890230376817617153 8890230377493189128) ) ) ) (.node 991 (.node 989
  (.leaf 8899238464876009164 8899238465555033328) (.node 990 (.leaf 8908246558366593725 8908246559049084293)
  (.leaf 8917254657317102080 8917254658003073311) ) ) (.node 993 (.node 992
  (.leaf 8926262761755379547 8926262762444845745) (.leaf 8935270871709385878 8935270872402361393) ) (.node 994
  (.leaf 8944278987207195622 8944278987903694848) (.leaf 8953287108276998484 8953287108977035861) ) ) ) ) )
  (.node 1008 (.node 1001 (.node 998 (.node 996 (.leaf 8962295234947099690 8962295235650689703) (.node 997
  (.leaf 8971303367245920348 8971303367953077529) (.leaf 8980311505201997815 8980311505912736741) ) )
  (.node 999 (.leaf 8989319648843986061 8989319649558321353) (.node 1000
  (.leaf 8998327798200656033 8998327798918602360) (.leaf 9007335953300896025 9007335954022468101) ) ) )
  (.node 1004 (.node 1002 (.leaf 9016344114173712044 9016344114898924629) (.node 1003
  (.leaf 9025352280848228178 9025352281577096078) (.leaf 9034360453353686965 9034360454086225033) ) )
  (.node 1006 (.node 1005 (.leaf 9043368631719449766 9043368632455672901)
  (.leaf 9052376815974997132 9052376816714920279) ) (.node 1007
  (.leaf 9061385006149929178 9061385006893567330) (.leaf 9070393202273965957 9070393203021334152) ) ) ) )
  (.node 1015 (.node 1011 (.node 1009 (.leaf 9079401404376947830 9079401405128061154) (.node 1010
  (.leaf 9088409612488835843 9088409613243709428) (.leaf 9097417826639712101 9097417827398361126) ) )
  (.node 1013 (.node 1012 (.leaf 9106426046859780145 9106426047622219837)
  (.leaf 9115434273179365328 9115434273945610961) ) (.node 1014
  (.leaf 9124442505628915193 9124442506398982089) (.leaf 9133450744238999853 9133450745012903380) ) ) )
  (.node 1018 (.node 1016 (.leaf 9142458989040312369 9142458989818067942) (.node 1017
  (.leaf 9151467240063669130 9151467240845292213) (.leaf 9160475497340010234 9160475498125516339) ) )
  (.node 1020 (.node 1019 (.leaf 9169483760900399873 9169483761689804559)
  (.leaf 9178492030776026713 9178492031569345588) ) (.node 1021
  (.leaf 9187500306998204278 9187500307795452997) (.leaf 9196508589598371337 9196508590399565603) ) ) ) ) ) )
  (.node 1049 (.node 1035 (.node 1028 (.node 1025 (.node 1023 (.leaf 9205516878608092286 9205516879413247852)
  (.node 1024 (.leaf 9214525174059057538 9214525174868190204) (.leaf 9223533475983083907 9223533476796209522)
  ) ) (.node 1026 (.leaf 9232541784412114999 9232541785229249460) (.node 1027
  (.leaf 9241550099378221599 9241550100199380853) (.leaf 9250558420913602063 9250558421738802104) ) ) )
  (.node 1031 (.node 1029 (.leaf 9259566749050582706 9259566749879839578) (.node 1030
  (.leaf 9268575083821618195 9268575084654947992) (.leaf 9277583425259291943 9277583426096710807) ) )
  (.node 1033 (.node 1032 (.leaf 9286591773396316501 9286591774237840623)
  (.leaf 9295600128265533951 9295600129111179573) ) (.node 1034
  (.leaf 9304608489899916305 9304608490749699716) (.leaf 9313616858332565896 9313616859186503437) ) ) ) )
  (.node 1042 (.node 1038 (.node 1036 (.leaf 9322625233596715780 9322625234454823841) (.node 1037
  (.leaf 9331633615725730131 9331633616588025152) (.leaf 9340642004753104640 9340642005619603110) ) )
  (.node 1040 (.node 1039 (.leaf 9349650400712466916 9349650401583185374)
  (.leaf 9358658803637576884 9358658804512531920) ) (.node 1041
  (.leaf 9367667213562327189 9367667214441535444) (.leaf 9376675630520743597 9376675631404221762) ) ) )
  (.node 1045 (.node 1043 (.leaf 9385684054546985400 9385684055434750215) (.node 1044
  (.leaf 9394692485675345817 9394692486567414074) (.leaf 9403700923940252402 9403700924836640944) ) )
  (.node 1047 (.node 1046 (.leaf 9412709369376267449 9412709370276993168)
  (.leaf 9421717822018088397 9421717822923168239) ) (.node 1048
  (.leaf 9430726281900548242 9430726282809999201) (.leaf 9439734749058615941 9439734749972455065) ) ) ) ) )
  (.node 1062 (.node 1055 (.node 1052 (.node 1050 (.leaf 9448743223527396826 9448743224445641212) (.node 1051
  (.leaf 9457751705342133010 9457751706264799807) (.leaf 9466760194538203802 9466760195465310211) ) )
  (.node 1053 (.leaf 9475768691151126118 9475768692082689392) (.node 1054
  (.leaf 9484777195216554894 9484777196152592337) (.leaf 9493785706770283501 9493785707710812469) ) ) )
  (.node 1058 (.node 1056 (.leaf 9502794225848244159 9502794226793282060) (.node 1057
  (.leaf 9511802752486508354 9511802753436072649) (.leaf 9520811286721287255 9520811287675395457) ) )
  (.node 1060 (.node 1059 (.leaf 9529819828588932132 9529819829547601805)
  (.leaf 9538828378125934773 9538828379089183534) ) (.node 1061
  (.leaf 9547836935368927905 9547836936336773425) (.leaf 9556845500354685616 9556845501327145618) ) ) ) )
  (.node 1069 (.node 1065 (.node 1063 (.leaf 9565854073120123775 9565854074097216034) (.node 1064
  (.leaf 9574862653702300455 9574862654684042799) (.leaf 9583871242138416355 9583871243124826666) ) )
  (.node 1067 (.node 1066 (.leaf 9592879838465815228 9592879839456911440)
  (.leaf 9601888442721984303 9601888443717784404) ) (.node 1068
  (.leaf 9610897054944554712 9610897055945076743) (.leaf 9619905675171301918 9619905676176563974) ) ) )
  (.node 1072 (.node 1070 (.leaf 9628914303440146143 9628914304450166373) (.node 1071
  (.leaf 9637922939789152798 9637922940803949404) (.leaf 9646931584256532911 9646931585276124149) ) )
  (.node 1074 (.node 1073 (.leaf 9655940236880643559 9655940237905047740)
  (.leaf 9664948897699988301 9664948898729223789) ) (.node 1075
  (.leaf 9673957566753217610 9673957567787302823) (.leaf 9682966244079129306 9682966245118082717) ) ) ) ) ) )
  ) ) (.node 1183 (.node 1129 (.node 1102 (.node 1089 (.node 1082 (.node 1079 (.node 1077
  (.leaf 9691974929716668992 9691974930760509129) (.node 1078 (.leaf 9700983623704930491 9700983624753675935)
  (.leaf 9709992326083156280 9709992327136825668) ) ) (.node 1080
  (.leaf 9719001036890737930 9719001037949349954) (.node 1081 (.leaf 9728009756167216544 9728009757230789950)
  (.leaf 9737018483952283196 9737018485020836785) ) ) ) (.node 1085 (.node 1083
  (.leaf 9746027220285779371 9746027221359332000) (.node 1084 (.leaf 9755035965207697410 9755035966286267991)
  (.leaf 9764044718758180950 9764044719841788450) ) ) (.node 1087 (.node 1086
  (.leaf 9773053480977525366 9773053482066188809) (.leaf 9782062251906178219 9782062252999916684) )
  (.node 1088 (.leaf 9791071031584739700 9791071032683572321) (.leaf 9800079820053963076 9800079821157909043)
  ) ) ) ) (.node 1095 (.node 1092 (.node 1090 (.leaf 9809088617354755138 9809088618463833697) (.node 1091
  (.leaf 9818097423528176648 9818097424642407103) (.leaf 9827106238615442792 9827106239734844502) ) )
  (.node 1093 (.leaf 9836115062657923627 9836115063782516007) (.node 1094
  (.leaf 9845123895697144533 9845123896826947055) (.leaf 9854132737774786667 9854132738909818860) ) ) )
  (.node 1098 (.node 1096 (.leaf 9863141588932687415 9863141590072968864) (.node 1097
  (.leaf 9872150449212840846 9872150450358391193) (.leaf 9881159318657398168 9881159319808237113) ) )
  (.node 1100 (.node 1099 (.leaf 9890168197308668186 9890168198464815486)
  (.leaf 9899177085209117756 9899177086370593225) ) (.node 1101
  (.leaf 9908185982401372246 9908185983568195755) (.leaf 9917194888928215995 9917194890100407473) ) ) ) ) )
  (.node 1115 (.node 1108 (.node 1105 (.node 1103 (.leaf 9926203804832592772 9926203806010172205) (.node 1104
  (.leaf 9935212730157606238 9935212731340593670) (.leaf 9944221664946520409 9944221666134935943) ) )
  (.node 1106 (.leaf 9953230609242760119 9953230610436623915) (.node 1107
  (.leaf 9962239563089911485 9962239564289243761) (.leaf 9971248526531722371 9971248527736543404) ) ) )
  (.node 1111 (.node 1109 (.leaf 9980257499612102856 9980257500822432981) (.node 1110
  (.leaf 9989266482375125700 9989266483590985311) (.leaf 9998275474865026813 9998275476086436363) ) )
  (.node 1113 (.node 1112 (.leaf 10007284477126205726 10007284478353185726)
  (.leaf 10016293489203226059 10016293490435797079) ) (.node 1114
  (.leaf 10025302511140815994 10025302512378998663) (.leaf 10034311542983868747 10034311544227683754) ) ) ) )
  (.node 1122 (.node 1118 (.node 1116 (.leaf 10043320584777443043 10043320586026911135) (.node 1117
  (.leaf 10052329636566763588 10052329637821905572) (.leaf 10061338698397221546 10061338699658058290) ) )
  (.node 1120 (.node 1119 (.leaf 10070347770314375018 10070347771580927448)
  (.leaf 10079356852363949515 10079356853636238618) ) (.node 1121
  (.leaf 10088365944591838441 10088365945869885263) (.leaf 10097375047044103571 10097375048327929218) ) ) )
  (.node 1125 (.node 1123 (.leaf 10106384159766975531 10106384161056601170) (.node 1124
  (.leaf 10115393282806854281 10115393284102301139) (.leaf 10124402416210309598 10124402417511598963) ) )
  (.node 1127 (.node 1126 (.leaf 10133411560024081560 10133411561331234780)
  (.leaf 10142420714295081030 10142420715608119514) ) (.node 1128
  (.leaf 10151429879070390144 10151429880389335362) (.leaf 10160439054397262797 10160439055722136279) ) ) ) )
  ) ) (.node 1156 (.node 1142 (.node 1135 (.node 1132 (.node 1130
  (.leaf 10169448240323125129 10169448241653948468) (.node 1131
  (.leaf 10178457436895576019 10178457438232370868) (.leaf 10187466644162387571 10187466645505175645) ) )
  (.node 1133 (.leaf 10196475862171505608 10196475863520308684) (.node 1134
  (.leaf 10205485090971050164 10205485092325890079) (.leaf 10214494330609315975 10214494331970214629) ) ) )
  (.node 1138 (.node 1136 (.leaf 10223503581134772978 10223503582501752333) (.node 1137
  (.leaf 10232512842596066802 10232512843969148882) (.leaf 10241522115042019269 10241522116421226159) ) )
  (.node 1140 (.node 1139 (.leaf 10250531398521628888 10250531399906982737)
  (.leaf 10259540693084071356 10259540694475594375) ) (.node 1141
  (.leaf 10268549998778700058 10268550000176414520) (.leaf 10277559315655046567 10277559317058974809) ) ) ) )
  (.node 1149 (.node 1145 (.node 1143 (.leaf 10286568643762821147 10286568645172985568) (.node 1144
  (.leaf 10295577983151913255 10295577984568336317) (.leaf 10304587333872392047 10304587335295096275) ) )
  (.node 1147 (.node 1146 (.leaf 10313596695974506881 10313596697403514865)
  (.leaf 10322606069508687826 10322606070944022218) ) (.node 1148
  (.leaf 10331615454525546169 10331615455967229684) (.leaf 10340624851075874921 10340624852523930339) ) ) )
  (.node 1152 (.node 1150 (.leaf 10349634259210649330 10349634260665099494) (.node 1151
  (.leaf 10358643678981027390 10358643680441895207) (.leaf 10367653110438350353 10367653111905658795) ) )
  (.node 1154 (.node 1153 (.leaf 10376662553634143244 10376662555107915347)
  (.leaf 10385672008620115372 10385672010100374236) ) (.node 1155
  (.leaf 10394681475448160848 10394681476934929637) (.leaf 10403690954170359099 10403690955663661042) ) ) ) )
  ) (.node 1169 (.node 1162 (.node 1159 (.node 1157 (.leaf 10412700444838975387 10412700446338833779)
  (.node 1158 (.leaf 10421709947506461327 10421709949012899527)
  (.leaf 10430719462225455407 10430719463738496840) ) ) (.node 1160
  (.leaf 10439728989048783510 10439728990568451664) (.node 1161
  (.leaf 10448738528029459432 10448738529555777862) (.leaf 10457748079220685409 10457748080753677736) ) ) )
  (.node 1165 (.node 1163 (.leaf 10466757642675852640 10466757644215542550) (.node 1164
  (.leaf 10475767218448541811 10475767219994953056) (.leaf 10484776806592523623 10484776808145680021) ) )
  (.node 1167 (.node 1166 (.leaf 10493786407161759320 10493786408721684754)
  (.leaf 10502796020210401215 10502796021777119635) ) (.node 1168
  (.leaf 10511805645792793222 10511805647366328645) (.leaf 10520815283963471387 10520815285543847895) ) ) ) )
  (.node 1176 (.node 1172 (.node 1170 (.leaf 10529824934777164418 10529824936364406162) (.node 1171
  (.leaf 10538834598288794222 10538834599882925417) (.leaf 10547844274553476435 10547844276154521365) ) )
  (.node 1174 (.node 1173 (.leaf 10556853963626520961 10556853965234503976)
  (.leaf 10565863665563432507 10565863667178378024) ) (.node 1175
  (.leaf 10574873380419911120 10574873382041843625) (.leaf 10583883108251852728 10583883109880796773) ) ) )
  (.node 1179 (.node 1177 (.leaf 10592892849115349679 10592892850751329885) (.node 1178
  (.leaf 10601902603066691283 10601902604709732337) (.leaf 10610912370162364352 10610912371812491011) ) )
  (.node 1181 (.node 1180 (.leaf 10619922150459053748 10619922152116290835)
  (.leaf 10628931944013642923 10628931945678015330) ) (.node 1182
  (.leaf 10637941750883214468 10637941752554747156) (.leaf 10646951571125050659 10646951572803768658) ) ) ) )
  ) ) ) (.node 1237 (.node 1210 (.node 1196 (.node 1189 (.node 1186 (.node 1184
  (.leaf 10655961404796634007 10655961406482562414) (.node 1185
  (.leaf 10664971251955647803 10664971253648811785) (.leaf 10673981112659976674 10673981114360401466) ) )
  (.node 1187 (.leaf 10682990986967707131 10682990988675418038) (.node 1188
  (.leaf 10692000874937128123 10692000876652150519) (.leaf 10701010776626731592 10701010778349090921) ) ) )
  (.node 1192 (.node 1190 (.leaf 10710020692095213028 10710020693824934803) (.node 1191
  (.leaf 10719030621401472025 10719030623138581828) (.leaf 10728040564604612838 10728040566349136322) ) )
  (.node 1194 (.node 1193 (.leaf 10737050521763944944 10737050523515907831)
  (.leaf 10746060492938983600 10746060494698411683) ) (.node 1195
  (.leaf 10755070478189450405 10755070479956369547) (.leaf 10764080477575273863 10764080479349709998) ) ) ) )
  (.node 1203 (.node 1199 (.node 1197 (.leaf 10773090491156589947 10773090492938569079) (.node 1198
  (.leaf 10782100518993742662 10782100520783290866) (.leaf 10791110561147284612 10791110562944428034) ) )
  (.node 1201 (.node 1200 (.leaf 10800120617677977569 10800120619482742426)
  (.leaf 10809130688646793038 10809130690459205618) ) (.node 1202
  (.leaf 10818140774114912831 10818140775934999493) (.leaf 10827150874143729634 10827150875971516809) ) ) )
  (.node 1206 (.node 1204 (.leaf 10836160988794847581 10836160990630361772) (.node 1205
  (.leaf 10845171118130082827 10845171119973350608) (.leaf 10854181262211464123 10854181264062512141) ) )
  (.node 1208 (.node 1207 (.leaf 10863191421101233392 10863191422960088365)
  (.leaf 10872201594861846304 10872201596728535023) ) (.node 1209
  (.leaf 10881211783555972857 10881211785430522185) (.leaf 10890221987246497954 10890221989128934828) ) ) ) )
  ) (.node 1223 (.node 1216 (.node 1213 (.node 1211 (.leaf 10899232205996521987 10899232207886873415)
  (.node 1212 (.leaf 10908242439869361415 10908242441767654478)
  (.leaf 10917252688928549349 10917252690834811202) ) ) (.node 1214
  (.leaf 10926262953237836138 10926262955152094008) (.node 1215
  (.leaf 10935273232861189952 10935273234783471140) (.leaf 10944283527862797370 10944283529793129251) ) ) )
  (.node 1219 (.node 1217 (.leaf 10953293838307063969 10953293840245473991) (.node 1218
  (.leaf 10962304164258614912 10962304166205130598) (.leaf 10971314505782295539 10971314507736944485) ) )
  (.node 1221 (.node 1220 (.leaf 10980324862943171960 10980324864905981837)
  (.leaf 10989335235806531648 10989335237777530200) ) (.node 1222
  (.leaf 10998345624437884031 10998345626417099077) (.leaf 11007356028902961091 11007356030890420525) ) ) ) )
  (.node 1230 (.node 1226 (.node 1224 (.leaf 11016366449267717959 11016366451263449749) (.node 1225
  (.leaf 11025376885598333513 11025376887602365703) (.leaf 11034387337961210980 11034387339973571688) ) )
  (.node 1228 (.node 1227 (.leaf 11043397806422978533 11043397808443695953)
  (.leaf 11052408291050489897 11052408293079592298) ) (.node 1229
  (.leaf 11061418791910824949 11061418793948340675) (.leaf 11070429309071290324 11070429311117247796) ) ) )
  (.node 1233 (.node 1231 (.leaf 11079439842599420021 11079439844653847736) (.node 1232
  (.leaf 11088450392562976011 11088450394625902541) (.leaf 11097460959029948844 11097460961101402837) ) )
  (.node 1235 (.node 1234 (.leaf 11106471542068558258 11106471544148568440)
  (.leaf 11115482141747253793 11115482143835848966) ) (.node 1236
  (.leaf 11124492758134715402 11124492760231924443) (.leaf 11133503391299854062 11133503393405705927) ) ) ) )
  ) ) (.node 1264 (.node 1250 (.node 1243 (.node 1240 (.node 1238
  (.leaf 11142514041311812393 11142514043426336114) (.node 1239
  (.leaf 11151524708239965272 11151524710363189958) (.leaf 11160535392153920451 11160535394285875289) ) )
  (.node 1241 (.leaf 11169546093123519176 11169546095264233431) (.node 1242
  (.leaf 11178556811218836808 11178556813368339821) (.leaf 11187567546510183441 11187567548668504632) ) ) )
  (.node 1246 (.node 1244 (.leaf 11196578299068104530 11196578301235273396) (.node 1245
  (.leaf 11205589068963381511 11205589071139427628) (.leaf 11214599856267032428 11214599858451985451) ) )
  (.node 1248 (.node 1247 (.leaf 11223610661050312560 11223610663244202221)
  (.leaf 11232621483384715048 11232621485587571160) ) (.node 1249
  (.leaf 11241632323341971527 11241632325553823979) (.leaf 11250643180994052753 11250643183214931515) ) ) ) )
  (.node 1257 (.node 1253 (.node 1251 (.leaf 11259654056413169238 11259654058643104358) (.node 1252
  (.leaf 11268664949671771882 11268664951910793488) (.leaf 11277675860842552608 11277675863090690908) ) )
  (.node 1255 (.node 1254 (.leaf 11286686789998445000 11286686792255730281)
  (.leaf 11295697737212624936 11295697739479087565) ) (.node 1256
  (.leaf 11304708702558511232 11304708704834181656) (.leaf 11313719686109766279 11313719688394675025) ) ) )
  (.node 1260 (.node 1258 (.leaf 11322730687940296685 11322730690234474360) (.node 1259
  (.leaf 11331741708124253918 11331741710427731210) (.leaf 11340752746736034950 11340752749048842628) ) )
  (.node 1262 (.node 1261 (.leaf 11349763803850282904 11349763806172451818)
  (.leaf 11358774879541887700 11358774881873448780) ) (.node 1263
  (.leaf 11367785973885986702 11367785976226970960) (.leaf 11376797086957965369 11376797089308403899) ) ) ) )
  ) (.node 1277 (.node 1270 (.node 1267 (.node 1265 (.leaf 11385808218833457907 11385808221193381884)
  (.node 1266 (.leaf 11394819369588347920 11394819371957788600)
  (.leaf 11403830539298769064 11403830541677757786) ) ) (.node 1268
  (.leaf 11412841728041105703 11412841730429673887) (.node 1269
  (.leaf 11421852935891993565 11421852938290172713) (.leaf 11430864162928320399 11430864165336142097) ) ) )
  (.node 1273 (.node 1271 (.leaf 11439875409227226636 11439875411644722552) (.node 1272
  (.leaf 11448886674866106050 11448886677293307934) (.leaf 11457897959922606418 11457897962359546103) ) )
  (.node 1275 (.node 1274 (.leaf 11466909264474630185 11466909266921339588)
  (.leaf 11475920588600335130 11475920591056846251) ) (.node 1276
  (.leaf 11484931932378135030 11484931934844479952) (.leaf 11493943295886700330 11493943298362911220) ) ) ) )
  (.node 1284 (.node 1280 (.node 1278 (.leaf 11502954679204958810 11502954681691067919) (.node 1279
  (.leaf 11511966082412096257 11511966084908135920) (.leaf 11520977505587557137 11520977508093559773) ) )
  (.node 1282 (.node 1281 (.leaf 11529988948811045269 11529988951327043381)
  (.leaf 11539000412162524497 11539000414688550674) ) (.node 1283
  (.leaf 11548011895722219371 11548011898258306285) (.leaf 11557023399570615819 11557023402116796228) ) ) )
  (.node 1287 (.node 1285 (.leaf 11566034923788461832 11566034926344768578) (.node 1286
  (.leaf 11575046468456768140 11575046471023234150) (.leaf 11584058033656808896 11584058036233467184) ) )
  (.node 1289 (.node 1288 (.leaf 11593069619470122359 11593069622057006024)
  (.leaf 11602081225978511579 11602081228575653806) ) (.node 1290
  (.leaf 11611092853264045085 11611092855871479144) (.leaf 11620104501409057569 11620104504026816817) ) ) ) )
  ) ) ) ) ) (.node 1506 (.node 1398 (.node 1344 (.node 1317 (.node 1304 (.node 1297 (.node 1294 (.node 1292
  (.leaf 11629116170496150579 11629116173124268459) (.node 1293
  (.leaf 11638127860608193207 11638127863246703249) (.leaf 11647139571828322783 11647139574477258603) ) )
  (.node 1295 (.leaf 11656151304239945567 11656151306899340869) (.node 1296
  (.leaf 11665163057926737446 11665163060596626020) (.leaf 11674174832972644629 11674174835653060353) ) ) )
  (.node 1300 (.node 1298 (.leaf 11683186629461884346 11683186632152861184) (.node 1299
  (.leaf 11692198447478945546 11692198450180517551) (.leaf 11701210287108589600 11701210289820790912) ) )
  (.node 1302 (.node 1301 (.leaf 11710222148435851001 11710222151158715849)
  (.leaf 11719234031546038070 11719234034279600771) ) (.node 1303
  (.leaf 11728245936524733662 11728245939269028620) (.leaf 11737257863457795870 11737257866212857578) ) ) ) )
  (.node 1310 (.node 1307 (.node 1305 (.leaf 11746269812431358735 11746269815197221776) (.node 1306
  (.leaf 11755281783531832956 11755281786308532001) (.leaf 11764293776845906602 11764293779633476412) ) )
  (.node 1308 (.leaf 11773305792460545824 11773305795259021248) (.node 1309
  (.leaf 11782317830462995569 11782317833272411546) (.leaf 11791329890940780296 11791329893761171855) ) ) )
  (.node 1313 (.node 1311 (.leaf 11800341973981704695 11800341976813106954) (.node 1312
  (.leaf 11809354079673854404 11809354082516302572) (.leaf 11818366208105596730 11818366210959126106) ) )
  (.node 1315 (.node 1314 (.leaf 11827378359365581372 11827378362230227345)
  (.leaf 11836390533542741142 11836390536418539192) ) (.node 1316
  (.leaf 11845402730726292693 11845402733613278391) (.leaf 11854414951005737244 11854414953903946251) ) ) ) )
  ) (.node 1330 (.node 1323 (.node 1320 (.node 1318 (.leaf 11863427194470861307 11863427197380329377)
  (.node 1319 (.leaf 11872439461211737419 11872439464132500396)
  (.leaf 11881451751318724872 11881451754250818691) ) ) (.node 1321
  (.leaf 11890464064882470444 11890464067825931134) (.node 1322
  (.leaf 11899476401993909136 11899476404948772816) (.leaf 11908488762744264907 11908488765710567789) ) ) )
  (.node 1326 (.node 1324 (.leaf 11917501147225051410 11917501150202829798) (.node 1325
  (.leaf 11926513555528072732 11926513558517363023) (.leaf 11935525987745424135 11935525990746262819) ) )
  (.node 1328 (.node 1327 (.leaf 11944538443969492796 11944538446981916455)
  (.leaf 11953550924292958553 11953550927317003863) ) (.node 1329
  (.leaf 11962563428808794648 11962563431844498378) (.leaf 11971575957610268475 11971575960657667487) ) ) ) )
  (.node 1337 (.node 1333 (.node 1331 (.leaf 11980588510790942329 11980588513850073579) (.node 1332
  (.leaf 11989601088444674153 11989601091515574691) (.leaf 11998613690665618292 11998613693748325262) ) )
  (.node 1335 (.node 1334 (.leaf 12007626317548226245 12007626320642776886)
  (.leaf 12016638969187247421 12016638972293679066) ) (.node 1336
  (.leaf 12025651645677729893 12025651648796079970) (.leaf 12034664347115021157 12034664350245327189) ) ) )
  (.node 1340 (.node 1338 (.leaf 12043677073594768892 12043677076737068497) (.node 1339
  (.leaf 12052689825212921720 12052689828367252611) (.leaf 12061702602065729969 12061702605232129955) ) )
  (.node 1342 (.node 1341 (.leaf 12070715404249746437 12070715407428253422)
  (.leaf 12079728231861827158 12079728235052479143) ) (.node 1343
  (.leaf 12088741084999132170 12088741088201967251) (.leaf 12097753963759126282 12097753966974182653) ) ) ) )
  ) ) (.node 1371 (.node 1357 (.node 1350 (.node 1347 (.node 1345
  (.leaf 12106766868239579849 12106766871466895798) (.node 1346
  (.leaf 12115779798538569539 12115779801778183452) (.leaf 12124792754754479110 12124792758006429471) ) )
  (.node 1348 (.leaf 12133805736986000186 12133805740250325575) (.node 1349
  (.leaf 12142818745332133032 12142818748608872127) (.leaf 12151831779892187336 12151831783181378912) ) ) )
  (.node 1353 (.node 1351 (.leaf 12160844840765782986 12160844844067465916) (.node 1352
  (.leaf 12169857928052850855 12169857931367064110) (.leaf 12178871041853633583 12178871045180416232) ) )
  (.node 1355 (.node 1354 (.leaf 12187884182268686363 12187884185608077574)
  (.leaf 12196897349398877729 12196897352750916767) ) (.node 1356
  (.leaf 12205910543345390343 12205910546710116573) (.leaf 12214923764209721787 12214923767587174673) ) ) ) )
  (.node 1364 (.node 1360 (.node 1358 (.leaf 12223937012093685354 12223937015483904459) (.node 1359
  (.leaf 12232950287099410843 12232950290502435830) (.leaf 12241963589329345353 12241963592745215985) ) )
  (.node 1362 (.node 1361 (.leaf 12250976918886254082 12250976922315010221)
  (.leaf 12259990275873221125 12259990279314902732) ) (.node 1363
  (.leaf 12269003660393650273 12269003663848297411) (.leaf 12278017072551265816 12278017076018918648) ) ) )
  (.node 1367 (.node 1365 (.leaf 12287030512450113350 12287030515930812139) (.node 1366
  (.leaf 12296043980194560577 12296043983688345688) (.leaf 12305057475889298117 12305057479396210016) ) )
  (.node 1369 (.node 1368 (.leaf 12314070999639340315 12314071003159419569)
  (.leaf 12323084551550026052 12323084555083313330) ) (.node 1370
  (.leaf 12332098131727019558 12332098135273555629) (.leaf 12341111740276311224 12341111743836136961) ) ) ) )
  ) (.node 1384 (.node 1377 (.node 1374 (.node 1372 (.leaf 12350125377304218420 12350125380877374797)
  (.node 1373 (.leaf 12359139042917386313 12359139046503914407)
  (.leaf 12368152737222788684 12368152740822729674) ) ) (.node 1375
  (.leaf 12377166460327728750 12377166463941123920) (.node 1376
  (.leaf 12386180212339839989 12386180215966730724) (.leaf 12395193993367086962 12395193997007514750) ) ) )
  (.node 1380 (.node 1378 (.leaf 12404207803517766139 12404207807171772572) (.node 1379
  (.leaf 12413221642900506728 12413221646568133503) (.leaf 12422235511624271506 12422235515305560422) ) )
  (.node 1382 (.node 1381 (.leaf 12431249409798357648 12431249413493350609)
  (.leaf 12440263337532397561 12440263341241136576) ) (.node 1383
  (.leaf 12449277294936359721 12449277298658886903) (.leaf 12458291282120549507 12458291285856907074) ) ) ) )
  (.node 1391 (.node 1387 (.node 1385 (.leaf 12467305299195610041 12467305302945840316) (.node 1386
  (.leaf 12476319346272523029 12476319350036668440) (.leaf 12485333423462609602 12485333427240712683) ) )
  (.node 1389 (.node 1388 (.leaf 12494347530877531160 12494347534669634550)
  (.leaf 12503361668629290218 12503361672435436662) ) (.node 1390
  (.leaf 12512375836830231253 12512375840650463602) (.leaf 12521390035593041554 12521390039427402766) ) ) )
  (.node 1394 (.node 1392 (.leaf 12530404265030752072 12530404268879285212) (.node 1393
  (.leaf 12539418525256738275 12539418529119486513) (.leaf 12548432816384720999 12548432820261727615) ) )
  (.node 1396 (.node 1395 (.leaf 12557447138528767309 12557447142420075688)
  (.leaf 12566461491803291354 12566461495708944989) ) (.node 1397
  (.leaf 12575475876323055229 12575475880243097721) (.leaf 12584490292203169834 12584490296137644892) ) ) ) )
  ) ) ) (.node 1452 (.node 1425 (.node 1411 (.node 1404 (.node 1401 (.node 1399
  (.leaf 12593504739559095741 12593504743508047182) (.node 1400
  (.leaf 12602519218506644059 12602519222470115809) (.leaf 12611533729161977300 12611533733140013393) ) )
  (.node 1402 (.leaf 12620548271641610249 12620548275634254828) (.node 1403
  (.leaf 12629562846062410836 12629562850069708152) (.leaf 12638577452541601007 12638577456563595422) ) ) )
  (.node 1407 (.node 1405 (.leaf 12647592091196757600 12647592095233493585) (.node 1406
  (.leaf 12656606762145813222 12656606766197335358) (.leaf 12665621465507057127 12665621469573410105) ) )
  (.node 1409 (.node 1408 (.leaf 12674636201399136097 12674636205480364718)
  (.leaf 12683650969941055322 12683650974037204497) ) (.node 1410
  (.leaf 12692665771252179286 12692665775363294038) (.leaf 12701680605452232654 12701680609578358117) ) ) ) )
  (.node 1418 (.node 1414 (.node 1412 (.leaf 12710695472661301158 12710695476802482576) (.node 1413
  (.leaf 12719710372999832486 12719710377156115216) (.leaf 12728725306588637177 12728725310760066686) ) )
  (.node 1416 (.node 1415 (.leaf 12737740273548889511 12737740277735511378)
  (.leaf 12746755274002128405 12746755278203988323) ) (.node 1417
  (.leaf 12755770308070258313 12755770312287402086) (.leaf 12764785375875550123 12764785380108023668) ) ) )
  (.node 1421 (.node 1419 (.leaf 12773800477540642057 12773800481788491404) (.node 1420
  (.leaf 12782815613188540577 12782815617451811868) (.leaf 12791830782942621287 12791830787221360779) ) )
  (.node 1423 (.node 1422 (.leaf 12800845986926629843 12800845991220883905)
  (.leaf 12809861225264682858 12809861229574497975) ) (.node 1424
  (.leaf 12818876498081268817 12818876502406691586) (.leaf 12827891805501248985 12827891809842326119) ) ) ) )
  ) (.node 1438 (.node 1431 (.node 1428 (.node 1426 (.leaf 12836907147649858326 12836907152006636651)
  (.node 1427 (.leaf 12845922524652706417 12845922529025232875)
  (.leaf 12854937936635778367 12854937941024100014) ) ) (.node 1429
  (.leaf 12863953383725435737 12863953388129599745) (.node 1430
  (.leaf 12872968866048417463 12872968870468471120) (.leaf 12881984383731840781 12881984388167831489) ) ) )
  (.node 1434 (.node 1432 (.leaf 12890999936903202151 12890999941355177430) (.node 1433
  (.leaf 12900015525690378189 12900015530158385674) (.leaf 12909031150221626593 12909031154705714036) ) )
  (.node 1436 (.node 1435 (.leaf 12918046810625587077 12918046815125802347)
  (.leaf 12927062507031282308 12927062511547673390) ) (.node 1437
  (.leaf 12936078239568118837 12936078244100733835) (.leaf 12945094008365888041 12945094012914775176) ) ) ) )
  (.node 1445 (.node 1441 (.node 1439 (.leaf 12954109813554767063 12954109818119974673) (.node 1440
  (.leaf 12963125655265319751 12963125659846896293) (.leaf 12972141533628497607 12972141538226491655) ) )
  (.node 1443 (.node 1442 (.leaf 12981157448775640728 12981157453390100975)
  (.leaf 12990173400838478759 12990173405469454017) ) (.node 1444
  (.leaf 12999189389949131840 12999189394596671040) (.leaf 13008205416240111559 13008205420904263752) ) ) )
  (.node 1448 (.node 1446 (.leaf 13017221479844321908 13017221484525136263) (.node 1447
  (.leaf 13026237580895060236 13026237585592586043) (.leaf 13035253719526018211 13035253724240304879) ) )
  (.node 1450 (.node 1449 (.leaf 13044269895871282777 13044269900602379836)
  (.leaf 13053286110065337119 13053286114813294220) ) (.node 1451
  (.leaf 13062302362243061627 13062302367007928541) (.leaf 13071318652539734861 13071318657321561481) ) ) ) )
  ) ) (.node 1479 (.node 1465 (.node 1458 (.node 1455 (.node 1453
  (.leaf 13080334981091034522 13080334985889870862) (.node 1454
  (.leaf 13089351348033038420 13089351352848934615) (.leaf 13098367753502225449 13098367758335231756) ) )
  (.node 1456 (.leaf 13107384197635476560 13107384202485643359) (.node 1457
  (.leaf 13116400680570075740 13116400685437453532) (.leaf 13125417202443710989 13125417207328350399) ) ) )
  (.node 1461 (.node 1459 (.leaf 13134433763394475302 13134433768296427077) (.node 1460
  (.leaf 13143450363560867651 13143450368480182662) (.leaf 13152467003081793973 13152467008018523213) ) )
  (.node 1463 (.node 1462 (.leaf 13161483682096568155 13161483687050762741)
  (.leaf 13170500400744913023 13170500405716624197) ) (.node 1464
  (.leaf 13179517159166961335 13179517164156240463) (.leaf 13188533957503256775 13188533962510155347) ) ) ) )
  (.node 1472 (.node 1468 (.node 1466 (.leaf 13197550795894754947 13197550800919324578) (.node 1467
  (.leaf 13206567674482824375 13206567679525116805) (.leaf 13215584593409247502 13215584598469314596) ) )
  (.node 1470 (.node 1469 (.leaf 13224601552816221692 13224601557894115440)
  (.leaf 13233618552846360234 13233618557942132753) ) (.node 1471
  (.leaf 13242635593642693350 13242635598756396882) (.leaf 13251652675348669202 13251652680480356117) ) ) )
  (.node 1475 (.node 1473 (.leaf 13260669798108154905 13260669803257877698) (.node 1474
  (.leaf 13269686962065437537 13269686967233248830) (.leaf 13278704167365225156 13278704172551177699) ) )
  (.node 1477 (.node 1476 (.leaf 13287721414152647818 13287721419356794488)
  (.leaf 13296738702573258594 13296738707795652395) ) (.node 1478
  (.leaf 13305756032773034593 13305756038013728659) (.leaf 13314773404898377987 13314773410157425579) ) ) ) )
  ) (.node 1492 (.node 1485 (.node 1482 (.node 1480 (.leaf 13323790819096117036 13323790824373571543)
  (.node 1481 (.leaf 13332808275513507115 13332808280809422055)
  (.leaf 13341825774298231747 13341825779612660767) ) ) (.node 1483
  (.leaf 13350843315598403633 13350843320931400510) (.node 1484
  (.leaf 13359860899562565688 13359860904914184329) (.leaf 13368878526339692079 13368878531709986520) ) ) )
  (.node 1488 (.node 1486 (.leaf 13377896196079189264 13377896201468213671) (.node 1487
  (.leaf 13386913908930897031 13386913914338705702) (.leaf 13395931665045089546 13395931670471736908) ) )
  (.node 1490 (.node 1489 (.leaf 13404949464572476394 13404949470018017006)
  (.leaf 13413967307664203632 13413967313128692184) ) (.node 1491
  (.leaf 13422985194471854837 13422985199955346151) (.leaf 13432003125147452159 13432003130650001188) ) ) ) )
  (.node 1499 (.node 1495 (.node 1493 (.leaf 13441021099843457375 13441021105365119205) (.node 1494
  (.leaf 13450039118712772949 13450039124253602798) (.leaf 13459057181908743089 13459057187468796307) ) )
  (.node 1497 (.node 1496 (.leaf 13468075289585154810 13468075295164486881)
  (.leaf 13477093441896238997 13477093447494905538) ) (.node 1498
  (.leaf 13486111638996671472 13486111644614728235) (.leaf 13495129881041574064 13495129886679076933) ) ) )
  (.node 1502 (.node 1500 (.leaf 13504148168186515678 13504148173843520672) (.node 1501
  (.leaf 13513166500587513369 13513166506264076640) (.leaf 13522184878401033417 13522184884097211253) ) )
  (.node 1504 (.node 1503 (.leaf 13531203301783992405 13531203307499841230)
  (.leaf 13540221770893758301 13540221776629334672) ) (.node 1505
  (.leaf 13549240285888151537 13549240291643512149) (.leaf 13558258846925446098 13558258852700647780) ) ) ) )
  ) ) ) ) (.node 1614 (.node 1560 (.node 1533 (.node 1519 (.node 1512 (.node 1509 (.node 1507
  (.leaf 13567277454164370605 13567277459959470323) (.node 1508
  (.leaf 13576296107764109407 13576296113579164264) (.leaf 13585314807884303674 13585314813719370908) ) )
  (.node 1510 (.leaf 13594333554685052487 13594333560540189475) (.node 1511
  (.leaf 13603352348326913938 13603352354202178194) (.leaf 13612371188970906229 13612371194866355403) ) ) )
  (.node 1515 (.node 1513 (.leaf 13621390076778508770 13621390082694200652) (.node 1514
  (.leaf 13630409011911663288 13630409017847655805) (.leaf 13639427994532774927 13639428000489126145) ) )
  (.node 1517 (.node 1516 (.leaf 13648447024804713361 13648447030781481485)
  (.leaf 13657466102890813902 13657466108888057276) ) (.node 1518
  (.leaf 13666485228954878615 13666485234972655723) (.leaf 13675504403161177434 13675504409199546899) ) ) ) )
  (.node 1526 (.node 1522 (.node 1520 (.leaf 13684523625674449277 13684523631733469862) (.node 1521
  (.leaf 13693542896659903168 13693542902739633777) (.leaf 13702562216283219363 13702562222383719040) ) )
  (.node 1524 (.node 1523 (.leaf 13711581584710550469 13711581590831878400)
  (.leaf 13720601002108522578 13720601008250738089) ) (.node 1525
  (.leaf 13729620468644236392 13729620474807398951) (.leaf 13738639984485268359 13738639990669437576) ) ) )
  (.node 1529 (.node 1527 (.leaf 13747659549799671806 13747659556004907433) (.node 1528
  (.leaf 13756679164755978077 13756679170982340009) (.leaf 13765698829523197674 13765698835770745948) ) )
  (.node 1531 (.node 1530 (.leaf 13774718544270821398 13774718550539616195)
  (.leaf 13783738309168821495 13783738315458923138) ) (.node 1532
  (.leaf 13792758124387652801 13792758130699121758) (.leaf 13801777990098253894 13801777996431150777) ) ) ) )
  ) (.node 1546 (.node 1539 (.node 1536 (.node 1534 (.leaf 13810797906472048247 13810797912826433812)
  (.node 1535 (.leaf 13819817873680945380 13819817880056880528)
  (.leaf 13828837891897342019 13828837898294887795) ) ) (.node 1537
  (.leaf 13837857961294123256 13837857967713340851) (.node 1538
  (.leaf 13846878082044663710 13846878088485614461) (.leaf 13855898254322828694 13855898260785574083) ) ) )
  (.node 1542 (.node 1540 (.leaf 13864918478302975379 13864918484787577036) (.node 1541
  (.leaf 13873938754159953968 13873938760666473667) (.leaf 13882959082069108864 13882959088597608528) ) )
  (.node 1544 (.node 1543 (.leaf 13891979462206279849 13891979468756821547)
  (.leaf 13900999894747803259 13900999901320449207) ) (.node 1545
  (.leaf 13910020379870513164 13910020386465325727) (.leaf 13919040917751742551 13919040924368784242) ) ) ) )
  (.node 1553 (.node 1549 (.node 1547 (.leaf 13928061508569324511 13928061515208657991) (.node 1548
  (.leaf 13937082152501593423 13937082159163281503) (.leaf 13946102849727386149 13946102856411491787) ) )
  (.node 1551 (.node 1550 (.leaf 13955123600426043222 13955123607132629527)
  (.leaf 13964144404777410044 13964144411506540275) ) (.node 1552
  (.leaf 13973165262961838085 13973165269713575650) (.leaf 13982186175160186082 13982186181934594540) ) ) )
  (.node 1556 (.node 1554 (.leaf 13991207141553821243 13991207148350964304) (.node 1555
  (.leaf 14000228162324620453 14000228169144561977) (.leaf 14009249237654971481 14009249244497775480) ) )
  (.node 1558 (.node 1557 (.leaf 14018270367727774193 14018270374593504831)
  (.leaf 14027291552726441766 14027291559615163358) ) (.node 1559
  (.leaf 14036312792834901903 14036312799746678917) (.leaf 14045334088237598052 14045334095172495109) ) ) ) )
  ) ) (.node 1587 (.node 1573 (.node 1566 (.node 1563 (.node 1561
  (.leaf 14054355439119490629 14054355446077572503) (.node 1562
  (.leaf 14063376845666058242 14063376852647389860) (.leaf 14072398308063298917 14072398315067945361) ) )
  (.node 1564 (.leaf 14081419826497731329 14081419833525757834) (.node 1565
  (.leaf 14090441401156396035 14090441408207867990) (.leaf 14099463032226856706 14099463039301839655) ) ) )
  (.node 1569 (.node 1567 (.leaf 14108484719897201368 14108484726995761010) (.node 1568
  (.leaf 14117506464356043641 14117506471478245831) (.leaf 14126528265792523982 14126528272938434731) ) )
  (.node 1571 (.node 1570 (.leaf 14135550124396310932 14135550131565996406)
  (.leaf 14144572040357602363 14144572047551128885) ) (.node 1572
  (.leaf 14153594013867126732 14153594021084560781) (.leaf 14162616045116144331 14162616052357552545) ) ) ) )
  (.node 1580 (.node 1576 (.node 1574 (.leaf 14171638134296448548 14171638141561897721) (.node 1575
  (.leaf 14180660281600367124 14180660288889924207) (.leaf 14189682487220763415 14189682494534495519) ) )
  (.node 1578 (.node 1577 (.leaf 14198704751351037659 14198704758689012053)
  (.leaf 14207727074185128243 14207727081547412354) ) (.node 1579
  (.leaf 14216749455917512973 14216749463304174387) (.leaf 14225771896743210347 14225771904154316810) ) ) )
  (.node 1583 (.node 1581 (.leaf 14234794396857780833 14234794404293400251) (.node 1582
  (.leaf 14243816956457328146 14243816963917528586) (.leaf 14252839575738500532 14252839583223350220) ) )
  (.node 1585 (.node 1584 (.leaf 14261862254898492049 14261862262408059373)
  (.leaf 14270884994135043858 14270885001669397367) ) (.node 1586
  (.leaf 14279907793646445511 14279907801205653915) (.leaf 14288930653631536244 14288930661215668416) ) ) ) )
  ) (.node 1600 (.node 1593 (.node 1590 (.node 1588 (.leaf 14297953574289706275 14297953581898831250)
  (.node 1589 (.leaf 14306976555820898100 14306976563455085076)
  (.leaf 14315999598425607796 14315999606084926133) ) ) (.node 1591
  (.leaf 14325022702304886325 14325022709989405547) (.node 1592
  (.leaf 14334045867660340841 14334045875370130636) (.leaf 14343069094694136000 14343069102429266220) ) ) )
  (.node 1596 (.node 1594 (.leaf 14352092383608995275 14352092391369535936) (.node 1595
  (.leaf 14361115734608202268 14361115742394223551) (.leaf 14370139147895602031 14370139155707174283) ) )
  (.node 1598 (.node 1597 (.leaf 14379162623675602389 14379162631512796122)
  (.leaf 14388186162153175262 14388186170016061154) ) (.node 1599
  (.leaf 14397209763533857994 14397209771422506889) (.leaf 14406233428023754682 14406233435938237591) ) ) ) )
  (.node 1607 (.node 1603 (.node 1601 (.leaf 14415257155829537511 14415257163769925612) (.node 1602
  (.leaf 14424280947158448089 14424280955124812727) (.leaf 14433304802218298787 14433304810210711475) ) )
  (.node 1605 (.node 1604 (.leaf 14442328721217474079 14442328729236006498)
  (.leaf 14451352704364931891 14451352712409655891) ) (.node 1606
  (.leaf 14460376751870204945 14460376759941192544) (.leaf 14469400863943402112 14469400872040725498) ) ) )
  (.node 1610 (.node 1608 (.leaf 14478425040795209766 14478425048918941296) (.node 1609
  (.leaf 14487449282636893140 14487449290787105342) (.leaf 14496473589680297686 14496473597857063258) ) )
  (.node 1612 (.node 1611 (.leaf 14505497962137850440 14505497970341242251)
  (.leaf 14514522400222561386 14514522408452652475) ) (.node 1613
  (.leaf 14523546904148024824 14523546912404888402) (.leaf 14532571474128420744 14532571482412130194) ) ) ) )
  ) ) ) (.node 1668 (.node 1641 (.node 1627 (.node 1620 (.node 1617 (.node 1615
  (.leaf 14541596110378516201 14541596118689145078) (.node 1616
  (.leaf 14550620813113666690 14550620821451288722) (.leaf 14559645582549817532 14559645590914506620) ) )
  (.node 1618 (.leaf 14568670418903505253 14568670427295335472) (.node 1619
  (.leaf 14577695322391858976 14577695330810904573) (.leaf 14586720293232601807 14586720301678937204) ) ) )
  (.node 1623 (.node 1621 (.leaf 14595745331644052230 14595745340117752024) (.node 1622
  (.leaf 14604770437845125505 14604770446346264468) (.leaf 14613795612055335064 14613795620583988144) ) )
  (.node 1625 (.node 1624 (.leaf 14622820854494793918 14622820863051036237)
  (.leaf 14631846165384216058 14631846173968122915) ) (.node 1626
  (.leaf 14640871544944917867 14640871553556564737) (.leaf 14649896993398819531 14649897002038282066) ) ) ) )
  (.node 1634 (.node 1630 (.node 1628 (.leaf 14658922510968446453 14658922519635800483) (.node 1629
  (.leaf 14667948097876930673 14667948106572252205) (.leaf 14676973754348012288 14676973763071377507) ) )
  (.node 1632 (.node 1631 (.leaf 14685999480606040877 14685999489357526147)
  (.leaf 14695025276875976928 14695025285655658791) ) (.node 1633
  (.leaf 14704051143383393270 14704051152191348448) (.leaf 14713077080354476505 14713077089190781899) ) ) )
  (.node 1637 (.node 1635 (.leaf 14722103088016028447 14722103096880761139) (.node 1636
  (.leaf 14731129166595467561 14731129175488704813) (.leaf 14740155316320830408 14740155325242649662) ) )
  (.node 1639 (.node 1638 (.leaf 14749181537420773089 14749181546371251970)
  (.leaf 14758207830124572699 14758207839103789012) ) (.node 1640
  (.leaf 14767234194662128777 14767234203670160509) (.leaf 14776260631263964762 14776260640300890084) ) ) ) )
  ) (.node 1654 (.node 1647 (.node 1644 (.node 1642 (.leaf 14785287140161229456 14785287149227126721)
  (.node 1643 (.leaf 14794313721585698483 14794313730680646227)
  (.leaf 14803340375769775757 14803340384893852700) ) ) (.node 1645
  (.leaf 14812367102946494952 14812367112099779998) (.node 1646
  (.leaf 14821393903349520973 14821393912532093210) (.leaf 14830420777213151434 14830420786425090135) ) ) )
  (.node 1650 (.node 1648 (.leaf 14839447724772318134 14839447734013702758) (.node 1649
  (.leaf 14848474746262588543 14848474755533498735) (.leaf 14857501841920167286 14857501851220682876) ) )
  (.node 1652 (.node 1651 (.leaf 14866529011981897632 14866529021312098638)
  (.leaf 14875556256685262988 14875556266045229613) ) (.node 1653
  (.leaf 14884583576268388391 14884583585658201027) (.leaf 14893610970970042012 14893610980389781238) ) ) ) )
  (.node 1661 (.node 1657 (.node 1655 (.leaf 14902638441029636656 14902638450479383239) (.node 1656
  (.leaf 14911665986687231267 14911665996167066163) (.leaf 14920693608183532438 14920693617693536792) ) )
  (.node 1659 (.node 1658 (.leaf 14929721305759895924 14929721315300151071)
  (.leaf 14938749079658328158 14938749089228915622) ) (.node 1660
  (.leaf 14947776930121487769 14947776939722489265) (.leaf 14956804857392687105 14956804867024184540) ) ) )
  (.node 1664 (.node 1662 (.leaf 14965832861715893761 14965832871377969232) (.node 1663
  (.leaf 14974860943335732107 14974860953028467902) (.leaf 14983889102497484820 14983889112220963419) ) )
  (.node 1666 (.node 1665 (.leaf 14992917339447094422 14992917349201398498)
  (.leaf 15001945654431164819 15001945664216377238) ) (.node 1667
  (.leaf 15010974047696962844 15010974057513166666) (.leaf 15020002519492419805 15020002529339698282) ) ) ) )
  ) ) (.node 1695 (.node 1681 (.node 1674 (.node 1671 (.node 1669
  (.leaf 15029031070066133034 15029031079944569613) (.node 1670
  (.leaf 15038059699667367440 15038059709577045764) (.leaf 15047088408546057068 15047088418487060974) ) )
  (.node 1672 (.leaf 15056117196952806659 15056117206925220179) (.node 1673
  (.leaf 15065146065138893212 15065146075142800575) (.leaf 15074175013356267556 15074175023391753186) ) ) )
  (.node 1677 (.node 1675 (.leaf 15083204041857555916 15083204051924704434) (.node 1676
  (.leaf 15092233150896061491 15092233160994957717) (.leaf 15101262340725766033 15101262350856494983) ) )
  (.node 1679 (.node 1678 (.leaf 15110291611601331424 15110291621763978313)
  (.leaf 15119320963778101268 15119320973972751509) ) (.node 1680
  (.leaf 15128350397512102473 15128350407738841679) (.leaf 15137379913060046849 15137379923318960832) ) ) ) )
  (.node 1688 (.node 1684 (.node 1682 (.leaf 15146409510679332701 15146409520970507473) (.node 1683
  (.leaf 15155439190628046429 15155439200951568202) (.leaf 15164468953164964133 15164468963520919320) ) )
  (.node 1686 (.node 1685 (.leaf 15173498798549553217 15173498808938028432)
  (.leaf 15182528727041974001 15182528737463056061) ) (.node 1687
  (.leaf 15191558738903081335 15191558749356857259) (.leaf 15200588834394426218 15200588844880983226) ) ) )
  (.node 1691 (.node 1689 (.leaf 15209619013778257416 15209619024297682932) (.node 1690
  (.leaf 15218649277317523090 15218649287869904742) (.leaf 15227679625275872423 15227679635861298043) ) )
  (.node 1693 (.node 1692 (.leaf 15236710057917657254 15236710068536214878)
  (.leaf 15245740575507933712 15245740586159711582) ) (.node 1694
  (.leaf 15254771178312463858 15254771188997550420) (.leaf 15263801866597717326 15263801877316201233) ) ) ) )
  ) (.node 1708 (.node 1701 (.node 1698 (.node 1696 (.leaf 15272832640630872971 15272832651382843082)
  (.node 1697 (.leaf 15281863500679820521 15281863511465365902)
  (.leaf 15290894447013162231 15290894457832372155) ) ) (.node 1699
  (.leaf 15299925479900214541 15299925490753178489) (.node 1700
  (.leaf 15308956599611009737 15308956610497817398) (.leaf 15317987806416297620 15317987817337038891) ) ) )
  (.node 1704 (.node 1702 (.leaf 15327019100587547171 15327019111542312160) (.node 1703
  (.leaf 15336050482396948230 15336050493385827253) (.leaf 15345081952117413167 15345081963140496751) ) )
  (.node 1706 (.node 1705 (.leaf 15354113510022578569 15354113521079957451)
  (.leaf 15363145156386806920 15363145167478572049) ) (.node 1707
  (.leaf 15372176891485188293 15372176902611430829) (.leaf 15381208715593542040 15381208726754353355) ) ) ) )
  (.node 1715 (.node 1711 (.node 1709 (.leaf 15390240628988418489 15390240640183890168) (.node 1710
  (.leaf 15399272631947100646 15399272643177324485) (.leaf 15408304724747605895 15408304736012673906) ) )
  (.node 1713 (.node 1712 (.leaf 15417336907668687711 15417336918968692118)
  (.leaf 15426369180989837366 15426369192324870609) ) (.node 1714
  (.leaf 15435401544991285650 15435401556361440384) (.leaf 15444433999954004587 15444434011359373681) ) ) )
  (.node 1718 (.node 1716 (.leaf 15453466546159709159 15453466557600385700) (.node 1717
  (.leaf 15462499183890859035 15462499195366936325) (.leaf 15471531913430660301 15471531924942231858) ) )
  (.node 1720 (.node 1719 (.leaf 15480564735063067195 15480564746610226755)
  (.leaf 15489597649072783846 15489597660655625364) ) (.node 1721
  (.leaf 15498630655745266018 15498630667363883666) (.leaf 15507663755366722856 15507663767021211027) ) ) ) )
  ) ) ) ) ) ) )

end QStab.Cont.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: `J`-table data, part B (generated)

Entries `k ∈ [1722, 3445)` of the `J`-table `jtab` (`QStab/Stage2/Cont/Cert/JData.lean`): numerators (scale `S = 2^64`)
of the greedy partial midpoint sums `lo_k` and trapezoid sums `hi_k` of `stepOK'`
(`lo_{k+1} = lo_k + ⌊em.lo.toNat/4096⌋`, `hi_{k+1} = hi_k + ⌈(e0.hi.toNat + e1.hi.toNat)/8192⌉`), as a balanced
binary search tree. Generated by `scratch/cb5_w5/GenJ.lean` (`#eval` of the functions of `Iv.lean`); validity
is not assumed here but checked in `JCheck*.lean`.
-/

namespace QStab.Cont.Cert

set_option maxRecDepth 20000 in
/-- `J`-table entries `k ∈ [1722, 3445)` (generated). -/
def jtabB : JT :=
  (.node 2583 (.node 2152 (.node 1937 (.node 1829 (.node 1775 (.node 1748 (.node 1735 (.node 1728 (.node 1725
  (.node 1723 (.leaf 15516696948224118640 15516696959914571944) (.node 1724
  (.leaf 15525730234605174535 15525730246331687803) (.leaf 15534763614798370355 15534763626561038638) ) )
  (.node 1726 (.leaf 15543797089092946323 15543797100891864893) (.node 1727
  (.leaf 15552830657778904840 15552830669614169190) (.leaf 15561864321147012253 15561864333018718099) ) ) )
  (.node 1731 (.node 1729 (.leaf 15570898079488800635 15570898091397043915) (.node 1730
  (.leaf 15579931933096569560 15579931945041446435) (.leaf 15588965882263387888 15588965894244994742) ) )
  (.node 1733 (.node 1732 (.leaf 15597999927283095553 15597999939301528994)
  (.leaf 15607034068450305353 15607034080505662213) ) (.node 1734
  (.leaf 15616068306060404747 15616068318152782084) (.leaf 15625102640409557653 15625102652539052749) ) ) ) )
  (.node 1741 (.node 1738 (.node 1736 (.leaf 15634137071794706253 15634137083961416617) (.node 1737
  (.leaf 15643171600513572800 15643171612717596168) (.leaf 15652206226864661432 15652206239106095766) ) )
  (.node 1739 (.leaf 15661240951147259985 15661240963426203476) (.node 1740
  (.leaf 15670275773661441817 15670275785977992882) (.leaf 15679310694708067629 15679310707062324915) ) ) )
  (.node 1744 (.node 1742 (.leaf 15688345714588787297 15688345726980849679) (.node 1743
  (.leaf 15697380833606041701 15697380846036008286) (.leaf 15706416052063064567 15706416064531034689) ) )
  (.node 1746 (.node 1745 (.leaf 15715451370263884303 15715451382769957529)
  (.leaf 15724486788513325849 15724486801057601977) ) (.node 1747
  (.leaf 15733522307117012525 15733522319699591583) (.leaf 15742557926381367883 15742557939002350134) ) ) ) )
  ) (.node 1761 (.node 1754 (.node 1751 (.node 1749 (.leaf 15751593646613617570 15751593659273103507)
  (.node 1750 (.leaf 15760629468121791186 15760629480819881537)
  (.leaf 15769665391214724154 15769665403951519880) ) ) (.node 1752
  (.leaf 15778701416202059588 15778701428977661886) (.node 1753
  (.leaf 15787737543394250172 15787737556208760473) (.leaf 15796773773102560037 15796773785956080008) ) ) )
  (.node 1757 (.node 1755 (.leaf 15805810105639066647 15805810118531698190) (.node 1756
  (.leaf 15814846541316662686 15814846554248507940) (.leaf 15823883080449057952 15823883093420219293) ) )
  (.node 1759 (.node 1758 (.leaf 15832919723350781252 15832919736361361294)
  (.leaf 15841956470337182306 15841956483387283901) ) (.node 1760
  (.leaf 15850993321724433652 15850993334814159891) (.leaf 15860030277829532555 15860030290958986769) ) ) ) )
  (.node 1768 (.node 1764 (.node 1762 (.leaf 15869067338970302925 15869067352139588684) (.node 1763
  (.leaf 15878104505465397232 15878104518674618346) (.leaf 15887141777634298432 15887141790883558953) ) )
  (.node 1766 (.node 1765 (.leaf 15896179155797321895 15896179169086726117)
  (.leaf 15905216640275617337 15905216653605269795) ) (.node 1767
  (.leaf 15914254231391170757 15914254244761176229) (.leaf 15923291929466806378 15923291942877269885) ) ) )
  (.node 1771 (.node 1769 (.leaf 15932329734826188593 15932329748277215400) (.node 1770
  (.leaf 15941367647793823916 15941367661285519532) (.leaf 15950405668695062936 15950405682227533116) ) )
  (.node 1773 (.node 1772 (.leaf 15959443797856102278 15959443811429453022)
  (.leaf 15968482035603986565 15968482049218324118) ) (.node 1774
  (.leaf 15977520382266610388 15977520395922041243) (.leaf 15986558838172720278 15986558851869351175) ) ) ) )
  ) ) (.node 1802 (.node 1788 (.node 1781 (.node 1778 (.node 1776
  (.leaf 15995597403651916685 15995597417389854611) (.node 1777
  (.leaf 16004636079034655958 16004636092814008149) (.leaf 16013674864652252335 16013674878473126276) ) )
  (.node 1779 (.leaf 16022713760836879932 16022713774699383357) (.node 1780
  (.leaf 16031752767921574740 16031752781825815634) (.leaf 16040791886240236626 16040791900186323224) ) ) )
  (.node 1784 (.node 1782 (.leaf 16049831116127631337 16049831130115672125) (.node 1783
  (.leaf 16058870457919392512 16058870471949496228) (.leaf 16067909911952023695 16067909926024299330) ) )
  (.node 1786 (.node 1785 (.leaf 16076949478562900355 16076949492677457153)
  (.leaf 16085989158090271911 16085989172247219369) ) (.node 1787
  (.leaf 16095028950873263760 16095028965072711629) (.leaf 16104068857251879309 16104068871493937596) ) ) ) )
  (.node 1795 (.node 1791 (.node 1789 (.leaf 16113108877567002017 16113108891851780983) (.node 1790
  (.leaf 16122149012160397434 16122149026488007597) (.leaf 16131189261374715252 16131189275745267385) ) )
  (.node 1793 (.node 1792 (.leaf 16140229625553491355 16140229639967096490)
  (.leaf 16149270105041149878 16149270119497919304) ) (.node 1794
  (.leaf 16158310700183005269 16158310714683050533) (.leaf 16167351411325264354 16167351425868697263) ) ) )
  (.node 1798 (.node 1796 (.leaf 16176392238815028413 16176392253401961032) (.node 1797
  (.leaf 16185433183000295251 16185433197630839907) (.leaf 16194474244229961285 16194474258904230565) ) )
  (.node 1800 (.node 1799 (.leaf 16203515422853823626 16203515437571930378)
  (.leaf 16212556719222582173 16212556733984639507) ) (.node 1801
  (.leaf 16221598133687841708 16221598148493962997) (.leaf 16230639666602113996 16230639681452412876) ) ) ) )
  ) (.node 1815 (.node 1808 (.node 1805 (.node 1803 (.leaf 16239681318318819893 16239681333213410265)
  (.node 1804 (.leaf 16248723089192291456 16248723104131287484)
  (.leaf 16257764979577774058 16257764994561290172) ) ) (.node 1806
  (.leaf 16266806989831428510 16266807004859579405) (.node 1807
  (.leaf 16275849120310333186 16275849135383233824) (.leaf 16284891371372486154 16284891386490251763) ) ) )
  (.node 1811 (.node 1809 (.leaf 16293933743376807311 16293933758539553388) (.node 1810
  (.leaf 16302976236683140525 16302976251890982834) (.leaf 16312018851652255780 16312018866905310354) ) )
  (.node 1813 (.node 1812 (.leaf 16321061588645851326 16321061603944234468)
  (.leaf 16330104448026555836 16330104463370384120) ) (.node 1814
  (.leaf 16339147430157930568 16339147445547320837) (.leaf 16348190535404471528 16348190550839540896) ) ) ) )
  (.node 1822 (.node 1818 (.node 1816 (.leaf 16357233764131611642 16357233779612477497) (.node 1817
  (.leaf 16366277116705722935 16366277132232502937) (.leaf 16375320593494118708 16375320609066930790) ) )
  (.node 1820 (.node 1819 (.leaf 16384364194865055728 16384364210484018097)
  (.leaf 16393407921187736418 16393407936852967555) ) (.node 1821
  (.leaf 16402451772832311053 16402451788543929715) (.leaf 16411495750169879964 16411495765928005183) ) ) )
  (.node 1825 (.node 1823 (.leaf 16420539853572495742 16420539869377246828) (.node 1824
  (.leaf 16429584083413165454 16429584099264661994) (.leaf 16438628440065852858 16438628455964214716) ) )
  (.node 1827 (.node 1826 (.leaf 16447672923905480627 16447672939850827946)
  (.leaf 16456717535307932577 16456717551300385778) ) (.node 1828
  (.leaf 16465762274650055898 16465762290689735683) (.leaf 16474807142309663396 16474807158396690747) ) ) ) )
  ) ) ) (.node 1883 (.node 1856 (.node 1842 (.node 1835 (.node 1832 (.node 1830
  (.leaf 16483852138665535735 16483852154800031915) (.node 1831
  (.leaf 16492897264097423685 16492897280279510240) (.leaf 16501942518986050380 16501942535215849138) ) )
  (.node 1833 (.leaf 16510987903713113574 16510987919990746646) (.node 1834
  (.leaf 16520033418661287909 16520033434986877689) (.leaf 16529079064214227183 16529079080587896350) ) ) )
  (.node 1838 (.node 1836 (.leaf 16538124840756566628 16538124857178438147) (.node 1837
  (.leaf 16547170748673925191 16547170765144122311) (.leaf 16556216788352907819 16556216804871554077) ) )
  (.node 1840 (.node 1839 (.leaf 16565262960181107752 16565262976748326972)
  (.leaf 16574309264547108822 16574309281163025116) ) (.node 1841
  (.leaf 16583355701840487755 16583355718505225522) (.leaf 16592402272451816477 16592402289165500408) ) ) ) )
  (.node 1849 (.node 1845 (.node 1843 (.leaf 16601448976772664433 16601448993535419507) (.node 1844
  (.leaf 16610495815195600902 16610495832007552388) (.leaf 16619542788114197323 16619542804975470783) ) )
  (.node 1847 (.node 1846 (.leaf 16628589895923029628 16628589912833750915)
  (.leaf 16637637139017680574 16637637155977975835) ) (.node 1848
  (.leaf 16646684517794742088 16646684534804737762) (.leaf 16655732032651817612 16655732049711640433) ) ) )
  (.node 1852 (.node 1850 (.leaf 16664779683987524457 16664779701097301453) (.node 1851
  (.leaf 16673827472201496161 16673827489361354656) (.leaf 16682875397694384852 16682875414904452465) ) )
  (.node 1854 (.node 1853 (.leaf 16691923460867863618 16691923478128268267)
  (.leaf 16700971662124628884 16700971679435498783) ) (.node 1855
  (.leaf 16710020001868402791 16710020019229866452) (.leaf 16719068480503935582 16719068497916121817) ) ) ) )
  ) (.node 1869 (.node 1862 (.node 1859 (.node 1857 (.leaf 16728117098437007996 16728117115900045917)
  (.node 1858 (.leaf 16737165856074433665 16737165873588452684)
  (.leaf 16746214753824061518 16746214771389191349) ) ) (.node 1860
  (.leaf 16755263792094778191 16755263809711148849) (.node 1861
  (.leaf 16764312971296510441 16764312988964252244) (.leaf 16773362291840227568 16773362309559471137) ) ) )
  (.node 1865 (.node 1863 (.leaf 16782411754137943841 16782411771908820101) (.node 1864
  (.leaf 16791461358602720931 16791461376425361112) (.leaf 16800511105648670349 16800511123523205986) ) )
  (.node 1867 (.node 1866 (.leaf 16809560995690955891 16809561013617518826)
  (.leaf 16818611029145796088 16818611047124518470) ) (.node 1868
  (.leaf 16827661206430466660 16827661224461480946) (.leaf 16836711527963302982 16836711546046741936) ) ) ) )
  (.node 1876 (.node 1872 (.node 1870 (.leaf 16845761994163702547 16845762012299699243) (.node 1871
  (.leaf 16854812605452127442 16854812623640815265) (.leaf 16863863362250106828 16863863380491619473) ) )
  (.node 1874 (.node 1873 (.leaf 16872914264980239426 16872914283274710898)
  (.leaf 16881965314066196005 16881965332413760624) ) (.node 1875
  (.leaf 16891016509932721885 16891016528333514281) (.leaf 16900067853005639435 16900067871459794554) ) ) )
  (.node 1879 (.node 1877 (.leaf 16909119343711850586 16909119362219503687) (.node 1878
  (.leaf 16918170982479339346 16918171001040626004) (.leaf 16927222769737174321 16927222788352230426) ) )
  (.node 1881 (.node 1880 (.leaf 16936274705915511242 16936274724584473002)
  (.leaf 16945326791445595501 16945326810168599441) ) (.node 1882
  (.leaf 16954379026759764688 16954379045536947651) (.leaf 16963431412291451140 16963431431122950289) ) ) ) )
  ) ) (.node 1910 (.node 1896 (.node 1889 (.node 1886 (.node 1884
  (.leaf 16972483948475184492 16972483967361137308) (.node 1885
  (.leaf 16981536635746594233 16981536654687138518) (.leaf 16990589474542412273 16990589493537686151) ) )
  (.node 1887 (.leaf 16999642465300475513 16999642484350617431) (.node 1888
  (.leaf 17008695608459728423 17008695627564877149) (.leaf 17017748904460225622 17017748923620520249) ) ) )
  (.node 1892 (.node 1890 (.leaf 17026802353743134471 17026802372958714416) (.node 1891
  (.leaf 17035855956750737665 17035855976021742670) (.leaf 17044909713926435838 17044909733253005971) ) )
  (.node 1894 (.node 1893 (.leaf 17053963625714750169 17053963645097025825)
  (.leaf 17063017692561324997 17063017711999446899) ) (.node 1895
  (.leaf 17072071914912930442 17072071934407039641) (.leaf 17081126293217465033 17081126312767702908) ) ) ) )
  (.node 1903 (.node 1899 (.node 1897 (.leaf 17090180827923958338 17090180847530466600) (.node 1898
  (.leaf 17099235519482573608 17099235539145494298) (.leaf 17108290368344610422 17108290388064085912) ) )
  (.node 1901 (.node 1900 (.leaf 17117345374962507338 17117345394738680333)
  (.leaf 17126400539789844554 17126400559622858092) ) (.node 1902
  (.leaf 17135455863281346572 17135455883171344025) (.leaf 17144511345892884871 17144511365840009946) ) ) )
  (.node 1906 (.node 1904 (.leaf 17153566988081480587 17153567008085877326) (.node 1905
  (.leaf 17162622790305307194 17162622810367119976) (.leaf 17171678753023693199 17171678773143066740) ) )
  (.node 1908 (.node 1907 (.leaf 17180734876697124839 17180734896874204194)
  (.leaf 17189791161787248785 17189791182022179347) ) (.node 1909
  (.leaf 17198847608756874855 17198847629049802357) (.leaf 17207904218069978730 17207904238421049245) ) ) ) )
  ) (.node 1923 (.node 1916 (.node 1913 (.node 1911 (.leaf 17216960990191704678 17216961010601064621)
  (.node 1912 (.leaf 17226017925588368288 17226017946056164416)
  (.leaf 17235075024727459204 17235075045253838617) ) ) (.node 1914
  (.leaf 17244132288077643872 17244132308662754015) (.node 1915
  (.leaf 17253189716108768291 17253189736752756952) (.leaf 17262247309291860770 17262247329994876083) ) ) )
  (.node 1919 (.node 1917 (.leaf 17271305068099134692 17271305088861325138) (.node 1918
  (.leaf 17280362993003991286 17280363013825505693) (.leaf 17289421084481022405 17289421105362009949) ) )
  (.node 1921 (.node 1920 (.leaf 17298479343006013311 17298479363946623516)
  (.leaf 17307537769055945466 17307537790056328208) ) (.node 1922
  (.leaf 17316596363108999331 17316596384169304835) (.leaf 17325655125644557172 17325655146764936015) ) ) ) )
  (.node 1930 (.node 1926 (.node 1924 (.leaf 17334714057143205870 17334714078323808982) (.node 1925
  (.leaf 17343773158086739743 17343773179327718406) (.leaf 17352832428958163369 17352832450259669220) ) )
  (.node 1928 (.node 1927 (.leaf 17361891870241694421 17361891891603879452)
  (.leaf 17370951482422766505 17370951503845783064) ) (.node 1929
  (.leaf 17380011265988032009 17380011287472032800) (.leaf 17389071221425364956 17389071242970503040) ) ) )
  (.node 1933 (.node 1931 (.leaf 17398131349223863862 17398131370830292660) (.node 1932
  (.leaf 17407191649873854608 17407191671541727899) (.leaf 17416252123866893313 17416252145596365237) ) )
  (.node 1935 (.node 1934 (.leaf 17425312771695769214 17425312793486994272)
  (.leaf 17434373593854507559 17434373615707640614) ) (.node 1936
  (.leaf 17443434590838372499 17443434612753568777) (.leaf 17452495763143869994 17452495785121285085) ) ) ) )
  ) ) ) ) (.node 2044 (.node 1990 (.node 1963 (.node 1950 (.node 1943 (.node 1940 (.node 1938
  (.leaf 17461557111268750722 17461557133308540581) (.node 1939
  (.leaf 17470618635712012997 17470618657814333943) (.leaf 17479680336973905693 17479680359138914413) ) )
  (.node 1941 (.leaf 17488742215555931177 17488742237783784725) (.node 1942
  (.leaf 17497804271960848246 17497804294251704044) (.leaf 17506866506692675077 17506866529046690916) ) ) )
  (.node 1946 (.node 1944 (.leaf 17515928920256692176 17515928942674026218) (.node 1945
  (.leaf 17524991513159445342 17524991535640256120) (.leaf 17534054285908748635 17534054308453195053) ) )
  (.node 1948 (.node 1947 (.leaf 17543117239013687351 17543117261621928686)
  (.leaf 17552180372984621003 17552180395656816906) ) (.node 1949
  (.leaf 17561243688333186315 17561243711069496812) (.leaf 17570307185572300216 17570307208372885708) ) ) ) )
  (.node 1956 (.node 1953 (.node 1951 (.leaf 17579370865216162848 17579370888081184113) (.node 1952
  (.leaf 17588434727780260576 17588434750709878769) (.leaf 17597498773781369009 17597498796775745664) ) )
  (.node 1954 (.leaf 17606563003737556028 17606563026796853058) (.node 1955
  (.leaf 17615627418168184819 17615627441292564518) (.leaf 17624692017593916918 17624692040783541961) ) ) )
  (.node 1959 (.node 1957 (.leaf 17633756802536715259 17633756825791748702) (.node 1958
  (.leaf 17642821773519847231 17642821796840452515) (.leaf 17651886931067887746 17651886954454228695) ) )
  (.node 1961 (.node 1960 (.leaf 17660952275706722308 17660952299158963131)
  (.leaf 17670017807963550096 17670017831481855388) ) (.node 1962
  (.leaf 17679083528366887050 17679083551951421794) (.leaf 17688149437446568969 17688149461097498535) ) ) ) )
  ) (.node 1976 (.node 1969 (.node 1966 (.node 1964 (.leaf 17697215535733754612 17697215559451244759)
  (.node 1965 (.leaf 17706281823760928810 17706281847545145687)
  (.leaf 17715348302061905585 17715348325913015731) ) ) (.node 1967
  (.leaf 17724414971171831276 17724414995090001622) (.node 1968
  (.leaf 17733481831627187673 17733481855612585543) (.leaf 17742548883965795160 17742548908018588272) ) ) )
  (.node 1972 (.node 1970 (.leaf 17751616128726815864 17751616152847172331) (.node 1971
  (.leaf 17760683566450756814 17760683590638845144) (.leaf 17769751197679473105 17769751221935462203) ) )
  (.node 1974 (.node 1973 (.leaf 17778819022956171073 17778819047280230242)
  (.leaf 17787887042825411476 17787887067217710417) ) (.node 1975
  (.leaf 17796955257833112682 17796955282293821496) (.leaf 17806023668526553868 17806023693055843057) ) ) ) )
  (.node 1983 (.node 1979 (.node 1977 (.leaf 17815092275454378225 17815092300052418693) (.node 1978
  (.leaf 17824161079166596172 17824161103833559224) (.leaf 17833230080214588575 17833230104950645921) ) )
  (.node 1981 (.node 1980 (.leaf 17842299279151109979 17842299303956433733)
  (.leaf 17851368676530291843 17851368701405054525) ) (.node 1982
  (.leaf 17860438272907645789 17860438297852020326) (.leaf 17869508068840066852 17869508093854226578) ) ) )
  (.node 1986 (.node 1984 (.leaf 17878578064885836744 17878578089969955402) (.node 1985
  (.leaf 17887648261604627123 17887648286758878867) (.leaf 17896718659557502873 17896718684782062266) ) )
  (.node 1988 (.node 1987 (.leaf 17905789259306925388 17905789284601967406)
  (.leaf 17914860061416755869 17914860086782455901) ) (.node 1989
  (.leaf 17923931066452258625 17923931091888792473) (.leaf 17933002274980104384 17933002300487648266) ) ) ) )
  ) ) (.node 2017 (.node 2003 (.node 1996 (.node 1993 (.node 1991
  (.leaf 17942073687568373616 17942073713147104165) (.node 1992
  (.leaf 17951145304786559857 17951145330436654123) (.leaf 17960217127205573046 17960217152927208498) ) )
  (.node 1994 (.leaf 17969289155397742872 17969289181191097397) (.node 1995
  (.leaf 17978361389936822124 17978361415802074030) (.leaf 17987433831397990054 17987433857335318070) ) ) )
  (.node 1999 (.node 1997 (.leaf 17996506480357855747 17996506506367439025) (.node 1998
  (.leaf 18005579337394461499 18005579363476479614) (.leaf 18014652403087286205 18014652429241919155) ) )
  (.node 2001 (.node 2000 (.leaf 18023725678017248752 18023725704244676962)
  (.leaf 18032799162766711425 18032799189067115746) ) (.node 2002
  (.leaf 18041872857919483319 18041872884293045030) (.leaf 18050946764060823761 18050946790507724570) ) ) ) )
  (.node 2010 (.node 2006 (.node 2004 (.leaf 18060020881777445739 18060020908297867783) (.node 2005
  (.leaf 18069095211657519340 18069095238251645187) (.leaf 18078169754290675199 18078169780958687849) ) )
  (.node 2008 (.node 2007 (.leaf 18087244510268007952 18087244537010090839)
  (.leaf 18096319480182079703 18096319506998416695) ) (.node 2009
  (.leaf 18105394664626923498 18105394691517698897) (.leaf 18114470064198046804 18114470091163445350) ) ) )
  (.node 2013 (.node 2011 (.leaf 18123545679492435004 18123545706532641873) (.node 2012
  (.leaf 18132621511108554892 18132621538223755699) (.leaf 18141697559646358187 18141697586836738987) ) )
  (.node 2015 (.node 2014 (.leaf 18150773825707285045 18150773852973032334)
  (.leaf 18159850309894267592 18159850337235568307) ) (.node 2016
  (.leaf 18168927012811733452 18168927040228774975) (.leaf 18178003935065609298 18178003962558579453) ) ) ) )
  ) (.node 2030 (.node 2023 (.node 2020 (.node 2018 (.leaf 18187081077263324402 18187081104832411459)
  (.node 2019 (.leaf 18196158440013814197 18196158467659206873)
  (.leaf 18205236023927523851 18205236051649411310) ) ) (.node 2021
  (.leaf 18214313829616411844 18214313857414983699) (.node 2022
  (.leaf 18223391857693953561 18223391885569399875) (.leaf 18232470108775144889 18232470136727656175) ) ) )
  (.node 2026 (.node 2024 (.leaf 18241548583476505825 18241548611506273049) (.node 2025
  (.leaf 18250627282416084094 18250627310523298675) (.leaf 18259706206213458774 18259706234398312585) ) )
  (.node 2028 (.node 2027 (.leaf 18268785355489743932 18268785383752429303)
  (.leaf 18277864730867592269 18277864759208301986) ) (.node 2029
  (.leaf 18286944332971198774 18286944361390126081) (.leaf 18296024162426304388 18296024190923642987) ) ) ) )
  (.node 2037 (.node 2033 (.node 2031 (.leaf 18305104219860199675 18305104248436143730) (.node 2032
  (.leaf 18314184505901728506 18314184534556472641) (.leaf 18323265021181291749 18323265049915031052) ) )
  (.node 2035 (.node 2034 (.leaf 18332345766330850971 18332345795143780993)
  (.leaf 18341426741983932149 18341426770876248906) ) (.node 2036
  (.leaf 18350507948775629387 18350507977747529362) (.leaf 18359589387342608649 18359589416394288791) ) ) )
  (.node 2040 (.node 2038 (.leaf 18368671058323111495 18368671087454769222) (.node 2039
  (.leaf 18377752962356958831 18377752991568792030) (.leaf 18386835100085554666 18386835129377761697) ) )
  (.node 2042 (.node 2041 (.leaf 18395917472151889882 18395917501524669575)
  (.leaf 18405000079200546008 18405000108654097668) ) (.node 2043
  (.leaf 18414082921877699010 18414082951412222416) (.leaf 18423166000831123086 18423166030446818493) ) ) ) )
  ) ) ) (.node 2098 (.node 2071 (.node 2057 (.node 2050 (.node 2047 (.node 2045
  (.leaf 18432249316710194473 18432249346407262613) (.node 2046
  (.leaf 18441332870165895263 18441332899944537346) (.leaf 18450416661850817230 18450416691711234945) ) )
  (.node 2048 (.leaf 18459500692419165665 18459500722361561182) (.node 2049
  (.leaf 18468584962526763221 18468584992551339193) (.leaf 18477669472831053770 18477669502938013332) ) ) )
  (.node 2053 (.node 2051 (.leaf 18486754223991106268 18486754254180653040) (.node 2052
  (.leaf 18495839216667618630 18495839246939956717) (.leaf 18504924451522921616 18504924481878255611) ) )
  (.node 2055 (.node 2054 (.leaf 18514009929220982727 18514009959659517711)
  (.leaf 18523095650427410109 18523095680949351651) ) (.node 2056
  (.leaf 18532181615809456469 18532181646415010630) (.leaf 18541267826036023001 18541267856725396334) ) ) ) )
  (.node 2064 (.node 2060 (.node 2058 (.leaf 18550354281777663322 18550354312551062873) (.node 2059
  (.leaf 18559440983706587417 18559441014564220726) (.leaf 18568527932496665595 18568527963438740699) ) )
  (.node 2062 (.node 2061 (.leaf 18577615128823432457 18577615159850157890)
  (.leaf 18586702573364090871 18586702604475675664) ) (.node 2063
  (.leaf 18595790266797515958 18595790297994169642) (.leaf 18604878209804259091 18604878241086191699) ) ) )
  (.node 2067 (.node 2065 (.leaf 18613966403066551902 18613966434433973968) (.node 2066
  (.leaf 18623054847268310298 18623054878721432860) (.leaf 18632143543095138492 18632143574634173093) ) )
  (.node 2069 (.node 2068 (.leaf 18641232491234333039 18641232522859491728)
  (.leaf 18650321692374886888 18650321724086382221) ) (.node 2070
  (.leaf 18659411147207493437 18659411179005538479) (.leaf 18668500856424550608 18668500888309358935) ) ) ) )
  ) (.node 2084 (.node 2077 (.node 2074 (.node 2072 (.leaf 18677590820720164925 18677590852691950623)
  (.node 2073 (.leaf 18686681040790155606 18686681072849133274)
  (.leaf 18695771517332058663 18695771549478443415) ) ) (.node 2075
  (.leaf 18704862251045131018 18704862283279138483) (.node 2076
  (.leaf 18713953242630354624 18713953274952200947) (.leaf 18723044492790440598 18723044525200342443) ) ) )
  (.node 2080 (.node 2078 (.leaf 18732136002229833367 18732136034728007917) (.node 2079
  (.leaf 18741227771654714823 18741227804241379782) (.leaf 18750319801773008489 18750319834448382083) ) )
  (.node 2082 (.node 2081 (.leaf 18759412093294383698 18759412126058684676)
  (.leaf 18768504646930259777 18768504679783707414) ) (.node 2083
  (.leaf 18777597463393810250 18777597496336624346) (.leaf 18786690543399967044 18786690576432367927) ) ) ) )
  (.node 2091 (.node 2087 (.node 2085 (.leaf 18795783887665424713 18795783920787633240) (.node 2086
  (.leaf 18804877496908644668 18804877530120882226) (.leaf 18813971371849859419 18813971405152347927) ) )
  (.node 2089 (.node 2088 (.leaf 18823065513211076830 18823065546604038741)
  (.leaf 18832159921716084386 18832159955199742686) ) (.node 2090
  (.leaf 18841254598090453464 18841254631665031677) (.leaf 18850349543061543625 18850349576727265811) ) ) )
  (.node 2094 (.node 2092 (.leaf 18859444757358506911 18859444791115597668) (.node 2093
  (.leaf 18868540241712292153 18868540275560976620) (.leaf 18877635996855649294 18877636030796153152) ) )
  (.node 2096 (.node 2095 (.leaf 18886732023523133721 18886732057555683193)
  (.leaf 18895828322451110608 18895828356575932461) ) (.node 2097
  (.leaf 18904924894377759271 18904924928595080818) (.leaf 18914021740043077534 18914021774353126637) ) ) ) )
  ) ) (.node 2125 (.node 2111 (.node 2104 (.node 2101 (.node 2099
  (.leaf 18923118860188886110 18923118894591891178) (.node 2100
  (.leaf 18932216255558832986 18932216290055022978) (.leaf 18941313926898397826 18941313961488002253) ) )
  (.node 2102 (.leaf 18950411874954896383 18950411909638145310) (.node 2103
  (.leaf 18959510100477484924 18959510135254608969) (.leaf 18968608604217164664 18968608639088395002) ) ) )
  (.node 2107 (.node 2105 (.leaf 18977707386926786215 18977707421892354577) (.node 2106
  (.leaf 18986806449361054043 18986806484421192720) (.leaf 18995905792276530940 18995905827431472783) ) )
  (.node 2109 (.node 2108 (.leaf 19005005416431642507 19005005451681620929)
  (.leaf 19014105322586681646 19014105357931930623) ) (.node 2110
  (.leaf 19023205511503813069 19023205546944567141) (.leaf 19032305983947077813 19032306019483572087) ) ) ) )
  (.node 2118 (.node 2114 (.node 2112 (.leaf 19041406740682397772 19041406776314867922) (.node 2113
  (.leaf 19050507782477580237 19050507818206262508) (.leaf 19059609110102322453 19059609145927453659) ) )
  (.node 2116 (.node 2115 (.leaf 19068710724328216181 19068710760250033709)
  (.leaf 19077812625928752277 19077812661947494088) ) (.node 2117
  (.leaf 19086914815679325284 19086914851795229914) (.leaf 19096017294357238032 19096017330570544593) ) ) )
  (.node 2121 (.node 2119 (.leaf 19105120062741706252 19105120099052654435) (.node 2120
  (.leaf 19114223121613863203 19114223158022693279) (.leaf 19123326471756764311 19123326508263717132) ) )
  (.node 2123 (.node 2122 (.leaf 19132430113955391820 19132430150560708821)
  (.leaf 19141534048996659455 19141534085700582656) ) (.node 2124
  (.leaf 19150638277669417097 19150638314472189103) (.leaf 19159742800764455471 19159742837666319475) ) ) ) )
  ) (.node 2138 (.node 2131 (.node 2128 (.node 2126 (.leaf 19168847619074510847 19168847656075710631)
  (.node 2127 (.leaf 19177952733394269753 19177952770495049690)
  (.leaf 19187058144520373700 19187058181720978755) ) ) (.node 2129
  (.leaf 19196163853251423920 19196163890552099652) (.node 2130
  (.leaf 19205269860387986116 19205269897788978679) (.leaf 19214376166732595226 19214376204234151371) ) ) )
  (.node 2134 (.node 2132 (.leaf 19223482773089760197 19223482810692127274) (.node 2133
  (.leaf 19232589680265968776 19232589717969394735) (.leaf 19241696889069692310 19241696926874425702) ) )
  (.node 2136 (.node 2135 (.leaf 19250804400311390559 19250804438217680539)
  (.leaf 19259912214803516523 19259912252811612851) ) (.node 2137
  (.leaf 19269020333360521283 19269020371470674326) (.leaf 19278128756798858853 19278128795011319585) ) ) ) )
  (.node 2145 (.node 2141 (.node 2139 (.leaf 19287237485936991044 19287237524252011050) (.node 2140
  (.leaf 19296346521595392344 19296346560013223820) (.leaf 19305455864596554809 19305455903117450563) ) )
  (.node 2143 (.node 2142 (.leaf 19314565515764992966 19314565554389206423)
  (.leaf 19323675475927248734 19323675514655033933) ) (.node 2144
  (.leaf 19332785745911896351 19332785784743507950) (.leaf 19341896326549547319 19341896365485240596) ) ) )
  (.node 2148 (.node 2146 (.leaf 19351007218672855363 19351007257712886217) (.node 2147
  (.leaf 19360118423116521399 19360118462261146351) (.leaf 19369229940717298517 19369229979966774714) ) )
  (.node 2150 (.node 2149 (.leaf 19378341772313996981 19378341811668582196)
  (.leaf 19387453918747489237 19387453958207441870) ) (.node 2151
  (.leaf 19396566380860714937 19396566420426294018) (.leaf 19405679159498685976 19405679199170151168) ) ) ) )
  ) ) ) ) ) (.node 2367 (.node 2259 (.node 2205 (.node 2178 (.node 2165 (.node 2158 (.node 2155 (.node 2153
  (.leaf 19414792255508491545 19414792295286103141) (.node 2154
  (.leaf 19423905669739303191 19423905709623322121) (.leaf 19433019403042379898 19433019443033067728) ) )
  (.node 2156 (.leaf 19442133456271073179 19442133496368692113) (.node 2157
  (.leaf 19451247830280832177 19451247870485645059) (.leaf 19460362525929208789 19460362566241479104) ) ) )
  (.node 2161 (.node 2159 (.leaf 19469477544075862795 19469477584495854672) (.node 2160
  (.leaf 19478592885582567005 19478592926110545218) (.leaf 19487708551313212421 19487708591949442390) ) )
  (.node 2163 (.node 2162 (.leaf 19496824542133813408 19496824582878561202)
  (.leaf 19505940858912512884 19505940899766045223) ) (.node 2164
  (.leaf 19515057502519587523 19515057543482171778) (.leaf 19524174473827452968 19524174514899357164) ) ) ) )
  (.node 2171 (.node 2168 (.node 2166 (.leaf 19533291773710669064 19533291814892161881) (.node 2167
  (.leaf 19542409403045945101 19542409444337295876) (.leaf 19551527362712145070 19551527404113623801) ) )
  (.node 2169 (.leaf 19560645653590292940 19560645695102170284) (.node 2170
  (.leaf 19569764276563577940 19569764318186125218) (.leaf 19578883232517359864 19578883274250849061) ) ) )
  (.node 2174 (.node 2172 (.leaf 19588002522339174384 19588002564183878150) (.node 2173
  (.leaf 19597122146918738380 19597122188874930034) (.leaf 19606242107147955284 19606242149215908815) ) )
  (.node 2176 (.node 2175 (.leaf 19615362403920920439 19615362446100910507)
  (.leaf 19624483038133926472 19624483080426228411) ) (.node 2177
  (.leaf 19633604010685468680 19633604053090358499) (.leaf 19642725322476250435 19642725364994004821) ) ) ) )
  ) (.node 2191 (.node 2184 (.node 2181 (.node 2179 (.leaf 19651846974409188599 19651847017040084916)
  (.node 2180 (.leaf 19660968967389418955 19660969010133735249)
  (.leaf 19670091302324301654 19670091345182316654) ) ) (.node 2182
  (.leaf 19679213980123426676 19679214023095419795) (.node 2183
  (.leaf 19688337001698619306 19688337044784870643) (.leaf 19697460367963945624 19697460411164735966) ) ) )
  (.node 2187 (.node 2185 (.leaf 19706584079835718010 19706584123151328835) (.node 2186
  (.leaf 19715708138232500667 19715708181663214144) (.leaf 19724832544075115154 19724832587621214146) ) )
  (.node 2189 (.node 2188 (.leaf 19733957298286645937 19733957341948414003)
  (.leaf 19743082401792445955 19743082445570167353) ) (.node 2190
  (.leaf 19752207855520142203 19752207899414101888) (.leaf 19761333660399641324 19761333704410124954) ) ) ) )
  (.node 2198 (.node 2194 (.node 2192 (.leaf 19770459817363135223 19770459861490429159) (.node 2193
  (.leaf 19779586327345106692 19779586371589498001) (.leaf 19788713191282335055 19788713235644111509) ) )
  (.node 2196 (.node 2195 (.leaf 19797840410113901821 19797840454593351902)
  (.leaf 19806967984781196359 19806968029378609261) ) (.node 2197
  (.leaf 19816095916227921586 19816095960943587215) (.leaf 19825224205400099671 19825224250234308649) ) ) )
  (.node 2201 (.node 2199 (.leaf 19834352853246077755 19834352898199121420) (.node 2200
  (.leaf 19843481860716533683 19843481905788704092) (.leaf 19852611228764481759 19852611273956071689) ) )
  (.node 2203 (.node 2202 (.leaf 19861740958345278508 19861741003656581460)
  (.leaf 19870871050416628461 19870871095847938660) ) (.node 2204
  (.leaf 19880001505938589952 19880001551490202350) (.leaf 19889132325873580932 19889132371545791210) ) ) ) )
  ) ) (.node 2232 (.node 2218 (.node 2211 (.node 2208 (.node 2206
  (.leaf 19898263511186384799 19898263556979489369) (.node 2207
  (.leaf 19907395062844156244 19907395108758452249) (.leaf 19916526981816427111 19916527027852212431) ) )
  (.node 2209 (.leaf 19925659269075112278 19925659315232685529) (.node 2210
  (.leaf 19934791925594515549 19934791971874176085) (.leaf 19943924952351335563 19943924998753383479) ) ) )
  (.node 2214 (.node 2212 (.leaf 19953058350324671724 19953058396849407858) (.node 2213
  (.leaf 19962192120496030140 19962192167143756076) (.leaf 19971326263849329586 19971326310620347652) ) )
  (.node 2216 (.node 2215 (.leaf 19980460781370907474 19980460828265520750)
  (.leaf 19989595674049525851 19989595721068038167) ) (.node 2217
  (.leaf 19998730942876377403 19998730990019093342) (.leaf 20007866588845091483 20007866636112316383) ) ) ) )
  (.node 2225 (.node 2221 (.node 2219 (.leaf 20017002612951740149 20017002660343780106) (.node 2220
  (.leaf 20026139016194844226 20026139063712006094) (.leaf 20035275799575379378 20035275847217970774) ) )
  (.node 2223 (.node 2222 (.leaf 20044412964096782201 20044413011865111505)
  (.leaf 20053550510764956332 20053550558659332689) ) (.node 2224
  (.leaf 20062688440588278573 20062688488609011897) (.leaf 20071826754577605034 20071826802725006008) ) ) )
  (.node 2228 (.node 2226 (.leaf 20080965453746277293 20080965502020657372) (.node 2227
  (.leaf 20090104539110128570 20090104587511799984) (.leaf 20099244011687489923 20099244060216765677) ) )
  (.node 2230 (.node 2229 (.leaf 20108383872499196456 20108383921156390334)
  (.leaf 20117524122568593549 20117524171354020116) ) (.node 2231
  (.leaf 20126664762921543101 20126664811835517705) (.leaf 20135805794586429794 20135805843629268568) ) ) ) )
  ) (.node 2245 (.node 2238 (.node 2235 (.node 2233 (.leaf 20144947218594167372 20144947267766187235)
  (.node 2234 (.leaf 20154089035978204936 20154089085279723597)
  (.leaf 20163231247774533261 20163231297205869221) ) ) (.node 2236
  (.leaf 20172373855021691128 20172373904583163681) (.node 2237
  (.leaf 20181516858760771671 20181516908452700907) (.leaf 20190660260035428747 20190660309858135555) ) ) )
  (.node 2241 (.node 2239 (.leaf 20199804059891883320 20199804109845689388) (.node 2240
  (.leaf 20208948259378929863 20208948309464157682) (.leaf 20218092859547942779 20218092909764915645) ) )
  (.node 2243 (.node 2242 (.leaf 20227237861452882839 20227237911801924855)
  (.leaf 20236383266150303639 20236383316631739717) ) (.node 2244
  (.leaf 20245529074699358074 20245529125313513937) (.leaf 20254675288161804828 20254675338909007015) ) ) ) )
  (.node 2252 (.node 2248 (.node 2246 (.leaf 20263821907602014889 20263821958482590753) (.node 2247
  (.leaf 20272968934086978073 20272968985101255786) (.leaf 20282116368686309574 20282116419834618128) ) )
  (.node 2250 (.node 2249 (.leaf 20291264212472256526 20291264263754925737)
  (.leaf 20300412466519704589 20300412517937065097) ) (.node 2251
  (.leaf 20309561131906184549 20309561183458567822) (.leaf 20318710209711878939 20318710261399617275) ) ) )
  (.node 2255 (.node 2253 (.leaf 20327859701019628677 20327859752843055207) (.node 2254
  (.leaf 20337009606914939724 20337009658874388413) (.leaf 20346159928485989760 20346159980581795409) ) )
  (.node 2257 (.node 2256 (.leaf 20355310666823634878 20355310719056133128)
  (.leaf 20364461823021416296 20364461875390943629) ) (.node 2258
  (.leaf 20373613398175567092 20373613450682460834) (.leaf 20382765393385018953 20382765446029617276) ) ) ) )
  ) ) ) (.node 2313 (.node 2286 (.node 2272 (.node 2265 (.node 2262 (.node 2260
  (.leaf 20391917809751408945 20391917862534050870) (.node 2261
  (.leaf 20401070648379086302 20401070701300111701) (.leaf 20410223910375119235 20410223963434868833) ) )
  (.node 2263 (.leaf 20419377596849301757 20419377650048117135) (.node 2264
  (.leaf 20428531708914160532 20428531762252384129) (.leaf 20437686247684961737 20437686301162936854) ) ) )
  (.node 2268 (.node 2266 (.leaf 20446841214279717951 20446841267897788750) (.node 2267
  (.leaf 20455996609819195055 20455996663577706564) (.leaf 20465152435426919158 20465152489326217274) ) )
  (.node 2270 (.node 2269 (.leaf 20474308692229183540 20474308746269615029)
  (.leaf 20483465381355055613 20483465435536968114) ) (.node 2271
  (.leaf 20492622503936383905 20492622558260125933) (.leaf 20501780061107805061 20501780115573726008) ) ) ) )
  (.node 2279 (.node 2275 (.node 2273 (.leaf 20510938054006750865 20510938108615201003) (.node 2274
  (.leaf 20520096483773455281 20520096538524785766) (.leaf 20529255351550961515 20529255406445524387) ) )
  (.node 2277 (.node 2276 (.leaf 20538414658485129096 20538414713523277282)
  (.leaf 20547574405724640976 20547574460906728294) ) (.node 2278
  (.leaf 20556734594421010654 20556734649747391815) (.leaf 20565895225728589314 20565895281199619925) ) ) )
  (.node 2282 (.node 2280 (.leaf 20575056300804572991 20575056356420609555) (.node 2281
  (.leaf 20584217820809009750 20584217876570409670) (.leaf 20593379786904806887 20593379842811928471) ) )
  (.node 2284 (.node 2283 (.leaf 20602542200257738156 20602542256310940615)
  (.leaf 20611705062036451008 20611705118236094462) ) (.node 2285
  (.leaf 20620868373412473856 20620868429758919337) (.leaf 20630032135560223361 20630032192053832812) ) ) ) )
  ) (.node 2299 (.node 2292 (.node 2289 (.node 2287 (.leaf 20639196349657011735 20639196406298148015)
  (.node 2288 (.leaf 20648361016883054066 20648361073672080953)
  (.leaf 20657526138421475667 20657526195358757860) ) ) (.node 2290
  (.leaf 20666691715458319441 20666691772544222562) (.node 2291
  (.leaf 20675857749182553271 20675857806417443869) (.leaf 20685024240786077427 20685024298170322979) ) ) )
  (.node 2295 (.node 2293 (.leaf 20694191191463732000 20694191248997700915) (.node 2294
  (.leaf 20703358602413304349 20703358660097365970) (.leaf 20712526474835536578 20712526532670061184) ) )
  (.node 2297 (.node 2296 (.leaf 20721694809934133027 20721694867919491836)
  (.leaf 20730863608915767787 20730863667052332961) ) (.node 2298
  (.leaf 20740032872990092241 20740032931278236885) (.leaf 20749202603369742617 20749202661809840785) ) ) ) )
  (.node 2306 (.node 2302 (.node 2300 (.leaf 20758372801270347571 20758372859862774266) (.node 2301
  (.leaf 20767543467910535788 20767543526655666967) (.leaf 20776714604511943605 20776714663410156179) ) )
  (.node 2304 (.node 2303 (.leaf 20785886212299222654 20785886271350894494)
  (.leaf 20795058292500047533 20795058351705557470) ) (.node 2305
  (.leaf 20804230846345123491 20804230905704851320) (.leaf 20813403875068194140 20813403934582520623) ) ) )
  (.node 2309 (.node 2307 (.leaf 20822577379906049188 20822577439575356056) (.node 2308
  (.leaf 20831751362098532194 20831751421923202151) (.leaf 20840925822888548345 20840925882868965069) ) )
  (.node 2311 (.node 2310 (.leaf 20850100763522072255 20850100823658620402)
  (.leaf 20859276185248155788 20859276245541220994) ) (.node 2312
  (.leaf 20868452089318935900 20868452149768904785) (.leaf 20877628476989642507 20877628537596902677) ) ) ) )
  ) ) (.node 2340 (.node 2326 (.node 2319 (.node 2316 (.node 2314
  (.leaf 20886805349518606376 20886805410283546426) (.node 2315
  (.leaf 20895982708167267035 20895982769090276552) (.leaf 20905160554200180707 20905160615281650273) ) )
  (.node 2317 (.leaf 20914338888885028270 20914338950125349464) (.node 2318
  (.leaf 20923517713492623235 20923517774892188636) (.leaf 20932697029296919752 20932697090856122943) ) ) )
  (.node 2322 (.node 2320 (.leaf 20941876837575020633 20941876899294256203) (.node 2321
  (.leaf 20951057139607185405 20951057201486848951) (.leaf 20960237936676838380 20960237998717326512) ) )
  (.node 2324 (.node 2323 (.leaf 20969419230070576752 20969419292272287096)
  (.leaf 20978601021078178717 20978601083441509916) ) (.node 2325
  (.leaf 20987783310992611616 20987783373517963333) (.leaf 20996966101110040099 20996966163797813022) ) ) ) )
  (.node 2333 (.node 2329 (.node 2327 (.leaf 21006149392729834317 21006149455580430159) (.node 2328
  (.leaf 21015333187154578134 21015333250168399640) (.leaf 21024517485690077366 21024517548867528312) ) )
  (.node 2331 (.node 2330 (.leaf 21033702289645368041 21033702352986853239)
  (.leaf 21042887600332724683 21042887663838649984) ) (.node 2332
  (.leaf 21052073419067668623 21052073482738440919) (.leaf 21061259747168976330 21061259811005003558) ) ) )
  (.node 2336 (.node 2334 (.leaf 21070446585958687770 21070446649960378914) (.node 2335
  (.leaf 21079633936762114785 21079634000929879880) (.leaf 21088821800907849501 21088821865242099636) ) )
  (.node 2338 (.node 2337 (.leaf 21098010179727772757 21098010244228920077)
  (.leaf 21107199074557062558 21107199139225520269) ) (.node 2339
  (.leaf 21116388486734202557 21116388551570384927) (.leaf 21125578417600990555 21125578482605312920) ) ) ) )
  ) (.node 2353 (.node 2346 (.node 2343 (.node 2341 (.leaf 21134768868502547034 21134768933675425797)
  (.node 2342 (.leaf 21143959840787323706 21143959906129176343)
  (.leaf 21153151335807112092 21153151401318357154) ) ) (.node 2344
  (.leaf 21162343354917052126 21162343420598109243) (.node 2345
  (.leaf 21171535899475640783 21171535965326930666) (.leaf 21180728970844740730 21180729036866685176) ) ) )
  (.node 2349 (.node 2347 (.leaf 21189922570389589007 21189922636582610901) (.node 2348
  (.leaf 21199116699478805730 21199116765843329047) (.leaf 21208311359484402818 21208311426020852628) ) )
  (.node 2351 (.node 2350 (.leaf 21217506551781792750 21217506618490595220)
  (.leaf 21226702277749797344 21226702344631379741) ) (.node 2352
  (.leaf 21235898538770656562 21235898605825447258) (.leaf 21245095336230037342 21245095403458465816) ) ) ) )
  (.node 2360 (.node 2356 (.node 2354 (.leaf 21254292671517042456 21254292738919539297) (.node 2355
  (.leaf 21263490546024219391 21263490613601216302) (.leaf 21272688961147569260 21272689028899499061) ) )
  (.node 2358 (.node 2357 (.leaf 21281887918286555737 21281887986213852368)
  (.leaf 21291087418844114016 21291087486947212541) ) (.node 2359
  (.leaf 21300287464226659803 21300287532505996411) (.leaf 21309488055844098324 21309488124300110336) ) ) )
  (.node 2363 (.node 2361 (.leaf 21318689195109833371 21318689263742959241) (.node 2362
  (.leaf 21327890883440776365 21327890952251455683) (.leaf 21337093122257355451 21337093191246028947) ) )
  (.node 2365 (.node 2364 (.leaf 21346295912983524618 21346295982150634165)
  (.leaf 21355499257046772845 21355499326392761464) ) (.node 2366
  (.leaf 21364703155878133276 21364703225403445138) (.leaf 21373907610912192421 21373907680617272849) ) ) ) )
  ) ) ) ) (.node 2475 (.node 2421 (.node 2394 (.node 2380 (.node 2373 (.node 2370 (.node 2368
  (.leaf 21383112623587099382 21383112693472394857) (.node 2369
  (.leaf 21392318195344575109 21392318265410533273) (.leaf 21401524327629921683 21401524397876991340) ) )
  (.node 2371 (.leaf 21410731021892031624 21410731092320662746) (.node 2372
  (.leaf 21419938279583397230 21419938350194040959) (.leaf 21429146102160119938 21429146172953228591) ) ) )
  (.node 2376 (.node 2374 (.leaf 21438354491081919721 21438354562057946791) (.node 2375
  (.leaf 21447563447812144503 21447563518971544665) (.leaf 21456772973817779609 21456773045161008723) ) )
  (.node 2378 (.node 2377 (.leaf 21465983070569457241 21465983142096972354)
  (.leaf 21475193739541465981 21475193811253725332) ) (.node 2379
  (.leaf 21484404982211760321 21484405054109223344) (.leaf 21493616800061970226 21493616872145097553) ) ) ) )
  (.node 2387 (.node 2383 (.node 2381 (.leaf 21502829194577410719 21502829266846664184) (.node 2382
  (.leaf 21512042167247091498 21512042239702934141) (.leaf 21521255719563726584 21521255792206622654) ) )
  (.node 2385 (.node 2384 (.leaf 21530469853023743990 21530469925854158948)
  (.leaf 21539684569127295425 21539684642145695950) ) (.node 2386
  (.leaf 21548899869378266027 21548899942585120017) (.leaf 21558115755284284120 21558115828680060697) ) ) )
  (.node 2390 (.node 2388 (.leaf 21567332228356731003 21567332301941900516) (.node 2389
  (.leaf 21576549290110750770 21576549363885784799) (.leaf 21585766942065260155 21585767016030631514) ) )
  (.node 2392 (.node 2391 (.leaf 21594985185742958408 21594985259899141150)
  (.leaf 21604204022670337202 21604204097017806621) ) (.node 2393
  (.leaf 21613423454377690568 21613423528916923204) (.leaf 21622643482399124859 21622643557130598502) ) ) ) )
  ) (.node 2407 (.node 2400 (.node 2397 (.node 2395 (.leaf 21631864108272568744 21631864183196762436)
  (.node 2396 (.leaf 21641085333539783233 21641085408657177273)
  (.leaf 21650307159746371731 21650307235057447678) ) ) (.node 2398
  (.leaf 21659529588441790120 21659529663947030798) (.node 2399
  (.leaf 21668752621179356876 21668752696879246377) (.leaf 21677976259516263211 21677976335411286898) ) ) )
  (.node 2403 (.node 2401 (.leaf 21687200505013583248 21687200581104227761) (.node 2402
  (.leaf 21696425359236284227 21696425435523037484) (.leaf 21705650823753236738 21705650900236587942) ) )
  (.node 2405 (.node 2404 (.leaf 21714876900137224991 21714876976817664630)
  (.leaf 21724103589964957107 21724103666842976962) ) (.node 2406
  (.leaf 21733330894817075451 21733330971893168597) (.leaf 21742558816278166987 21742558893552827797) ) ) ) )
  (.node 2414 (.node 2410 (.node 2408 (.leaf 21751787355936773669 21751787433410497819) (.node 2409
  (.leaf 21761016515385402861 21761016593058687333) (.leaf 21770246296220537789 21770246374093880876) ) )
  (.node 2412 (.node 2411 (.leaf 21779476700042648023 21779476778116549332)
  (.leaf 21788707728456199994 21788707806731160450) ) (.node 2413
  (.leaf 21797939383069667538 21797939461546189389) (.leaf 21807171665495542475 21807171744174129295) ) ) )
  (.node 2417 (.node 2415 (.leaf 21816404577350345219 21816404656231501912) (.node 2416
  (.leaf 21825638120254635418 21825638199338868223) (.leaf 21834872295833022629 21834872375120839123) ) )
  (.node 2419 (.node 2418 (.leaf 21844107105714177024 21844107185206086125)
  (.leaf 21853342551530840125 21853342631227352099) ) (.node 2420
  (.leaf 21862578634919835579 21862578714821462041) (.leaf 21871815357522079956 21871815437629333876) ) ) ) )
  ) ) (.node 2448 (.node 2434 (.node 2427 (.node 2424 (.node 2422
  (.leaf 21881052720982593588 21881052801295989293) (.node 2423
  (.leaf 21890290726950511434 21890290807470564615) (.leaf 21899529377079093982 21899529457806321697) ) )
  (.node 2425 (.leaf 21908768673025738184 21908768753960658861) (.node 2426
  (.leaf 21918008616451988420 21918008697595121863) (.leaf 21927249209023547500 21927249290375414891) ) ) )
  (.node 2430 (.node 2428 (.leaf 21936490452410287696 21936490533971411601) (.node 2429
  (.leaf 21945732348286261809 21945732430057166182) (.leaf 21954974898329714269 21954974980310924455) ) )
  (.node 2432 (.node 2431 (.leaf 21964218104223092268 21964218186415135007)
  (.leaf 21973461967653056927 21973462050056460361) ) (.node 2433
  (.leaf 21982706490310494498 21982706572925788172) (.leaf 21991951673890527599 21991951756718242467) ) ) ) )
  (.node 2441 (.node 2437 (.node 2435 (.leaf 22001197520092526482 22001197603133194912) (.node 2436
  (.leaf 22010444030620120338 22010444113874276114) (.leaf 22019691207181208634 22019691290649386961) ) )
  (.node 2439 (.node 2438 (.leaf 22028939051487972484 22028939135170709994)
  (.leaf 22038187565256886058 22038187649154720812) ) (.node 2440
  (.leaf 22047436750208728020 22047436834322199515) (.leaf 22056686608068593007 22056686692398242178) ) ) )
  (.node 2444 (.node 2442 (.leaf 22065937140565903140 22065937225112272365) (.node 2443
  (.leaf 22075188349434419568 22075188434198052673) (.leaf 22084440236412254051 22084440321393696315) ) )
  (.node 2446 (.node 2445 (.leaf 22093692803241880576 22093692888441678733)
  (.leaf 22102946051670147010 22102946137088849255) ) (.node 2447
  (.leaf 22112199983448286785 22112200069086442779) (.leaf 22121454600331930623 22121454686190091498) ) ) ) )
  ) (.node 2461 (.node 2454 (.node 2451 (.node 2449 (.leaf 22130709904081118296 22130709990159836657)
  (.node 2450 (.leaf 22139965896460310419 22139965982760140350)
  (.leaf 22149222579238400282 22149222665759897350) ) ) (.node 2452
  (.leaf 22158479954188725717 22158480040932446977) (.node 2453
  (.leaf 22167738023089081000 22167738110055585000) (.leaf 22176996787721728793 22176996874911575578) ) ) )
  (.node 2457 (.node 2455 (.leaf 22186256249873412120 22186256337287163237) (.node 2456
  (.leaf 22195516411335366379 22195516498973584880) (.leaf 22204777273903331393 22204777361766581842) ) )
  (.node 2459 (.node 2458 (.leaf 22214038839377563496 22214038927466411973)
  (.leaf 22223301109562847659 22223301197877861762) ) (.node 2460
  (.leaf 22232564086268509647 22232564174810258501) (.leaf 22241827771308428223 22241827860077482481) ) ) ) )
  (.node 2468 (.node 2464 (.node 2462 (.leaf 22251092166501047379 22251092255497979229) (.node 2463
  (.leaf 22260357273669388613 22260357362894771782) (.leaf 22269623094641063239 22269623184095472997) ) )
  (.node 2466 (.node 2465 (.leaf 22278889631248284736 22278889720932297902)
  (.leaf 22288156885327881136 22288156975242076082) ) (.node 2467
  (.leaf 22297424858721307449 22297424948866264104) (.leaf 22306693553274658126 22306693643650957983) ) ) )
  (.node 2471 (.node 2469 (.leaf 22315962970838679562 22315963061446905682) (.node 2470
  (.leaf 22325233113268782637 22325233204109519652) (.leaf 22334503982425055294 22334504073498889414) ) )
  (.node 2473 (.node 2472 (.leaf 22343775580172275158 22343775671479794175)
  (.leaf 22353047908379922194 22353047999921715487) ) (.node 2474
  (.leaf 22362320968922191401 22362321060698849941) (.leaf 22371594763678005549 22371594855690121905) ) ) ) )
  ) ) ) (.node 2529 (.node 2502 (.node 2488 (.node 2481 (.node 2478 (.node 2476
  (.leaf 22380869294531027955 22380869386779196296) (.node 2477
  (.leaf 22390144563369675294 22390144655854491397) (.leaf 22399420572087130457 22399420664809191710) ) )
  (.node 2479 (.leaf 22408697322581355442 22408697415541260850) (.node 2480
  (.leaf 22417974816755104290 22417974909953454479) (.leaf 22427253056515936056 22427253149953333280) ) ) )
  (.node 2484 (.node 2482 (.leaf 22436532043776227828 22436532137453275972) (.node 2483
  (.leaf 22445811780453187776 22445811874370492362) (.leaf 22455092268468868251 22455092362627036443) ) )
  (.node 2486 (.node 2485 (.leaf 22464373509750178919 22464373604149819529)
  (.leaf 22473655506228899939 22473655600870623430) ) (.node 2487
  (.leaf 22482938259841695180 22482938354726113673) (.leaf 22492221772530125479 22492221867657852757) ) ) ) )
  (.node 2495 (.node 2491 (.node 2489 (.leaf 22501506046240661941 22501506141612313455) (.node 2490
  (.leaf 22510791082924699282 22510791178540892156) (.leaf 22520076884538569211 22520076980399922246) ) )
  (.node 2493 (.node 2492 (.leaf 22529363453043553853 22529363549150687535)
  (.leaf 22538650790405899219 22538650886759435721) ) (.node 2494
  (.leaf 22547938898596828711 22547938995197391901) (.leaf 22557227779592556675 22557227876440772120) ) ) )
  (.node 2498 (.node 2496 (.leaf 22566517435374301994 22566517532470796965) (.node 2497
  (.leaf 22575807867928301722 22575807965273705200) (.leaf 22585099079245824764 22585099176840767444) ) )
  (.node 2500 (.node 2499 (.leaf 22594391071323185594 22594391169168299894)
  (.leaf 22603683846161758023 22603683944257678085) ) (.node 2501
  (.leaf 22612977405767989003 22612977504115350700) (.leaf 22622271752153412477 22622271850752853420) ) ) ) )
  ) (.node 2515 (.node 2508 (.node 2505 (.node 2503 (.leaf 22631566887334663275 22631566986186822816)
  (.node 2504 (.leaf 22640862813333491048 22640862912439010288)
  (.leaf 22650159532176774252 22650159631536296044) ) ) (.node 2506
  (.leaf 22659457045896534171 22659457145510703126) (.node 2507
  (.leaf 22668755356529948985 22668755456399411479) (.leaf 22678054466119367884 22678054566244772063) ) ) )
  (.node 2511 (.node 2509 (.leaf 22687354376712325227 22687354477094321011) (.node 2510
  (.leaf 22696655090361554740 22696655191000793831) (.leaf 22705956609125003766 22705956710022139652) ) )
  (.node 2513 (.node 2512 (.leaf 22715258935065847555 22715259036221535516)
  (.leaf 22724562070252503600 22724562171667400714) ) (.node 2514
  (.leaf 22733866016758646019 22733866118433411167) (.leaf 22743170776663219982 22743170878598513855) ) ) ) )
  (.node 2522 (.node 2518 (.node 2516 (.leaf 22752476352050456184 22752476454246941286) (.node 2517
  (.leaf 22761782745009885360 22761782847468226017) (.leaf 22771089957636352853 22771090060357215216) ) )
  (.node 2520 (.node 2519 (.leaf 22780397992030033222 22780398095014085275)
  (.leaf 22789706850296444897 22789706953544356461) ) (.node 2521
  (.leaf 22799016534546464883 22799016638058907623) (.leaf 22808327046896343508 22808327150673990939) ) ) )
  (.node 2525 (.node 2523 (.leaf 22817638389467719220 22817638493511246712) (.node 2524
  (.leaf 22826950564387633427 22826950668697718211) (.leaf 22836263573788545388 22836263678365866562) ) )
  (.node 2527 (.node 2526 (.leaf 22845577419808347150 22845577524653585685)
  (.leaf 22854892104590378530 22854892209704217276) ) (.node 2528
  (.leaf 22864207630283442150 22864207735666565841) (.leaf 22873523999041818512 22873524104694913774) ) ) ) )
  ) ) (.node 2556 (.node 2542 (.node 2535 (.node 2532 (.node 2530
  (.leaf 22882841213025281128 22882841318949036485) (.node 2531
  (.leaf 22892159274399111696 22892159380594217572) (.leaf 22901478185334115319 22901478291801264049) ) )
  (.node 2533 (.leaf 22910797948006635782 22910798054746521616) (.node 2534
  (.leaf 22920118564598570869 22920118671611889978) (.leaf 22929440037297387735 22929440144584838217) ) ) )
  (.node 2538 (.node 2536 (.leaf 22938762368296138321 22938762475858420207) (.node 2537
  (.leaf 22948085559793474823 22948085667631290085) (.leaf 22957409613993665210 22957409722107717765) ) )
  (.node 2540 (.node 2539 (.leaf 22966734533106608788 22966734641497604504)
  (.leaf 22976060319347851817 22976060428016498521) ) (.node 2541
  (.leaf 22985386974938603176 22985387083885610660) (.leaf 22994714502105750079 22994714611331830105) ) ) ) )
  (.node 2549 (.node 2545 (.node 2543 (.leaf 23004042903081873842 23004043012587740149) (.node 2544
  (.leaf 23013372180105265698 23013372289891634008) (.leaf 23022702335419942664 23022702445487530690) ) )
  (.node 2547 (.node 2546 (.leaf 23032033371275663459 23032033481625190910)
  (.leaf 23041365289927944475 23041365400560133062) ) (.node 2548
  (.leaf 23050698093638075795 23050698204553649237) (.leaf 23060031784673137263 23060031895872821296) ) ) )
  (.node 2552 (.node 2550 (.leaf 23069366365306014609 23069366476790536991) (.node 2551
  (.leaf 23078701837815415625 23078701949585506140) (.leaf 23088038204485886387 23088038316542276856) ) )
  (.node 2554 (.node 2553 (.leaf 23097375467607827538 23097375579951251823)
  (.leaf 23106713629477510618 23106713742108704628) ) (.node 2555
  (.leaf 23116052692397094446 23116052805316796145) (.leaf 23125392658674641558 23125392771883590972) ) ) ) )
  ) (.node 2569 (.node 2562 (.node 2559 (.node 2557 (.leaf 23134733530624134696 23134733644123073918)
  (.node 2558 (.leaf 23144075310565493350 23144075424355166547)
  (.leaf 23153418000824590353 23153418114905743774) ) ) (.node 2560
  (.leaf 23162761603733268531 23162761718106650513) (.node 2561
  (.leaf 23172106121629357407 23172106236295718380) (.leaf 23181451556856689954 23181451671816782451) ) ) )
  (.node 2565 (.node 2563 (.leaf 23190797911765119411 23190798027019698073) (.node 2564
  (.leaf 23200145188710536144 23200145304260357726) (.leaf 23209493390054884568 23209493505900707947) ) )
  (.node 2567 (.node 2566 (.leaf 23218842518166180120 23218842634308766303)
  (.leaf 23228192575418526290 23228192691858638419) ) (.node 2568
  (.leaf 23237543564192131705 23237543680930535063) (.leaf 23246895486873327267 23246895603910789288) ) ) ) )
  (.node 2576 (.node 2572 (.node 2570 (.leaf 23256248345854583351 23256248463191873625) (.node 2571
  (.leaf 23265602143534527055 23265602261172417335) (.leaf 23274956882317959507 23274957000257223717) ) )
  (.node 2574 (.node 2573 (.leaf 23284312564615873228 23284312682857287470)
  (.leaf 23293669192845469554 23293669311389812113) ) (.node 2575
  (.leaf 23303026769430176109 23303026888278227462) (.leaf 23312385296799664340 23312385415952207163) ) ) )
  (.node 2579 (.node 2577 (.leaf 23321744777389867106 23321744896847686282) (.node 2578
  (.leaf 23331105213642996328 23331105333406878952) (.leaf 23340466608007560690 23340466728078296078) ) )
  (.node 2581 (.node 2580 (.leaf 23349828962938383405 23349829083316763100)
  (.leaf 23359192280896620034 23359192401583437813) ) (.node 2582
  (.leaf 23368556564349776363 23368556685345828247) (.leaf 23377921815771726343 23377921937077810601) ) ) ) )
  ) ) ) ) ) ) (.node 3014 (.node 2798 (.node 2690 (.node 2636 (.node 2609 (.node 2596 (.node 2589 (.node 2586
  (.node 2584 (.leaf 23387288037642730083 23387288159259647241) (.node 2585
  (.leaf 23396655232449451905 23396655354378004753) (.leaf 23406023402684978458 23406023524925972058) ) )
  (.node 2587 (.leaf 23415392550848836889 23415392673403078581) (.node 2588
  (.leaf 23424762679447013075 23424762802315312487) (.leaf 23434133790991969915 23434133914175138969) ) ) )
  (.node 2592 (.node 2590 (.leaf 23443505888002665683 23443506011501518601) (.node 2591
  (.leaf 23452878973004572437 23452879096819925751) (.leaf 23462253048529694493 23462253172662367050) ) )
  (.node 2594 (.node 2593 (.leaf 23471628117116586955 23471628241567399928)
  (.leaf 23481004181310374311 23481004306080151204) ) (.node 2595
  (.leaf 23490381243662769085 23490381368752335742) (.leaf 23499759306732090556 23499759432142275168) ) ) ) )
  (.node 2602 (.node 2599 (.node 2597 (.leaf 23509138373083283531 23509138498814916644) (.node 2598
  (.leaf 23518518445287937188 23518518571341851710) (.leaf 23527899525924303974 23527899652301335183) ) )
  (.node 2600 (.leaf 23537281617577318569 23537281744278304122) (.node 2601
  (.leaf 23546664722838616912 23546664849864396852) (.leaf 23556048844306555288 23556048971657972052) ) ) )
  (.node 2605 (.node 2603 (.leaf 23565433984586229482 23565434112264127908) (.node 2604
  (.leaf 23574820146289493990 23574820274294721327) (.leaf 23584207332034981300 23584207460368387214) ) )
  (.node 2607 (.node 2606 (.leaf 23593595544448121231 23593595673110557814)
  (.leaf 23602984786161160340 23602984915153482117) ) (.node 2608
  (.leaf 23612375059813181390 23612375189136245328) (.leaf 23621766368050122886 23621766497704788402) ) ) ) )
  ) (.node 2622 (.node 2615 (.node 2612 (.node 2610 (.leaf 23631158713524798673 23631158843511927641)
  (.node 2611 (.leaf 23640552098896917597 23640552229217374359)
  (.leaf 23649946526833103237 23649946657487754608) ) ) (.node 2613
  (.leaf 23659342000006913698 23659342130996628976) (.node 2614
  (.leaf 23668738521098861470 23668738652424512443) (.leaf 23678136092796433355 23678136224458894310) ) ) )
  (.node 2618 (.node 2616 (.leaf 23687534717794110456 23687534849794258188) (.node 2617
  (.leaf 23696934398793388239 23696934531132102058) (.leaf 23706335138502796654 23706335271180958395) ) )
  (.node 2620 (.node 2619 (.leaf 23715736939637920330 23715737072656414359)
  (.leaf 23725139804921418832 23725139938281132056) ) (.node 2621
  (.leaf 23734543737083046988 23734543870784868864) (.leaf 23743948738859675283 23743948872904497825) ) ) ) )
  (.node 2629 (.node 2625 (.node 2623 (.leaf 23753354812995310320 23753354947384028109) (.node 2624
  (.leaf 23762761962241115353 23762762096974625544) (.leaf 23772170189355430883 23772170324434633216) ) )
  (.node 2627 (.node 2626 (.leaf 23781579497103795328 23781579632529592133)
  (.leaf 23790989888258965756 23790990024032261965) ) (.node 2628
  (.leaf 23800401365600938695 23800401501722641849) (.leaf 23809813931916971005 23809814068387991263) ) ) )
  (.node 2632 (.node 2630 (.leaf 23819227590001600826 23819227726822850974) (.node 2631
  (.leaf 23828642342656668591 23828642479829064051) (.leaf 23838058192691338113 23838058330215796952) ) )
  (.node 2634 (.node 2633 (.leaf 23847475142922117741 23847475280799560679)
  (.leaf 23856893196172881588 23856893334404232007) ) (.node 2635
  (.leaf 23866312355274890829 23866312493861074783) (.leaf 23875732623066815071 23875732762008761293) ) ) ) )
  ) ) (.node 2663 (.node 2649 (.node 2642 (.node 2639 (.node 2637
  (.leaf 23885154002394753794 23885154141693393707) (.node 2638
  (.leaf 23894576496112257866 23894576635768525591) (.leaf 23904000107080351128 23904000247095183494) ) )
  (.node 2640 (.leaf 23913424838167552055 23913424978541888606) (.node 2641
  (.leaf 23922850692249895484 23922850832984678490) (.leaf 23932277672210954421 23932277813307128888) ) ) )
  (.node 2645 (.node 2643 (.leaf 23941705780941861920 23941705922400375597) (.node 2644
  (.leaf 23951135021341333032 23951135163163136422) (.leaf 23960565396315686835 23960565538501733204) ) )
  (.node 2647 (.node 2646 (.leaf 23969996908778868532 23969997051330113916)
  (.leaf 23979429561652471625 23979429704569874842) ) (.node 2648
  (.leaf 23988863357865760167 23988863501150282826) (.leaf 23998298300355691086 23998298444008297596) ) ) ) )
  (.node 2656 (.node 2652 (.node 2650 (.leaf 24007734392066936586 24007734536088594166) (.node 2651
  (.leaf 24017171635951906623 24017171780343585310) (.leaf 24026610034970771458 24026610179733444118) ) )
  (.node 2654 (.node 2653 (.leaf 24036049592091484285 24036049737226126622)
  (.leaf 24045490310289803938 24045490455797394504) ) (.node 2655
  (.leaf 24054932192549317671 24054932338430837876) (.leaf 24064375241861464022 24064375388117898143) ) ) )
  (.node 2659 (.node 2657 (.leaf 24073819461225555746 24073819607857890937) (.node 2658
  (.leaf 24083264853648802835 24083265000658029135) (.leaf 24092711422146335607 24092711569533445953) ) )
  (.node 2661 (.node 2660 (.leaf 24102159169741227881 24102159317507218117)
  (.leaf 24111608099464520228 24111608247610389113) ) (.node 2662
  (.leaf 24121058214355243300 24121058362881992521) (.leaf 24130509517460441241 24130509666369075419) ) ) ) )
  ) (.node 2676 (.node 2669 (.node 2666 (.node 2664 (.leaf 24139962011835195175 24139962161126721879)
  (.node 2665 (.leaf 24149415700542646777 24149415850218076531)
  (.leaf 24158870586654021922 24158870736714368217) ) ) (.node 2667
  (.leaf 24168326673248654416 24168326823694933719) (.node 2668
  (.leaf 24177783963414009808 24177784114247241573) (.leaf 24187242460245709283 24187242611466915961) ) ) )
  (.node 2672 (.node 2670 (.leaf 24196702166847553637 24196702318457760685) (.node 2671
  (.leaf 24206163086331547333 24206163238331783227) (.leaf 24215625221817922642 24215625374209218885) ) )
  (.node 2674 (.node 2673 (.leaf 24225088576435163864 24225088729218554996)
  (.leaf 24234553153320031632 24234553306496555244) ) (.node 2675
  (.leaf 24244018955617587303 24244019109188284043) (.leaf 24253485986481217427 24253486140447131014) ) ) ) )
  (.node 2683 (.node 2679 (.node 2677 (.leaf 24262954249072658306 24262954403434835538) (.node 2678
  (.leaf 24272423746562020632 24272423901321511397) (.leaf 24281894482127814213 24281894637285671502) ) )
  (.node 2681 (.node 2680 (.leaf 24291366458956972784 24291366614514252698)
  (.leaf 24300839680244878900 24300839836202640665) ) (.node 2682
  (.leaf 24310314149195388921 24310314305554694894) (.leaf 24319789869020858076 24319790025782773760) ) ) )
  (.node 2686 (.node 2684 (.leaf 24329266842942165619 24329267000107759671) (.node 2685
  (.leaf 24338745074188740067 24338745231759084310) (.leaf 24348224565998584530 24348224723974753965) ) )
  (.node 2688 (.node 2687 (.leaf 24357705321618302125 24357705480001374939)
  (.leaf 24367187344303121478 24367187503094179059) ) (.node 2689
  (.leaf 24376670637316922317 24376670796517049261) (.leaf 24386155203932261150 24386155363542545275) ) ) ) )
  ) ) ) (.node 2744 (.node 2717 (.node 2703 (.node 2696 (.node 2693 (.node 2691
  (.leaf 24395641047430397032 24395641207451929389) (.node 2692
  (.leaf 24405128171101317427 24405128331535192309) (.leaf 24414616578243764151 24414616739091079106) ) )
  (.node 2694 (.leaf 24424106272165259410 24424106433427115252) (.node 2695
  (.leaf 24433597256182131930 24433597417859632750) (.leaf 24443089533619543172 24443089695713796350) ) ) )
  (.node 2699 (.node 2697 (.leaf 24452583107811513642 24452583270323629858) (.node 2698
  (.leaf 24462077982100949293 24462078145032042538) (.leaf 24471574159839668016 24471574323190855605) ) )
  (.node 2701 (.node 2700 (.leaf 24481071644388426225 24481071808160828808)
  (.leaf 24490570439116945535 24490570603311687107) ) (.node 2702
  (.leaf 24500070547403939530 24500070712022147444) (.leaf 24509571972637140628 24509572137679945607) ) ) ) )
  (.node 2710 (.node 2706 (.node 2704 (.leaf 24519074718213327037 24519074883681863186) (.node 2705
  (.leaf 24528578787538349807 24528578953433754624) (.leaf 24538084184027159974 24538084350350574362) ) )
  (.node 2708 (.node 2707 (.leaf 24547590911103835803 24547591077856404081)
  (.leaf 24557098972201610120 24557099139384480037) ) (.node 2709
  (.leaf 24566608370762897746 24566608538377220491) (.leaf 24576119110239323021 24576119278286253237) ) ) )
  (.node 2713 (.node 2711 (.leaf 24585631194091747431 24585631362572443225) (.node 2712
  (.leaf 24595144625790297326 24595144794705920282) (.leaf 24604659408814391738 24604659578166106929) ) )
  (.node 2715 (.node 2714 (.leaf 24614175546652770294 24614175716441746296)
  (.leaf 24623693042803521233 24623693213030930136) ) (.node 2716
  (.leaf 24633211900774109514 24633212071441126933) (.leaf 24642732124081405026 24642732295189210116) ) ) ) )
  ) (.node 2730 (.node 2723 (.node 2720 (.node 2718 (.leaf 24652253716251710900 24652253887801486366)
  (.node 2719 (.leaf 24661776680820791914 24661776852813724025)
  (.leaf 24671301021333903006 24671301193771181606) ) ) (.node 2721
  (.leaf 24680826741345817878 24680826914228636402) (.node 2722
  (.leaf 24690353844420857711 24690354017750413194) (.leaf 24699882334132919974 24699882507910413065) ) ) )
  (.node 2726 (.node 2724 (.leaf 24709412214065507336 24709412388292142311) (.node 2725
  (.leaf 24718943487811756683 24718943662488741458) (.leaf 24728476158974468233 24728476334103014377) ) )
  (.node 2728 (.node 2727 (.leaf 24738010231166134759 24738010406747457505)
  (.leaf 24747545708008970910 24747545884044289171) ) (.node 2729
  (.leaf 24757082593134942641 24757082769625479020) (.leaf 24766620890185796743 24766621067132777548) ) ) ) )
  (.node 2737 (.node 2733 (.node 2731 (.leaf 24776160602813090479 24776160780217745737) (.node 2732
  (.leaf 24785701734678221327 24785701912541784794) (.leaf 24795244289452456825 24795244467776166002) ) )
  (.node 2735 (.node 2734 (.leaf 24804788270816964525 24804788449602060670)
  (.leaf 24814333682462842051 24814333861710570194) ) (.node 2736
  (.leaf 24823880528091147266 24823880707802756220) (.leaf 24833428811412928544 24833428991589670920) ) ) )
  (.node 2740 (.node 2738 (.leaf 24842978536149255153 24842978716792387372) (.node 2739
  (.leaf 24852529706031247741 24852529887142030049) (.leaf 24862082324800108935 24862082506379805417) ) )
  (.node 2742 (.node 2741 (.leaf 24871636396207154049 24871636578257032642)
  (.leaf 24881191924013841898 24881192106535174405) ) (.node 2743
  (.leaf 24890748911991805726 24890749094985867829) (.leaf 24900307363922884241 24900307547390955516) ) ) ) )
  ) ) (.node 2771 (.node 2757 (.node 2750 (.node 2747 (.node 2745
  (.leaf 24909867283599152764 24909867467542516694) (.node 2746
  (.leaf 24919428674822954486 24919428859242898475) (.leaf 24928991541406931840 24928991726304747228) ) )
  (.node 2748 (.leaf 24938555887174057984 24938556072551040060) (.node 2749
  (.leaf 24948121715957668395 24948121901815116412) (.leaf 24957689031601492580 24957689217940709769) ) ) )
  (.node 2753 (.node 2751 (.leaf 24967257837959685897 24967258024781979480) (.node 2752
  (.leaf 24976828138896861493 24976828326203542699) (.leaf 24986399938288122354 24986400126080506433) ) )
  (.node 2755 (.node 2754 (.leaf 24995973240019093473 24995973428298499710)
  (.leaf 25005548047985954130 25005548236753705860) ) (.node 2756
  (.leaf 25015124366095470294 25015124555352894916) (.leaf 25024702198265027134 25024702388013456127) ) ) ) )
  (.node 2764 (.node 2760 (.node 2758 (.leaf 25034281548422661654 25034281738663430589) (.node 2759
  (.leaf 25043862420507095440 25043862611241543998) (.leaf 25053444818467767529 25053445009697239514) ) )
  (.node 2762 (.node 2761 (.leaf 25063028746264867396 25063028937990710750)
  (.leaf 25072614207869368058 25072614400092934876) ) (.node 2763
  (.leaf 25082201207263059300 25082201399985705845) (.leaf 25091789748438581019 25091789941661667736) ) ) )
  (.node 2767 (.node 2765 (.leaf 25101379835399456689 25101380029124348223) (.node 2766
  (.leaf 25110971472160126950 25110971666388192159) (.leaf 25120564662745983314 25120564857478595286) ) )
  (.node 2769 (.node 2768 (.leaf 25130159411193401997 25130159606431938063)
  (.leaf 25139755721549777872 25139755917295619623) ) (.node 2770
  (.leaf 25149353597873558545 25149353794128091846) (.leaf 25158953044234278555 25158953240998893562) ) ) ) )
  ) (.node 2784 (.node 2777 (.node 2774 (.node 2772 (.leaf 25168554064712593698 25168554261988684874)
  (.node 2773 (.leaf 25178156663400315476 25178156861189281605)
  (.leaf 25187760844400445673 25187761042703689876) ) ) (.node 2775
  (.leaf 25197366611827211052 25197366810646140804) (.node 2776
  (.leaf 25206973969806098185 25206974169142125330) (.leaf 25216582922473888404 25216583122328429172) ) ) )
  (.node 2780 (.node 2778 (.leaf 25226193473978692883 25226193674353167904) (.node 2779
  (.leaf 25235805628479987846 25235805829375822167) (.leaf 25245419390148649906 25245419591567273008) ) )
  (.node 2782 (.node 2781 (.leaf 25255034763166991529 25255034965109837343)
  (.leaf 25264651751728796633 25264651954197303555) ) (.node 2783
  (.leaf 25274270360039356313 25274270563034967221) (.leaf 25283890592315504697 25283890795839666968) ) ) ) )
  (.node 2791 (.node 2787 (.node 2785 (.leaf 25293512452785654937 25293512656839820462) (.node 2786
  (.leaf 25303135945689835326 25303136150275460529) (.leaf 25312761075279725554 25312761280398271407) ) )
  (.node 2789 (.node 2788 (.leaf 25322387845818693093 25322388051471625132)
  (.leaf 25332016261581829715 25332016467770618058) ) (.node 2790
  (.leaf 25341646326855988146 25341646533582107510) (.leaf 25351278045939818856 25351278253204748573) ) ) )
  (.node 2794 (.node 2792 (.leaf 25360911423143806980 25360911630949031016) (.node 2793
  (.leaf 25370546462790309381 25370546671137316349) (.leaf 25380183169213591843 25380183378103875024) ) )
  (.node 2796 (.node 2795 (.leaf 25389821546759866405 25389821756194923764)
  (.leaf 25399461599787328833 25399461809768663035) ) (.node 2797
  (.leaf 25409103332666196227 25409103543195314657) (.leaf 25418746749778744773 25418746960857159551) ) ) ) )
  ) ) ) ) (.node 2906 (.node 2852 (.node 2825 (.node 2811 (.node 2804 (.node 2801 (.node 2799
  (.leaf 25428391855519347626 25428392067148575626) (.node 2800
  (.leaf 25438038654294512940 25438038866476075806) (.leaf 25447687150522922036 25447687363258346202) ) )
  (.node 2802 (.leaf 25457337348635467712 25457337561926284418) (.node 2803
  (.leaf 25466989253075292694 25466989466923038004) (.leaf 25476642868297828230 25476643082704043051) ) ) )
  (.node 2807 (.node 2805 (.leaf 25486298198770832829 25486298413737062927) (.node 2806
  (.leaf 25495955248974431139 25495955464502227159) (.leaf 25505614023401152976 25505614239492070459) ) )
  (.node 2809 (.node 2808 (.leaf 25515274526555972492 25515274743211571894)
  (.leaf 25524936762956347493 25524936980178194202) ) (.node 2810
  (.leaf 25534600737132258900 25534600954921923255) (.leaf 25544266453626250359 25544266671985307669) ) ) ) )
  (.node 2818 (.node 2814 (.node 2812 (.leaf 25553933916993467999 25553934135923498562) (.node 2813
  (.leaf 25563603131801700338 25563603351304289458) (.leaf 25573274102631418334 25573274322708156341) ) )
  (.node 2816 (.node 2815 (.leaf 25582946834075815594 25582947054728297861)
  (.leaf 25592621330740848723 25592621551970675687) ) (.node 2817
  (.leaf 25602297597245277832 25602297819054055012) (.leaf 25611975638220707193 25611975860610045210) ) ) )
  (.node 2821 (.node 2819 (.leaf 25621655458311626050 25621655681283140644) (.node 2820
  (.leaf 25631337062175449579 25631337285730761629) (.leaf 25641020454482560002 25641020678623295546) ) )
  (.node 2823 (.node 2822 (.leaf 25650705639916347858 25650705864644138113)
  (.leaf 25660392623173253427 25660392848489734808) ) (.node 2824
  (.leaf 25670081408962808311 25670081634869622448) (.leaf 25679772002007677168 25679772228506470929) ) ) ) )
  ) (.node 2838 (.node 2831 (.node 2828 (.node 2826 (.leaf 25689464407043699606 25689464634136125115)
  (.node 2827 (.leaf 25699158628819932235 25699158856507646892)
  (.leaf 25708854672098690875 25708854900383357375) ) ) (.node 2829
  (.leaf 25718552541655592923 25718552770538879279) (.node 2830
  (.leaf 25728252242279599885 25728252471763179445) (.leaf 25737953778773060060 25737954008858611528) ) ) )
  (.node 2834 (.node 2832 (.leaf 25747657155951751393 25747657386640958850) (.node 2833
  (.leaf 25757362378644924485 25757362609939477409) (.leaf 25767069451695345768 25767069683596939053) ) )
  (.node 2836 (.node 2835 (.leaf 25776778379959340843 25776778612469674821)
  (.leaf 25786489168306837980 25786489401427618442) ) (.node 2837
  (.leaf 25796201821621411786 25796202055354350002) (.leaf 25805916344800327037 25805916579147139777) ) ) ) )
  (.node 2845 (.node 2841 (.node 2839 (.leaf 25815632742754582678 25815632977716992232) (.node 2840
  (.leaf 25825351020408955984 25825351255988690185) (.leaf 25835071182702046899 25835071418900839141) ) )
  (.node 2843 (.node 2842 (.leaf 25844793234586322533 25844793471405911794)
  (.leaf 25854517181028161835 25854517418470292699) ) (.node 2844
  (.leaf 25864243027007900435 25864243265074323112) (.leaf 25873970777519875656 25873971016212346004) ) ) )
  (.node 2848 (.node 2846 (.leaf 25883700437572471695 25883700676892751242) (.node 2847
  (.leaf 25893432012188164982 25893432252138020946) (.leaf 25903165506403569707 25903165746984775021) ) )
  (.node 2850 (.node 2849 (.leaf 25912900925269483525 25912901166483816855)
  (.leaf 25922638273850933432 25922638515700179201) ) (.node 2851
  (.leaf 25932377557227221819 25932377799713170228) (.leaf 25942118780491972701 25942119023616419753) ) ) ) )
  ) ) (.node 2879 (.node 2865 (.node 2858 (.node 2855 (.node 2853
  (.leaf 25951861948753178124 25951862192517925644) (.node 2854
  (.leaf 25961607067133244749 25961607311540100408) (.leaf 25971354140769040616 25971354385819817953) ) )
  (.node 2856 (.leaf 25981103174811942085 25981103420508460529) (.node 2857
  (.leaf 25990854174427880961 25990854420771965854) (.leaf 26000607144797391796 26000607391790874416) ) ) )
  (.node 2861 (.node 2859 (.leaf 26010362091115659377 26010362338760376960) (.node 2860
  (.leaf 26020119018592566392 26020119266890362156) (.leaf 26029877932452741285 26029878181405464453) ) )
  (.node 2863 (.node 2862 (.leaf 26039638837935606293 26039639087545112115)
  (.leaf 26049401740295425664 26049401990563575442) ) (.node 2864
  (.leaf 26059166644801354071 26059166895730015180) (.leaf 26068933556737485202 26068933808328531115) ) ) ) )
  (.node 2872 (.node 2868 (.node 2866 (.leaf 26078702481402900546 26078702733658210858) (.node 2867
  (.leaf 26088473424111718364 26088473677033178815) (.leaf 26098246390193142849 26098246643782645349) ) )
  (.node 2870 (.node 2869 (.leaf 26108021384991513480 26108021639250956131)
  (.leaf 26117798413866354563 26117798668797641684) ) (.node 2871
  (.leaf 26127577482192424966 26127577737797467117) (.leaf 26137358595359768049 26137358851640482054) ) ) )
  (.node 2875 (.node 2873 (.leaf 26147141758773761783 26147142015732070757) (.node 2874
  (.leaf 26156926977855169069 26156927235493002441) (.leaf 26166714258040188250 26166714516359481787) ) )
  (.node 2877 (.node 2876 (.leaf 26176503604780503820 26176503863783199653)
  (.leaf 26186295023543337331 26186295283231383979) ) (.node 2878
  (.leaf 26196088519811498498 26196088780186850893) (.leaf 26205884099083436503 26205884360148056015) ) ) ) )
  ) (.node 2892 (.node 2885 (.node 2882 (.node 2880 (.leaf 26215681766873291500 26215682028629145961)
  (.node 2881 (.leaf 26225481528710946321 26225481791160010053)
  (.leaf 26235283390142078382 26235283653286332221) ) ) (.node 2883
  (.leaf 26245087356728211798 26245087620569643119) (.node 2884
  (.leaf 26254893434046769695 26254893698587372438) (.leaf 26264701627691126731 26264701892932901426) ) ) )
  (.node 2888 (.node 2886 (.leaf 26274511943270661821 26274512209215615615) (.node 2887
  (.leaf 26284324386410811070 26284324653060957752) (.leaf 26294138962753120914 26294139230110480943) ) )
  (.node 2890 (.node 2889 (.leaf 26303955677955301469 26303955946021901998)
  (.leaf 26313774537691280089 26313774806469154993) ) (.node 2891
  (.leaf 26323595547651255138 26323595817142445039) (.leaf 26333418713541749968 26333418983748302263) ) ) ) )
  (.node 2899 (.node 2895 (.node 2893 (.leaf 26343244041085667117 26343244312009636002) (.node 2894
  (.leaf 26353071536022342713 26353071807665789214) (.leaf 26362901204107601099 26362901476472593095) ) )
  (.node 2897 (.node 2896 (.leaf 26372733051113809669 26372733324202421922)
  (.leaf 26382567082829933925 26382567356644248105) ) (.node 2898
  (.leaf 26392403305061592747 26392403579603697461) (.leaf 26402241723631113886 26402241998903104706) ) ) )
  (.node 2902 (.node 2900 (.leaf 26412082344377589674 26412082620381569162) (.node 2901
  (.leaf 26421925173156932957 26421925449895010695) (.leaf 26431770215841933247 26431770493316225863) ) )
  (.node 2904 (.node 2903 (.leaf 26441617478322313098 26441617756534944296)
  (.leaf 26451466966504784707 26451467245457885294) ) (.node 2905
  (.leaf 26461318686313106741 26461318966008814654) (.leaf 26471172643688141384 26471172924128601722) ) ) ) )
  ) ) ) (.node 2960 (.node 2933 (.node 2919 (.node 2912 (.node 2909 (.node 2907
  (.leaf 26481028844587911620 26481029125775276668) (.node 2908
  (.leaf 26490887294987658735 26490887576924087997) (.leaf 26500748000879900057 26500748283567560281) ) )
  (.node 2910 (.leaf 26510610968274486918 26510611251715552128) (.node 2911
  (.leaf 26520476203198662854 26520476487395314378) (.leaf 26530343711697122034 26530343996651548532) ) ) )
  (.node 2915 (.node 2913 (.leaf 26540213499832067924 26540213785546465419) (.node 2914
  (.leaf 26550085573683272185 26550085860159844091) (.leaf 26559959939348133806 26559960226589090959) ) )
  (.node 2917 (.node 2916 (.leaf 26569836602941738477 26569836890949299163)
  (.leaf 26579715570596918195 26579715859373308182) ) (.node 2918
  (.leaf 26589596848464311117 26589597138011763683) (.leaf 26599480442712421643 26599480733033177609) ) ) ) )
  (.node 2926 (.node 2922 (.node 2920 (.leaf 26609366359527680750 26609366650623988508) (.node 2921
  (.leaf 26619254605114506565 26619254896988622108) (.leaf 26629145185695365178 26629145478349552133) ) )
  (.node 2924 (.node 2923 (.leaf 26639038107510831707 26639038400947361363)
  (.leaf 26648933376819651603 26648933671040802945) ) (.node 2925
  (.leaf 26658830999898802208 26658831294906861945) (.leaf 26668730983043554555 26668731278840817154) ) ) )
  (.node 2929 (.node 2927 (.leaf 26678633332567535425 26678633629156303140) (.node 2928
  (.leaf 26688538054802789647 26688538352185372552) (.leaf 26698445156099842657 26698445454278558676) ) )
  (.node 2931 (.node 2930 (.leaf 26708354642827763306 26708354941804938248)
  (.leaf 26718266521374226925 26718266821152194513) ) (.node 2932
  (.leaf 26728180798145578645 26728181098726680549) (.leaf 26738097479566896972 26738097780953482841) ) ) ) )
  ) (.node 2946 (.node 2939 (.node 2936 (.node 2934 (.leaf 26748016572082057623 26748016874276485118)
  (.node 2935 (.leaf 26757938082153797621 26757938385158432447)
  (.leaf 26767862016263779649 26767862320080995589) ) ) (.node 2937
  (.leaf 26777788380912656668 26777788685544835615) (.node 2938
  (.leaf 26787717182620136797 26787717488069668786) (.leaf 26797648427925048458 26797648734194331702) ) ) )
  (.node 2942 (.node 2940 (.leaf 26807582123385405787 26807582430476846707) (.node 2941
  (.leaf 26817518275578474311 26817518583494487573) (.leaf 26827456891100836896 26827457199843845442) ) )
  (.node 2944 (.node 2943 (.leaf 26837397976568459961 26837398286140895044)
  (.leaf 26847341538616759967 26847341849021061184) ) (.node 2945
  (.leaf 26857287583900670173 26857287895139285502) (.leaf 26867236119094707673 26867236431170093505) ) ) ) )
  (.node 2953 (.node 2949 (.node 2947 (.leaf 26877187150893040702 26877187463807661875) (.node 2948
  (.leaf 26887140686009556220 26887140999765886055) (.leaf 26897096731177927774 26897097045778448110) ) )
  (.node 2951 (.node 2950 (.leaf 26907055293151683641 26907055608598884870)
  (.leaf 26917016378704275247 26917016695000656348) ) (.node 2952
  (.leaf 26926979994629145872 26926980311777214447) (.leaf 26936946147739799635 26936946465742071946) ) ) )
  (.node 2956 (.node 2954 (.leaf 26946914844869870767 26946915163728871770) (.node 2955
  (.leaf 26956886092873193166 26956886412591456548) (.leaf 26966859898623870243 26966860219203938458) ) )
  (.node 2958 (.node 2957 (.leaf 26976836269016345054 26976836590460769358)
  (.leaf 26986815210965470724 26986815533276811213) ) (.node 2959
  (.leaf 26996796731406581162 26996797054587406808) (.leaf 27006780837295562069 27006781161348450756) ) ) ) )
  ) ) (.node 2987 (.node 2973 (.node 2966 (.node 2963 (.node 2961
  (.leaf 27016767535608922239 27016767860536460802) (.node 2962
  (.leaf 27026756833343865161 27026757159148649421) (.leaf 27036748737518360912 27036749064202995715) ) )
  (.node 2964 (.leaf 27046743255171218354 27046743582738317606) (.node 2965
  (.leaf 27056740393362157627 27056740721814344336) (.leaf 27066740159171882948 27066740488511789258) ) ) )
  (.node 2969 (.node 2967 (.leaf 27076742559702155711 27076742889932422943) (.node 2968
  (.leaf 27086747602075867893 27086747933199146582) (.leaf 27096755293437115766 27096755625456065699) ) )
  (.node 2971 (.node 2970 (.leaf 27106765640951273916 27106765973868564171)
  (.leaf 27116778651805069573 27116778985623378558) ) (.node 2972
  (.leaf 27126794333206657251 27126794667928672743) (.leaf 27136812692385693700 27136813028014112885) ) ) ) )
  (.node 2980 (.node 2976 (.node 2974 (.leaf 27146833736593413176 27146834073130942686) (.node 2975
  (.leaf 27156857473102703020 27156857810552058976) (.leaf 27166883909208179560 27166884247572087611) ) )
  (.node 2978 (.node 2977 (.leaf 27176913052226264330 27176913391507459692)
  (.leaf 27186944909495260609 27186945249696488105) ) (.node 2979
  (.leaf 27196979488375430283 27196979829499444384) (.leaf 27207016796249071029 27207017138298635895) ) ) )
  (.node 2983 (.node 2981 (.leaf 27217056840520593825 27217057183498483346) (.node 2982
  (.leaf 27227099628616600789 27227099972525598626) (.leaf 27237145167985963345 27237145512828862970) ) )
  (.node 2985 (.node 2984 (.leaf 27247193466099900718 27247193811879505457)
  (.leaf 27257244530452058762 27257244877171181837) ) (.node 2986
  (.leaf 27267298368558589124 27267298716220053693) (.leaf 27277354987958228738 27277355336564867939) ) ) ) )
  ) (.node 3000 (.node 2993 (.node 2990 (.node 2988 (.leaf 27287414396212379663 27287414745767036655)
  (.node 2989 (.leaf 27297476600905189251 27297476951410717258)
  (.leaf 27307541609643630664 27307541961102893016) ) ) (.node 2991
  (.leaf 27317609430057583728 27317609782473453905) (.node 2992
  (.leaf 27327680069799916131 27327680423175277807) (.leaf 27337753536546564970 27337753890884312054) ) ) )
  (.node 2996 (.node 2994 (.leaf 27347829837996618642 27347830193299655324) (.node 2995
  (.leaf 27357908981872399086 27357909338143639880) (.leaf 27367990975919544373 27367991333161914161) ) )
  (.node 2998 (.node 2997 (.leaf 27378075827907091654 27378076186123525730)
  (.leaf 27388163545627560458 27388163904821004574) ) (.node 2999
  (.leaf 27398254136897036348 27398254497070446757) (.leaf 27408347609555254935 27408347970711598438) ) ) ) )
  (.node 3007 (.node 3003 (.node 3001 (.leaf 27418443971465686253 27418444333607940241) (.node 3002
  (.leaf 27428543230515619493 27428543593646771996) (.leaf 27438645394616248104 27438645758739297834) ) )
  (.node 3005 (.node 3004 (.leaf 27448750471702755257 27448750836820711656)
  (.leaf 27458858469734399679 27458858835850282963) ) (.node 3006
  (.leaf 27468969396694601853 27468969763811443060) (.leaf 27479083260591030593 27479083628711871630) ) ) )
  (.node 3010 (.node 3008 (.leaf 27489200069455689988 27489200438583583677) (.node 3009
  (.leaf 27499319831345006726 27499320201483016850) (.leaf 27509442554339917789 27509442925491119143) ) )
  (.node 3012 (.node 3011 (.leaf 27519568246545958535 27519568618713436969)
  (.leaf 27529696916093351151 27529697289280203621) ) (.node 3013
  (.leaf 27539828571137093497 27539828945346428113) (.leaf 27549963219857048332 27549963595091984404) ) ) ) )
  ) ) ) ) ) (.node 3229 (.node 3121 (.node 3067 (.node 3040 (.node 3027 (.node 3020 (.node 3017 (.node 3015
  (.leaf 27560100870458032925 27560101246721701015) (.node 3016
  (.leaf 27570241531169909059 27570241908465451027) (.leaf 27580385210247673423 27580385588578242477) ) )
  (.node 3018 (.leaf 27590531915971548395 27590532295340309141) (.node 3019
  (.leaf 27600681656647073226 27600682037057201717) (.leaf 27610834440605195616 27610834822059879402) ) ) )
  (.node 3023 (.node 3021 (.leaf 27620990276202363690 27620990658704801868) (.node 3022
  (.leaf 27631149171820618377 27631149555374021643) (.leaf 27641311135867686191 27641311520475276888) ) )
  (.node 3025 (.node 3024 (.leaf 27651476176777072418 27651476562442084588)
  (.leaf 27661644303008154707 27661644689733834143) ) (.node 3026
  (.leaf 27671815523046277079 27671815910835881375) (.leaf 27681989845402844337 27681990234259642943) ) ) ) )
  (.node 3033 (.node 3030 (.node 3028 (.leaf 27692167278615416901 27692167668542691170) (.node 3029
  (.leaf 27702347831247806049 27702348222248849293) (.leaf 27712531511890169583 27712531903968287125) ) )
  (.node 3031 (.leaf 27722718329159107914 27722718722317617141) (.node 3032
  (.leaf 27732908291697760570 27732908685939990984) (.leaf 27743101408175903125 27743101803505196399) ) ) )
  (.node 3036 (.node 3034 (.leaf 27753297687290044563 27753298083709754593) (.node 3035
  (.leaf 27763497137763525063 27763497535277018023) (.leaf 27773699768346614224 27773700166957268619) ) )
  (.node 3038 (.node 3037 (.leaf 27783905587816609715 27783905987527816438)
  (.leaf 27794114604977936372 27794115005793098756) ) (.node 3039
  (.leaf 27804326828662245723 27804327230584779597) (.leaf 27814542267728515961 27814542670761849707) ) ) ) )
  ) (.node 3053 (.node 3046 (.node 3043 (.node 3041 (.leaf 27824760931063152359 27824761335210726966)
  (.node 3042 (.leaf 27834982827580088129 27834983232845357250)
  (.leaf 27845207966220885731 27845208372607315738) ) ) (.node 3044
  (.leaf 27855436355954838631 27855436763465908673) (.node 3045
  (.leaf 27865668005779073513 27865668414418275571) (.leaf 27875902924718652944 27875903334489491891) ) ) )
  (.node 3049 (.node 3047 (.leaf 27886141121826678502 27886141532732672159) (.node 3048
  (.leaf 27896382606184394359 27896383018229073552) (.leaf 27906627386901291327 27906627800088199946) ) )
  (.node 3051 (.node 3050 (.leaf 27916875473115211373 27916875887447906431)
  (.leaf 27927126873992452598 27927127289474504290) ) (.node 3052
  (.leaf 27937381598727874687 27937382015362866448) (.leaf 27947639656545004835 27947640074336533399) ) ) ) )
  (.node 3060 (.node 3056 (.node 3054 (.leaf 27957901056696144141 27957901475647819603) (.node 3055
  (.leaf 27968165808462474487 27968166228577920361) (.leaf 27978433921154165895 27978434342437019174) ) )
  (.node 3058 (.node 3057 (.leaf 27988705404110484364 27988705826564395582)
  (.leaf 27998980266699900197 27998980690328533489) ) (.node 3059
  (.leaf 28009258518320196814 28009258943127229979) (.leaf 28019540168398580056 28019540594387704617) ) ) )
  (.node 3063 (.node 3061 (.leaf 28029825226391787982 28029825653566709250) (.node 3062
  (.leaf 28040113701786201165 28040114130150638299) (.leaf 28050405604097953483 28050406033655639554) ) )
  (.node 3065 (.node 3064 (.leaf 28060700942873043414 28060701373627725468)
  (.leaf 28070999727687445834 28071000159642884956) ) (.node 3066
  (.leaf 28081301968147224326 28081302401307195701) (.leaf 28091607673888643991 28091608108256936971) ) ) ) )
  ) ) (.node 3094 (.node 3080 (.node 3073 (.node 3070 (.node 3068
  (.leaf 28101916854578284780 28101917290158702948) (.node 3069
  (.leaf 28112229519913155337 28112229956709516571) (.leaf 28122545679620807362 28122546117636943900) ) )
  (.node 3071 (.leaf 28132865343459450491 28132865782699208998) (.node 3072
  (.leaf 28143188521218067708 28143188961685309339) (.leaf 28153515222716531276 28153515664415131744) ) ) )
  (.node 3076 (.node 3074 (.leaf 28163845457805719201 28163845900739568845) (.node 3075
  (.leaf 28174179236367632230 28174179680540636080) (.leaf 28184516568315511382 28184517013731589227) ) )
  (.node 3078 (.node 3077 (.leaf 28194857463593956020 28194857910257042475)
  (.leaf 28205201932179042463 28205202380093087037) ) (.node 3079
  (.leaf 28215549984078443140 28215550433247410306) (.leaf 28225901629331546298 28225902079759415561) ) ) ) )
  (.node 3087 (.node 3083 (.node 3081 (.leaf 28236256878009576256 28236257329700342221) (.node 3082
  (.leaf 28246615740215714212 28246616193173386655) (.leaf 28256978226085219609 28256978680313823547) ) )
  (.node 3085 (.node 3084 (.leaf 28267344345785552060 28267344801289127821)
  (.leaf 28277714109516493836 28277714566299097130) ) (.node 3086
  (.leaf 28288087527510272920 28288087985575974910) (.leaf 28298464610031686630 28298465069384574002) ) ) )
  (.node 3090 (.node 3088 (.leaf 28308845367378225813 28308845828022400851) (.node 3089
  (.leaf 28319229809880199618 28319230271819780273) (.leaf 28329617947900860844 28329618411139980810) ) )
  (.node 3092 (.node 3091 (.leaf 28340009791836531873 28340010256379340657)
  (.leaf 28350405352116731185 28350405817967394183) ) (.node 3093
  (.leaf 28360804639204300466 28360805106366999036) (.leaf 28371207663595532303 28371208132074463839) ) ) ) )
  ) (.node 3107 (.node 3100 (.node 3097 (.node 3095 (.leaf 28381614435820298477 28381614905619676486)
  (.node 3096 (.leaf 28392024966442178855 28392025437566233029)
  (.leaf 28402439266058590882 28402439738511567176) ) ) (.node 3098
  (.leaf 28412857345300919679 28412857819087080386) (.node 3099
  (.leaf 28423279214834648749 28423279689958272577) (.leaf 28433704885359491298 28433705361824873447) ) ) )
  (.node 3103 (.node 3101 (.leaf 28444134367609522168 28444134845420974406) (.node 3102
  (.leaf 28454567672353310389 28454568151515161132) (.leaf 28465004810394052358 28465005290910646747) ) )
  (.node 3105 (.node 3104 (.leaf 28475445792569705639 28475446274445405619)
  (.leaf 28485890629753123396 28485891112992307795) ) (.node 3106
  (.leaf 28496339332852189457 28496339817459254066) (.leaf 28506791912809954016 28506792398789311669) ) ) ) )
  (.node 3114 (.node 3110 (.node 3108 (.leaf 28517248380604769976 28517248867960850630) (.node 3109
  (.leaf 28527708747250429935 28527709235987680751) (.leaf 28538173023796303820 28538173513919189244) ) )
  (.node 3112 (.node 3111 (.leaf 28548641221327477171 28548641712840479018)
  (.leaf 28559113350964890085 28559113843872507619) ) (.node 3113
  (.leaf 28569589423865476813 28569589918172226831) (.leaf 28580069451222306024 28580069946932722939) ) ) )
  (.node 3117 (.node 3115 (.leaf 28590553444264721734 28590553941383357658) (.node 3116
  (.leaf 28601041414258484903 28601041912789909733) (.leaf 28611533372505915711 28611533872454717214) ) )
  (.node 3119 (.node 3118 (.leaf 28622029330346036509 28622029831716820405)
  (.leaf 28632529299154715453 28632529801952105502) ) (.node 3120
  (.leaf 28643033290344810822 28643033794573448910) (.leaf 28653541315366316028 28653541821030862254) ) ) ) )
  ) ) ) (.node 3175 (.node 3148 (.node 3134 (.node 3127 (.node 3124 (.node 3122
  (.leaf 28664053385706505320 28664053892811638084) (.node 3123
  (.leaf 28674569512890080186 28674570021440496274) (.leaf 28685089708479316452 28685090218479731128) ) )
  (.node 3125 (.leaf 28695613984074212095 28695614495529359187) (.node 3126
  (.leaf 28706142351312635762 28706142864227267752) (.leaf 28716674821870476000 28716675336249364114) ) ) )
  (.node 3130 (.node 3128 (.leaf 28727211407461791211 28727211923309725510) (.node 3129
  (.leaf 28737752119838960325 28737752637160749794) (.leaf 28748296970792834201 28748297489593306842) ) )
  (.node 3132 (.node 3131 (.leaf 28758845972152887759 28758846492436890682)
  (.leaf 28769399135787372847 28769399657559772363) ) (.node 3133
  (.leaf 28779956473603471849 28779956996869153563) (.leaf 28790517997547452034 28790518522311320938) ) ) ) )
  (.node 3141 (.node 3137 (.node 3135 (.leaf 28801083719604820657 28801084245871801224) (.node 3136
  (.leaf 28811653651800480808 28811654179575517088) (.leaf 28822227806198888023 28822228335486943737) ) )
  (.node 3139 (.node 3138 (.leaf 28832806194904207654 28832806725710266290)
  (.leaf 28843388830060473003 28843389362389537913) ) (.node 3140
  (.leaf 28853975723851744233 28853976257708838728) (.leaf 28864566888502268045 28864567423892435494) ) ) )
  (.node 3144 (.node 3142 (.leaf 28875162336276638142 28875162873204942070) (.node 3143
  (.leaf 28885762079479956476 28885762617951480662) (.leaf 28896366130457995279 28896366670477843855) ) )
  (.node 3146 (.node 3145 (.leaf 28906974501597359894 28906975043170657446)
  (.leaf 28917587205325652400 28917587748457544067) ) (.node 3147
  (.leaf 28928204254111636042 28928204798807287618) (.leaf 28938825660465400468 28938826206729998504) ) ) ) )
  ) (.node 3161 (.node 3154 (.node 3151 (.node 3149 (.leaf 28949451436938527779 28949451984777279683)
  (.node 3150 (.leaf 28960081596124259395 28960082145542393538)
  (.leaf 28970716150657663748 28970716701660429563) ) ) (.node 3152
  (.leaf 28981355113215804793 28981355665808472884) (.node 3153
  (.leaf 28991998496517911363 28991999050705773605) (.leaf 29002646313325547350 29002646869113916998) ) ) )
  (.node 3157 (.node 3155 (.leaf 29013298576442782736 29013299133836994529) (.node 3156
  (.leaf 29023955298716365468 29023955857721775736) (.leaf 29034616493035894185 29034617053657880956) ) )
  (.node 3159 (.node 3158 (.leaf 29045282172333991803 29045282734577954911)
  (.leaf 29055952349586479964 29055952913457841156) ) (.node 3160
  (.leaf 29066627037812554349 29066627603316757397) (.leaf 29077306250074960869 29077306817217471678) ) ) ) )
  (.node 3168 (.node 3164 (.node 3162 (.leaf 29087989999480172730 29087990568266479449) (.node 3163
  (.leaf 29098678299178568383 29098678869614181516) (.leaf 29109371162364610366 29109371734455062883) ) )
  (.node 3166 (.node 3165 (.leaf 29120068602277025033 29120069176027872484)
  (.leaf 29130770632198983192 29130771207615803818) ) (.node 3167
  (.leaf 29141477265458281640 29141477842546676489) (.leaf 29152188515427525613 29152189094193118653) ) ) )
  (.node 3171 (.node 3169 (.leaf 29162904395524312151 29162904975972750387) (.node 3170
  (.leaf 29173624919211414388 29173625501348367976) (.leaf 29184350099996966763 29184350683828129127) ) )
  (.node 3173 (.node 3172 (.leaf 29195079951434651169 29195080536965739119)
  (.leaf 29205814487123884041 29205815074360637891) ) (.node 3174
  (.leaf 29216553720710004385 29216554309658188072) (.leaf 29227297665884462760 29227298256549863963) ) ) ) )
  ) ) (.node 3202 (.node 3188 (.node 3181 (.node 3178 (.node 3176
  (.leaf 29238046336385011218 29238046928773441478) (.node 3177
  (.leaf 29248799745995894201 29248800340113189043) (.leaf 29259557908548040408 29259558504400059462) ) )
  (.node 3179 (.leaf 29270320837919255640 29270321435511882764) (.node 3180
  (.leaf 29281088548034416620 29281089147373560021) (.leaf 29291861052865665798 29291861653957258160) ) ) )
  (.node 3184 (.node 3182 (.leaf 29302638366432607154 29302638969282605760) (.node 3183
  (.leaf 29313420502802502994 29313421107416889852) (.leaf 29324207476090471753 29324208082475253722) ) )
  (.node 3186 (.node 3185 (.leaf 29334999300459686806 29334999908620895725)
  (.leaf 29345795990121576300 29345796600065269114) ) (.node 3187
  (.leaf 29356597559336024005 29356598171068282895) (.leaf 29367404022411571197 29367404635938503707) ) ) ) )
  (.node 3195 (.node 3191 (.node 3189 (.leaf 29378215393705619576 29378216009033358746) (.node 3190
  (.leaf 29389031687624635227 29389032304759339723) (.leaf 29399852918624353628 29399853537572207874) ) )
  (.node 3193 (.node 3192 (.leaf 29410679101209985717 29410679721977200028)
  (.leaf 29421510249936425019 29421510872529235734) ) (.node 3194
  (.leaf 29432346379408455840 29432347003833125458) (.leaf 29443187504280962540 29443188130543779853) ) ) )
  (.node 3198 (.node 3196 (.leaf 29454033639259139887 29454034267366420118) (.node 3197
  (.leaf 29464884799098704497 29464885429056789436) (.leaf 29475740998606107374 29475741630421365516) ) )
  (.node 3200 (.node 3199 (.leaf 29486602252638747551 29486602886317574234)
  (.leaf 29497468576105186839 29497469211654004385) ) (.node 3201
  (.leaf 29508339983965365697 29508340621390623552) (.leaf 29519216491230820221 29519217130538995096) ) ) ) )
  ) (.node 3215 (.node 3208 (.node 3205 (.node 3203 (.leaf 29530098112964900266 29530098754162496279)
  (.node 3204 (.leaf 29540984864282988707 29540985507376537527)
  (.leaf 29551876760352721844 29551877405348782835) ) ) (.node 3206
  (.leaf 29562773816394210958 29562774463299371324) (.node 3207
  (.leaf 29573676047680265032 29573676696501139962) (.leaf 29584583469536614633 29584584120279847448) ) ) )
  (.node 3211 (.node 3209 (.leaf 29595496097342136972 29595496750014399274) (.node 3210
  (.leaf 29606413946529082147 29606414601137073965) (.leaf 29617337032583300571 29617337689133750514) ) )
  (.node 3213 (.node 3212 (.leaf 29628265371044471605 29628266029544137011)
  (.leaf 29639198977506333388 29639199637962000476) ) (.node 3214
  (.leaf 29650137867616913886 29650138530035397908) (.leaf 29661082057078763158 29661082721466908553) ) ) ) )
  (.node 3222 (.node 3218 (.node 3216 (.leaf 29672031561649186850 29672032228013867398) (.node 3217
  (.leaf 29682986397140480928 29682987065488599906) (.leaf 29693946579420167653 29693947249758657991) ) )
  (.node 3220 (.node 3219 (.leaf 29704912124411232809 29704912796747057249)
  (.leaf 29715883048092364191 29715883722432515444) ) (.node 3221
  (.leaf 29726859366498191362 29726860042849692269) (.leaf 29737841095719526688 29737841774089430378) ) ) )
  (.node 3225 (.node 3223 (.leaf 29748828251903607652 29748828932298997707) (.node 3224
  (.leaf 29759820851254340470 29759821533682331085) (.leaf 29770818910032545003 29770819594500281151) ) )
  (.node 3227 (.node 3226 (.leaf 29781822444556200978 29781823131070858575)
  (.leaf 29792831471200695535 29792832159769481605) ) (.node 3228
  (.leaf 29803846006399072091 29803846697029224935) (.leaf 29814866066642280550 29814866759341069912) ) ) ) )
  ) ) ) ) (.node 3337 (.node 3283 (.node 3256 (.node 3242 (.node 3235 (.node 3232 (.node 3230
  (.leaf 29825891668479428850 29825892363254156087) (.node 3231
  (.leaf 29836922828518035869 29836923525376034120) (.leaf 29847959563424285689 29847960262372920049) ) )
  (.node 3233 (.leaf 29859001889923283234 29859002590969950924) (.node 3234
  (.leaf 29870049824799311287 29870050527951441829) (.leaf 29881103384896088897 29881104090161144289) ) ) )
  (.node 3238 (.node 3236 (.leaf 29892162587117031185 29892163294502506077) (.node 3237
  (.leaf 29903227448425510557 29903228157938932428) (.leaf 29914297985845119334 29914298697494048668) ) )
  (.node 3240 (.node 3239 (.leaf 29925374216459933807 29925374930251964276)
  (.leaf 29936456157414779732 29936456873357538374) ) (.node 3241
  (.leaf 29947543825915499265 29947544544016646668) (.leaf 29958637239229219356 29958637959496449840) ) ) ) )
  (.node 3249 (.node 3245 (.node 3243 (.leaf 29969736414684621606 29969737137125663408) (.node 3244
  (.leaf 29980841369672213599 29980842094294829057) (.leaf 29991952121644601716 29991952848456587457) ) )
  (.node 3247 (.node 3246 (.leaf 30003068688116765446 30003069417125952573)
  (.leaf 30014191086666333199 30014191817880587481) ) (.node 3248
  (.leaf 30025319334933859633 30025320068361081696) (.leaf 30036453450623104507 30036454186271230024) ) ) )
  (.node 3252 (.node 3250 (.leaf 30047593451501313066 30047594189378312952) (.node 3251
  (.leaf 30058739355399497972 30058740095513378578) (.leaf 30069891180212722790 30069891922571526098) ) )
  (.node 3254 (.node 3253 (.leaf 30081048943900387040 30081049688512190860)
  (.leaf 30092212664486512822 30092213411359430991) ) (.node 3255
  (.leaf 30103382360060033033 30103383109202215614) (.leaf 30114558048775081175 30114558800194714659) ) ) ) )
  ) (.node 3269 (.node 3262 (.node 3259 (.node 3257 (.leaf 30125739748851282778 30125740502556590285)
  (.node 3258 (.leaf 30136927478574048435 30136928234573289918)
  (.leaf 30148121256294868471 30148122014596340923) ) ) (.node 3260
  (.leaf 30159321100431609255 30159321861043646913) (.node 3261
  (.leaf 30170527029468811158 30170527792399785713) (.leaf 30181739061957988181 30181739827216308986) ) ) )
  (.node 3265 (.node 3263 (.leaf 30192957216517929252 30192957984112043533) (.node 3264
  (.leaf 30204181511835001215 30204182281773394283) (.leaf 30215411966663453509 30215412738954648975) ) )
  (.node 3267 (.node 3266 (.leaf 30226648599825724565 30226649374478284553)
  (.leaf 30237891430212749917 30237892207235275283) ) (.node 3268
  (.leaf 30249140476784272050 30249141256185402598) (.leaf 30260395758569151990 30260396540357566691) ) ) ) )
  (.node 3276 (.node 3272 (.node 3270 (.leaf 30271657294665682651 30271658078850099867) (.node 3271
  (.leaf 30282925104241903952 30282925890831081657) (.leaf 30294199206535919715 30294199995538655718) ) )
  (.node 3274 (.node 3273 (.leaf 30305479620856216352 30305480412281348526)
  (.leaf 30316766366581983365 30316767160438389870) ) (.node 3275
  (.leaf 30328059463163435655 30328060259460035170) (.leaf 30339358930122137670 30339359728867889622) ) ) )
  (.node 3279 (.node 3277 (.leaf 30350664787051329390 30350665588255234187) (.node 3278
  (.leaf 30361977053616254171 30361977857287353434) (.leaf 30373295749554488458 30373296555701865258) ) )
  (.node 3281 (.node 3280 (.leaf 30384620894676273378 30384621703309052471)
  (.leaf 30395952508864848231 30395953319992196298) ) (.node 3282
  (.leaf 30407290612076785884 30407291425707911771) (.leaf 30418635224342330094 30418636040486485053) ) ) ) )
  ) ) (.node 3310 (.node 3296 (.node 3289 (.node 3286 (.node 3284
  (.leaf 30429986365765734759 30429987184432212693) (.node 3285
  (.leaf 30441344056525605121 30441344877723742829) (.leaf 30452708316875240933 30452709140614418355) ) )
  (.node 3287 (.leaf 30464079167142981596 30464079993432622064) (.node 3288
  (.leaf 30475456627732553292 30475457456582123780) (.leaf 30486840719123418117 30486841550542429492) ) ) )
  (.node 3292 (.node 3290 (.leaf 30498231461871125233 30498232295869132511) (.node 3291
  (.leaf 30509628876607664054 30509629713194266653) (.leaf 30521032984041819474 30521033823226661475) ) )
  (.node 3294 (.node 3293 (.leaf 30532443804959529161 30532444646752299565)
  (.leaf 30543861360224242925 30543862204634675916) ) (.node 3295
  (.leaf 30555285670777284174 30555286517815159380) (.leaf 30566716757638213478 30566717607313356238) ) ) ) )
  (.node 3303 (.node 3299 (.node 3297 (.leaf 30578154641905194252 30578155494227475882) (.node 3298
  (.leaf 30589599344755360574 30589600199734698636) (.leaf 30601050887445187154 30601051745091545727) ) )
  (.node 3301 (.node 3300 (.leaf 30612509291310861468 30612510151634251420)
  (.leaf 30623974577768658075 30623975440779137338) ) (.node 3302
  (.leaf 30635446768315315128 30635447634022988975) (.leaf 30646925884528413100 30646926752943434423) ) ) )
  (.node 3306 (.node 3304 (.leaf 30658411948066755739 30658412819199325329) (.node 3305
  (.leaf 30669904980670753264 30669905854531120095) (.leaf 30681405004162807825 30681405880761269337) ) )
  (.node 3308 (.node 3307 (.leaf 30692912040447701240 30692912919794603627)
  (.leaf 30704426111512985021 30704426993618723519) ) (.node 3309
  (.leaf 30715947239429372716 30715948124304391894) (.leaf 30727475446351134573 30727476334005928626) ) ) ) )
  ) (.node 3323 (.node 3316 (.node 3313 (.node 3311 (.leaf 30739010754516494549 30739011644961607594)
  (.node 3312 (.leaf 30750553186248029682 30750554079494056054)
  (.leaf 30762102763953071835 30762103660010656386) ) ) (.node 3314
  (.leaf 30773659510124111840 30773660409003950241) (.node 3315
  (.leaf 30785223447339206051 30785224349052045096) (.leaf 30796794598262385329 30796795502819023241) ) ) )
  (.node 3319 (.node 3317 (.leaf 30808372985644066473 30808373893055353213) (.node 3318
  (.leaf 30819958632321466119 30819959542598303694) (.leaf 30831551561219017120 30831552474372359898) ) )
  (.node 3321 (.node 3320 (.leaf 30843151795348787427 30843152711389642451)
  (.leaf 30854759357810901494 30854760276750328800) ) (.node 3322
  (.leaf 30866374271793964219 30866375193643077154) (.leaf 30877996560575487442 30877997485345452988) ) ) ) )
  (.node 3330 (.node 3326 (.node 3324 (.leaf 30889626247522319020 30889627175224358117) (.node 3325
  (.leaf 30901263356091074497 30901264286736462371) (.leaf 30912907909828571389 30912908843428637880) ) )
  (.node 3328 (.node 3327 (.leaf 30924559932372266100 30924560868938395996)
  (.leaf 30936219447450693497 30936220386994326864) ) (.node 3329
  (.leaf 30947886478883909149 30947887421416541671) (.leaf 30959561050583934269 30959561996117117586) ) ) )
  (.node 3333 (.node 3331 (.leaf 30971243186555203358 30971244135100545408) (.node 3332
  (.leaf 30982932910895014593 30982933862464179955) (.leaf 30994630247793982958 30994631202398693201) ) )
  (.node 3335 (.node 3334 (.leaf 31006335221536496157 31006336179188530186)
  (.leaf 31018047856501173316 31018048817212367727) ) (.node 3336
  (.leaf 31029768177161326504 31029769140943575937) (.leaf 31041496208085425089 31041497174950682586) ) ) ) )
  ) ) ) (.node 3391 (.node 3364 (.node 3350 (.node 3343 (.node 3340 (.node 3338
  (.leaf 31053231973937562953 31053232943897840317) (.node 3339
  (.leaf 31064975499477928585 31064976472545296743) (.leaf 31076726809563278076 31076727785749867445) ) )
  (.node 3341 (.leaf 31088485929147411038 31088486908465411894) (.node 3342
  (.leaf 31100252883281649468 31100253865743312313) (.leaf 31112027697115319575 31112028682732955515) ) ) )
  (.node 3346 (.node 3344 (.leaf 31123810395896236603 31123811384682217723) (.node 3345
  (.leaf 31135601004971192663 31135601996937952406) (.leaf 31147399549786447601 31147400544946481151) ) )
  (.node 3348 (.node 3347 (.leaf 31159206055888222926 31159207054254087592)
  (.leaf 31171020548923198815 31171021550507514421) ) (.node 3349
  (.leaf 31182843054639014230 31182844059454463504) (.leaf 31194673598884770156 31194674606944099126) ) ) ) )
  (.node 3357 (.node 3353 (.node 3351 (.leaf 31206512207611536001 31206513218927554391) (.node 3352
  (.leaf 31218358906872859165 31218359921458440796) (.leaf 31230213722825277814 31230214740693361006) ) )
  (.node 3355 (.node 3354 (.leaf 31242076681728836879 31242077702892424858)
  (.leaf 31253947809947607306 31253948834419768614) ) (.node 3356
  (.leaf 31265827133950208583 31265828161744077490) (.leaf 31277714680310334564 31277715711439111484) ) ) )
  (.node 3360 (.node 3358 (.leaf 31289610475707282624 31289611510184234534) (.node 3359
  (.leaf 31301514546926486163 31301515584764947025) (.leaf 31313426920860050491 31313427962073421677) ) )
  (.node 3362 (.node 3361 (.leaf 31325347624507292113 31325348669109042835)
  (.leaf 31337276684975281448 31337277732978949190) ) (.node 3363
  (.leaf 31349214129479389006 31349215180898579959) (.leaf 31361159985343835046 31361161040192224548) ) ) ) )
  ) (.node 3377 (.node 3370 (.node 3367 (.node 3365 (.leaf 31373114280002242749 31373115338293575726)
  (.node 3366 (.leaf 31385077040998194926 31385078102746286339)
  (.leaf 31397048295985794297 31397049361204529589) ) ) (.node 3368
  (.leaf 31409028072730227360 31409029141433562912) (.node 3369
  (.leaf 31421016399108331887 31421017471310295473) (.leaf 31433013303109168066 31433014378823859312) ) ) )
  (.node 3373 (.node 3371 (.leaf 31445018812834593329 31445019892076184177) (.node 3372
  (.leaf 31457032956499840881 31457034039282576059) (.leaf 31469055762434101976 31469056848772299464) ) )
  (.node 3375 (.node 3374 (.leaf 31481087259081111952 31481088348989163461)
  (.leaf 31493127474999740069 31493128568492111517) ) (.node 3376
  (.leaf 31505176438864583172 31505177535955815166) (.leaf 31517234179466563212 31517235280171271536) ) ) ) )
  (.node 3384 (.node 3380 (.node 3378 (.leaf 31529300725713528654 31529301830046404758) (.node 3379
  (.leaf 31541376106630859809 31541377214606671302) (.leaf 31553460351362078111 31553461462995669259) ) )
  (.node 3382 (.node 3381 (.leaf 31565553489169459377 31565554604475751606)
  (.leaf 31577655549434651083 31577656668428643485) ) (.node 3383
  (.leaf 31589766561659293687 31589767684356063526) (.leaf 31601886555465646024 31601887681880349254) ) ) )
  (.node 3387 (.node 3385 (.leaf 31614015560597214819 31614016690745086600) (.node 3386
  (.leaf 31626153606919388339 31626154740815743560) (.leaf 31638300724420074226 31638301862080308031) ) )
  (.node 3389 (.node 3388 (.leaf 31650456943210341538 31650458084649929857)
  (.leaf 31662622293525067038 31662623438759567121) ) (.node 3390
  (.leaf 31674796805723585759 31674797954768636715) (.leaf 31686980510290345884 31686981663161669228) ) ) ) )
  ) ) (.node 3418 (.node 3404 (.node 3397 (.node 3394 (.node 3392
  (.leaf 31699173437835567979 31699174594548968174) (.node 3393
  (.leaf 31711375619095908601 31711376779667273617) (.leaf 31723587084935128337 31723588249380430203) ) )
  (.node 3395 (.leaf 31735807866344764288 31735809034680059656) (.node 3396
  (.leaf 31748037994444807054 31748039166686237764) (.leaf 31760277500484382241 31760278676648175893) ) ) )
  (.node 3400 (.node 3398 (.leaf 31772526415842436539 31772527595944907066) (.node 3399
  (.leaf 31784784772028428398 31784785956085976648) (.leaf 31797052600683023349 31797053788712137671) ) )
  (.node 3402 (.node 3401 (.leaf 31809329933578794003 31809331125596050835)
  (.leaf 31821616802620924767 31821617998642989229) ) (.node 3403
  (.leaf 31833913239847921314 31833914439891547811) (.leaf 31846219277432324854 31846220481514357677) ) ) ) )
  (.node 3411 (.node 3407 (.node 3405 (.leaf 31858534947681431234 31858536155818805171) (.node 3406
  (.leaf 31870860283038014918 31870861495247755869) (.leaf 31883195316081057879 31883196532380283475) ) )
  (.node 3409 (.node 3408 (.leaf 31895540079526483450 31895541299932403678)
  (.leaf 31907894606227895171 31907895830757813003) ) (.node 3410
  (.leaf 31920258929177320675 31920260157848632704) (.leaf 31932633081505960655 31932634314336157734) ) ) )
  (.node 3414 (.node 3412 (.leaf 31945017096484942956 31945018333491610846) (.node 3413
  (.leaf 31957411007526081831 31957412248726901850) (.leaf 31969814848182642408 31969816093595392089) ) )
  (.node 3416 (.node 3415 (.leaf 31982228652150110409 31982229901792664161)
  (.leaf 31994652453266967168 31994653707157296946) ) (.node 3417
  (.leaf 32007086285515469990 32007087543671645966) (.leaf 32019530183022437896 32019531445462629139) ) ) ) )
  ) (.node 3431 (.node 3424 (.node 3421 (.node 3419 (.leaf 32031984180060042802 32031985446802517962)
  (.node 3420 (.leaf 32044448311046606173 32044449582109734173)
  (.leaf 32056922610547401206 32056923885949651938) ) ) (.node 3422
  (.leaf 32069407113275460581 32069408393035405607) (.node 3423
  (.leaf 32081901854092389832 32081903138228703093) (.leaf 32094406868009186382 32094408156540644914) ) ) )
  (.node 3427 (.node 3425 (.leaf 32106922190187064297 32106923483132548949) (.node 3426
  (.leaf 32119447855938284798 32119449153316780959) (.leaf 32131983900726992589 32131985202557590923) ) )
  (.node 3429 (.node 3428 (.leaf 32144530360170058048 32144531666471955230)
  (.leaf 32157087270037925326 32157088580830424789) ) (.node 3430
  (.leaf 32169654666255466413 32169655981557979099) (.leaf 32182232584902841216 32182233904734886335) ) ) ) )
  (.node 3438 (.node 3434 (.node 3432 (.leaf 32194821062216363705 32194822386597569500) (.node 3433
  (.leaf 32207420134589374175 32207421463539478692) (.leaf 32220029838573117681 32220031172111969548) ) )
  (.node 3436 (.node 3435 (.leaf 32232650210877628697 32232651549025187909)
  (.leaf 32245281288372622051 32245282631148960761) ) (.node 3437
  (.leaf 32257923108088390198 32257924455513693516) (.leaf 32270575707216706873 32270577059311273671) ) ) )
  (.node 3441 (.node 3439 (.leaf 32283239123111737196 32283240479895980921) (.node 3440
  (.leaf 32295913393290954269 32295914754785403762) (.leaf 32308598555436062334 32308599921661362655) ) )
  (.node 3443 (.node 3442 (.leaf 32321294647393926539 32321296018370839805)
  (.leaf 32334001707177509383 32334003082926915606) ) (.node 3444
  (.leaf 32346719772966813884 32346721153509711820) (.leaf 32359448883109833536 32359450268467341542) ) ) ) )
  ) ) ) ) ) ) )

end QStab.Cont.Cert

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# C-B5 certificate: the `J`-table `jtab` (generated data)

`jtab : JT` (`QStab/Stage2/Cont/Cert/Iv.lean`): entries `k = 0, …, 3444` (`K = 3444`), numerators (scale `S = 2^64`)
of lower/upper bounds `lo_k ≤ S·J(t_k) ≤ hi_k` on the grid `t_k = k/4096`, built by the greedy recurrences of
`stepOK'` (generator `scratch/cb5_w5/GenJ.lean`; entries=3445 allOk=true last=(32359448883109833536, 32359450268467341542)).
Its validity `TabOK jtab` is checked by the kernel in `JCheck*.lean` and assembled in `JOk.lean`.
-/

namespace QStab.Cont.Cert

/-- The `J`-table: indices `< 1722` in `jtabA`, the others in `jtabB`. -/
def jtab : JT := .node 1722 jtabA jtabB

end QStab.Cont.Cert


