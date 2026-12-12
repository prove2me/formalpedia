-- Prove2me | Definitions.hex_a2.hex_0a.Def_YuHalf_Cert_Check4Eval
-- name    : YuHalf_Cert_Check4Eval
-- status  : Definition
-- author  : @bhiaibogf
-- created : 2026-12-12T21:51:46.683176+00:00
-- url     : https://prove2.me/theorems/a20a1b37-278a-54a4-8c92-cc559f582a0c
-- title:
--   Interval checker for the compact Cauchy–Schwarz region
-- statement:
--   The outward-rounded Boolean interval tests, compositional rectangle covers and per-band certificate predicates for the compact Cauchy–Schwarz region in Appendix F.6.
-- source:
--   https://github.com/google-research/symmetric-q-stability-lean/blob/d891d0d792fccc54fb9d4cd7a61ac6756678141d/YuHalf/Cert/Check4Eval.lean#L1-L244

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Rewrote imports to refer to already registered Prove2Me modules and the final table part.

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

import Definitions.hex_26.hex_85.Def_YuHalf_Cert_KernelEval
import Definitions.hex_b9.hex_d2.Def_YuHalf_Cert_ProfileEval
import Definitions.hex_09.hex_49.Def_YuHalf_Cert_YTableP3

/-!
# `YuHalf.Cert.Check4Eval`: Check 4 Pure-Core Verifier (2D Cauchy–Schwarz Duality)

Pure Lean 4 core (`YuHalf.Cert.KernelEval`, `YuHalf.Cert.ProfileEval`, and `YuHalf.Cert.YTable` only — zero Mathlib imports).
Implements `csCoeffs`, `quadMinSym`, `evalHLinePairPos`, binary algebraic witness tree `C4Tree` +
compositional cover predicate `C4Cover` + `C4BandHolds`, matching
`refs/adel_090_1_gm/cert_yu_gm_arb.py` (lines 1617–1868) with zero coordinate drift (`B.midPt`
bisection on exact dyadic `(c, θ)` coordinates).
-/

namespace YuHalf.Cert.Check4Eval

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.YTable

/-- Construct exact radius-0 ball `uN / 2^32`. -/
def uOfNat32 (uN : Nat) : B :=
  ⟨Nat.add B.cO (Nat.shiftLeft uN 64), 0, true⟩

/-- Certified `(A_lo, B_lo, A_hi, B_hi, C_0)` for `(u1, u2) ∈ (0, 1)²` and `s ∈ [sLo, sHi]`. -/
def csCoeffs (u1 u2 sLo sHi al mu lam : B) : Option (B × B × B × B × B) :=
  let okU := band (band (B.pos u1) (B.lt u1 B.one)) (band (B.pos u2) (B.lt u2 B.one))
  bsel okU
    (let t1 := B.sqrt (B.sub B.one (B.sq u1))
     let t2 := B.sqrt (B.sub B.one (B.sq u2))
     let rml := B.sqrt (B.div mu lam)
     let c01 := B.mul rml u1
     let c02 := B.mul rml u2
     let shLo := B.div sLo fourL
     let shHi := B.div sHi fourL
     let twoLam := B.mul B.two lam
     let omAl := B.sub B.one al
     let d1 := B.div (B.sub B.one t1) twoLam
     let d2 := B.div (B.sub B.one t2) twoLam
     let c1Hi1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shHi c01)
     let c1Hi2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shHi c02)
     let c2Lo1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shLo c01)
     let c2Lo2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shLo c02)
     let okPos := band (band (B.pos c1Hi1) (B.pos c1Hi2)) (band (B.pos c2Lo1) (B.pos c2Lo2))
     bsel okPos
       (let c1Lo1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shLo c01)
        let c1Lo2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shLo c02)
        let c2Hi1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shHi c01)
        let c2Hi2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shHi c02)
        let aLo := B.sqrt (B.mul c1Lo1 c2Lo2)
        let bLo := B.sqrt (B.mul c2Lo1 c1Lo2)
        let aHi := B.sqrt (B.mul c1Hi1 c2Hi2)
        let bHi := B.sqrt (B.mul c2Hi1 c1Hi2)
        let c0  := B.sqrt (B.mul c01 c02)
        some (aLo, bLo, aHi, bHi, c0))
       none)
    none

/-- Certified lower bound on `h0 + h1 · t + (1/2) l2 · t²` for `t ∈ [-h, +h]`. -/
def quadMinSym (h0 h1 l2 h : B) : B :=
  let q2 := B.div l2 B.two
  let q2h2 := B.mul q2 (B.sq h)
  let vL := B.add (B.sub h0 (B.mul h1 h)) q2h2
  let vR := B.add (B.add h0 (B.mul h1 h)) q2h2
  let best := B.min vL vR
  bsel (B.pos q2)
    (let tv := B.div (B.neg h1) l2
     bsel (bor (B.lt tv (B.neg h)) (B.lt h tv)) best
       (B.min best (B.sub h0 (B.div (B.sq h1) (B.mul B.two l2)))))
    (bsel (B.nonpos q2) best
      (let tIv := B.hull (B.neg h) h
       B.min best (B.add h0 (B.mul tIv (B.add h1 (B.mul q2 tIv))))))

/-- Certify strict positivity `H(c) > 0` across `c ∈ [cA, cB]` along `x(c) = alphaX · c + betaX`
simultaneously for both `s`-endpoints `(aLo, bLo)` and `(aHi, bHi)`, sharing all profile evaluations! -/
def evalHLinePairPos (cA cB cM hC scM sdcM d2C alphaX betaX aLo bLo aHi bHi c0 : B) : Bool :=
  let xM := B.add (B.mul alphaX cM) betaX
  let halfXM := B.div xM B.two
  let supPair := SValDerivPtTab (B.add cM halfXM)
  let sumPair := SValDerivPtTab (B.sub cM halfXM)
  let supM := supPair.1
  let sdupM := supPair.2
  let sumM := sumPair.1
  let sdumM := sumPair.2
  let c0xM := B.mul c0 xM
  let hMLo := B.sub (B.add (B.add (B.mul aLo supM) (B.mul bLo sumM)) c0xM) scM
  let hMHi := B.sub (B.add (B.add (B.mul aHi supM) (B.mul bHi sumM)) c0xM) scM
  band (band (B.pos hMLo) (B.pos hMHi))
    (let xCA := B.div (B.add (B.mul alphaX cA) betaX) B.two
     let xCB := B.div (B.add (B.mul alphaX cB) betaX) B.two
     let umLo := B.sub cA xCA
     let umHi := B.sub cB xCB
     let sp := B.add B.one (B.div alphaX B.two)
     let sm := B.sub B.one (B.div alphaX B.two)
     let spSdup := B.mul sp sdupM
     let smSdum := B.mul sm sdumM
     let c0Al := B.mul c0 alphaX
     let hpMLo := B.sub (B.add (B.add (B.mul aLo spSdup) (B.mul bLo smSdum)) c0Al) sdcM
     let hpMHi := B.sub (B.add (B.add (B.mul aHi spSdup) (B.mul bHi smSdum)) c0Al) sdcM
     let d2P := SD2EnclTab (B.add cA xCA) (B.add cB xCB)
     let d2M := SD2EnclTab (B.min umLo umHi) (B.max umLo umHi)
     let sp2D2P := B.mul (B.sq sp) d2P
     let sm2D2M := B.mul (B.sq sm) d2M
     let l2Lo := (B.sub (B.add (B.mul aLo sp2D2P) (B.mul bLo sm2D2M)) d2C).lowerBall
     let l2Hi := (B.sub (B.add (B.mul aHi sp2D2P) (B.mul bHi sm2D2M)) d2C).lowerBall
     band (B.pos (quadMinSym hMLo hpMLo l2Lo hC))
          (B.pos (quadMinSym hMHi hpMHi l2Hi hC)))

/-- Check a single `(c, θ)` leaf box at both `θ`-endpoints `thA, thB` and both `s`-endpoints `sLo, sHi`
(100% `Option`-free and `match`-free so `m_whnf_cache` shares all subexpressions across leaves). -/
def checkC4Leaf (sLo sHi al mu lam atSlope btInt xBot cA cB thA thB : B) (u1N u2N : Nat) : Bool :=
  let u1 := uOfNat32 u1N
  let u2 := uOfNat32 u2N
  let okU := band (band (B.pos u1) (B.lt u1 B.one)) (band (B.pos u2) (B.lt u2 B.one))
  band okU
    (let t1 := B.sqrt (B.sub B.one (B.sq u1))
     let t2 := B.sqrt (B.sub B.one (B.sq u2))
     let rml := B.sqrt (B.div mu lam)
     let c01 := B.mul rml u1
     let c02 := B.mul rml u2
     let shLo := B.div sLo fourL
     let shHi := B.div sHi fourL
     let twoLam := B.mul B.two lam
     let omAl := B.sub B.one al
     let d1 := B.div (B.sub B.one t1) twoLam
     let d2 := B.div (B.sub B.one t2) twoLam
     let c1Hi1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shHi c01)
     let c1Hi2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shHi c02)
     let c2Lo1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shLo c01)
     let c2Lo2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shLo c02)
     let okPos := band (band (B.pos c1Hi1) (B.pos c1Hi2)) (band (B.pos c2Lo1) (B.pos c2Lo2))
     band okPos
       (let c1Lo1 := B.sub (B.sub B.half (B.mul al d1)) (B.mul shLo c01)
        let c1Lo2 := B.sub (B.sub B.half (B.mul al d2)) (B.mul shLo c02)
        let c2Hi1 := B.add (B.sub B.half (B.mul omAl d1)) (B.mul shHi c01)
        let c2Hi2 := B.add (B.sub B.half (B.mul omAl d2)) (B.mul shHi c02)
        let aLo := B.sqrt (B.mul c1Lo1 c2Lo2)
        let bLo := B.sqrt (B.mul c2Lo1 c1Lo2)
        let aHi := B.sqrt (B.mul c1Hi1 c2Hi2)
        let bHi := B.sqrt (B.mul c2Hi1 c1Hi2)
        let c0  := B.sqrt (B.mul c01 c02)
        let cM := B.midPt cA cB
        let hC := B.max (B.sub cB cM) (B.sub cM cA)
        let scPair := SValDerivPtTab cM
        let scM := scPair.1
        let sdcM := scPair.2
        let d2C := SD2EnclTab cA cB
        let alA := B.mul thA atSlope
        let beA := B.add (B.mul xBot (B.sub B.one thA)) (B.mul thA btInt)
        band (evalHLinePairPos cA cB cM hC scM sdcM d2C alA beA aLo bLo aHi bHi c0)
          (let alB := B.mul thB atSlope
           let beB := B.add (B.mul xBot (B.sub B.one thB)) (B.mul thB btInt)
           evalHLinePairPos cA cB cM hC scM sdcM d2C alB beB aLo bLo aHi bHi c0)))

/-- Algebraic binary witness tree for 2D box `[cA, cB] × [thA, thB]`:
* `lf u1N u2N`: verify leaf `(cA, cB, thA, thB)` with 32-bit witnesses `(u1N, u2N)`
* `spC l r`: bisect `c` at `B.midPt cA cB`
* `spT l r`: bisect `θ` at `B.midPt thA thB`. -/
inductive C4Tree where
  | lf  : Nat → Nat → C4Tree
  | spC : C4Tree → C4Tree → C4Tree
  | spT : C4Tree → C4Tree → C4Tree
  deriving Repr, DecidableEq

/-- Replay a `C4Tree` over `[cA, cB] × [thA, thB]` with lambda-free `band` short-circuiting. -/
def evalC4Tree (leafFn : B → B → B → B → Nat → Nat → Bool)
    (cA cB thA thB : B) : C4Tree → Bool
  | .lf u1N u2N => leafFn cA cB thA thB u1N u2N
  | .spC l r =>
    let cM := B.midPt cA cB
    band (evalC4Tree leafFn cA cM thA thB l) (evalC4Tree leafFn cM cB thA thB r)
  | .spT l r =>
    let thM := B.midPt thA thB
    band (evalC4Tree leafFn cA cB thA thM l) (evalC4Tree leafFn cA cB thM thB r)

/-- Compositional `Prop` certificate that `[cA, cB] × [thA, thB]` is covered by `leafFn`-verified leaves. -/
inductive C4Cover (leafFn : B → B → B → B → Nat → Nat → Bool) :
    B → B → B → B → Prop where
  | tree {cA cB thA thB : B} (t : C4Tree)
      (h : evalC4Tree leafFn cA cB thA thB t = true) :
      C4Cover leafFn cA cB thA thB
  | spC {cA cB thA thB : B}
      (hL : C4Cover leafFn cA (B.midPt cA cB) thA thB)
      (hR : C4Cover leafFn (B.midPt cA cB) cB thA thB) :
      C4Cover leafFn cA cB thA thB
  | spT {cA cB thA thB : B}
      (hL : C4Cover leafFn cA cB thA (B.midPt thA thB))
      (hR : C4Cover leafFn cA cB (B.midPt thA thB) thB) :
      C4Cover leafFn cA cB thA thB

/-- Exact segment specifications `(atSlope, btInt, stripPairs)` for `segIdx = 0, 1, 2`. -/
def segSpec (segIdx : Nat) : B × B × List (B × B) :=
  match segIdx with
  | 0 =>
    (B.two, B.zero, [
      (B.ofRat 1 512, B.ofRat 1 256),
      (B.ofRat 1 256, B.ofRat 1 128),
      (B.ofRat 1 128, B.ofRat 1 64),
      (B.ofRat 1 64,  B.ofRat 1 32),
      (B.ofRat 1 32,  B.ofRat 1 16)
    ])
  | 1 =>
    (B.one, B.ofRat 1 16, [
      (B.ofRat 1 16, B.ofRat 1 8),
      (B.ofRat 1 8,  B.ofRat 3 16),
      (B.ofRat 3 16, B.ofRat 1 4),
      (B.ofRat 1 4,  B.ofRat 5 16)
    ])
  | _ =>
    (B.zero, B.ofRat 3 8, [
      (B.ofRat 5 16, B.ofRat 3 8),
      (B.ofRat 3 8,  B.ofRat 1 2)
    ])

/-- Certified Check 4 strip `[cLo, cHi] × [0, 1]` on band `(sLo, sHi, al, mu, lam)` and segment `(atSlope, btInt)`. -/
def C4StripHolds (sLo sHi al mu lam atSlope btInt cLo cHi : B) : Prop :=
  let xBot := (B.mul (SValPt cLo).lowerBall xSmallRatio).lowerBall
  band (B.pos xBot) (B.lt xBot (B.add (B.mul atSlope cLo) btInt)) = true ∧
  C4Cover (checkC4Leaf sLo sHi al mu lam atSlope btInt xBot) cLo cHi B.zero B.one

/-- Certified Check 4 strip list for one `b₄`-segment. -/
def C4StripListHolds (sLo sHi al mu lam atSlope btInt : B) : List (B × B) → Prop
  | [] => True
  | (cLo, cHi) :: sRest =>
    C4StripHolds sLo sHi al mu lam atSlope btInt cLo cHi ∧
    C4StripListHolds sLo sHi al mu lam atSlope btInt sRest

/-- Certified Check 4 segment `segIdx ∈ {0, 1, 2}` for band `b`. -/
def C4BandSegHolds (b : BandSpec) (segIdx : Nat) : Prop :=
  let (atSlope, btInt, strips) := segSpec segIdx
  C4StripListHolds (sArb b.dLo.toB) (sArb b.dHi.toB) b.al.toB b.mu.toB b.lam.toB atSlope btInt strips

/-- Complete compositional Check 4 certificate across all three `b₄`-segments for band `b`. -/
structure C4BandHolds (b : BandSpec) : Prop where
  seg0 : C4BandSegHolds b 0
  seg1 : C4BandSegHolds b 1
  seg2 : C4BandSegHolds b 2

end YuHalf.Cert.Check4Eval


