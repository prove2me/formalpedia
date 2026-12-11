-- Prove2me | Definitions.hex_7d.hex_0c.Def_KissingNumberFourThreePointKernel
-- name    : KissingNumberFourThreePointKernel
-- status  : Definition
-- author  : @studer
-- created : 2026-12-11T21:58:40.558933+00:00
-- url     : https://prove2.me/theorems/7d0cedd7-7b75-527b-bd08-c897495f1561
-- title:
--   Rational three-point kernel for the four-dimensional kissing bound
-- statement:
--   The eight rational blocks of the four-dimensional kissing certificate define a symmetric kernel on triples of pairwise inner products. The blocks use the factorial-scaled solid Gegenbauer recursion. The reduced kernel for 25 points accounts for repeated indices before the three-point sum is bounded.
-- source:
--   Zarco’s degree-14 certificate, eight F blocks (https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json); solid Gegenbauer recursion (https://github.com/alejandrozarco/kissing-number-8/blob/2ada7108fbcd802e16f80225fd3b1000c1b12188/lean/Kissing8/Kernel.lean#L26-L32); Bachoc and Vallentin (https://arxiv.org/abs/math/0608426).

import Definitions.hex_c6.hex_f9.Def_KissingNumberFourPowerBasis

/-
Copyright 2026 Alejandro Zarco (alejandrozarco)

The solid Gegenbauer recursion is adapted from Zarco and Claude Opus 5.5,
The kissing number in dimension 8 is 240, under Apache 2.0.
https://github.com/alejandrozarco/kissing-number-8/blob/2ada7108fbcd802e16f80225fd3b1000c1b12188/lean/Kissing8/Kernel.lean

The rational matrix entries come from Zarco's dimension-four certificate,
rescaled by k! for the solid kernel convention.
https://github.com/alejandrozarco/kissing-number-4/blob/0a7dddef423790c20d77003c923e75c9ae69c162/numerics/kissing4/cert_D14.json
This module exposes only the definitions used by the independent polynomial
identity proof and the geometric application.
-/

set_option autoImplicit false

namespace Kissing8

noncomputable def Zg (d : ℕ) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, s, _, _ => ((d : ℝ) - 2) * s
  | k + 2, s, p, q => (2 * (k : ℝ) + d) * s * Zg d (k + 1) s p q
      - ((k : ℝ) + 1) * ((k : ℝ) + d - 2) * (p * q) * Zg d k s p q

end Kissing8

namespace Kissing4Arithmetic

open Finset
open scoped Matrix

/- The eight rational coefficient matrices are the certificate data from
   Zarco's dimension-four proof, divided by k! for the solid kernel convention. -/
def blocks : Array (Array (Array ℚ)) :=
#[
#[
#[
(196003 / 268435456),
(-14785 / 134217728),
(51063 / 33554432),
(-177099 / 268435456),
(-1599187 / 268435456),
(506411 / 134217728),
(-1227101 / 268435456),
(1089523 / 268435456)
],
#[
(-14785 / 134217728),
(531319 / 268435456),
(-696881 / 268435456),
(-224365 / 134217728),
(880781 / 268435456),
(-540787 / 134217728),
(599605 / 134217728),
(-1100331 / 268435456)
],
#[
(51063 / 33554432),
(-696881 / 268435456),
(1626729 / 268435456),
(50693 / 67108864),
(-516229 / 33554432),
(406059 / 33554432),
(-118793 / 8388608),
(427271 / 33554432)
],
#[
(-177099 / 268435456),
(-224365 / 134217728),
(50693 / 67108864),
(593545 / 268435456),
(439495 / 134217728),
(-82441 / 268435456),
(200559 / 268435456),
(-145859 / 268435456)
],
#[
(-1599187 / 268435456),
(880781 / 268435456),
(-516229 / 33554432),
(439495 / 134217728),
(6963175 / 134217728),
(-9454815 / 268435456),
(11320159 / 268435456),
(-10094185 / 268435456)
],
#[
(506411 / 134217728),
(-540787 / 134217728),
(406059 / 33554432),
(-82441 / 268435456),
(-9454815 / 268435456),
(1728621 / 67108864),
(-511195 / 16777216),
(7324919 / 268435456)
],
#[
(-1227101 / 268435456),
(599605 / 134217728),
(-118793 / 8388608),
(200559 / 268435456),
(11320159 / 268435456),
(-511195 / 16777216),
(9696751 / 268435456),
(-4338389 / 134217728)
],
#[
(1089523 / 268435456),
(-1100331 / 268435456),
(427271 / 33554432),
(-145859 / 268435456),
(-10094185 / 268435456),
(7324919 / 268435456),
(-4338389 / 134217728),
(485553 / 16777216)
]
],
#[
#[
(5871 / 4194304),
(1862245 / 268435456),
(673159 / 268435456),
(-2165307 / 268435456),
(-3203 / 16777216),
(633907 / 268435456),
(-520981 / 67108864)
],
#[
(1862245 / 268435456),
(4011533 / 67108864),
(-2246075 / 134217728),
(-18641511 / 268435456),
(7525215 / 268435456),
(-682819 / 134217728),
(-4420003 / 134217728)
],
#[
(673159 / 268435456),
(-2246075 / 134217728),
(1976561 / 33554432),
(-582615 / 134217728),
(-793981 / 268435456),
(-406477 / 67108864),
(-15709 / 268435456)
],
#[
(-2165307 / 268435456),
(-18641511 / 268435456),
(-582615 / 134217728),
(29009865 / 268435456),
(-18308579 / 268435456),
(5401325 / 134217728),
(3932471 / 268435456)
],
#[
(-3203 / 16777216),
(7525215 / 268435456),
(-793981 / 268435456),
(-18308579 / 268435456),
(5353715 / 67108864),
(-2161709 / 33554432),
(2578693 / 67108864)
],
#[
(633907 / 268435456),
(-682819 / 134217728),
(-406477 / 67108864),
(5401325 / 134217728),
(-2161709 / 33554432),
(15667733 / 268435456),
(-6260157 / 134217728)
],
#[
(-520981 / 67108864),
(-4420003 / 134217728),
(-15709 / 268435456),
(3932471 / 268435456),
(2578693 / 67108864),
(-6260157 / 134217728),
(8719045 / 134217728)
]
],
#[
#[
(2411561 / 536870912),
(-1303783 / 536870912),
(-78759 / 536870912),
(-2515071 / 268435456),
(-3256019 / 536870912),
(5925059 / 536870912)
],
#[
(-1303783 / 536870912),
(360671 / 268435456),
(-221983 / 268435456),
(299359 / 67108864),
(795277 / 268435456),
(-3406829 / 536870912)
],
#[
(-78759 / 536870912),
(-221983 / 268435456),
(8209089 / 268435456),
(11172999 / 536870912),
(5872671 / 536870912),
(6604405 / 536870912)
],
#[
(-2515071 / 268435456),
(299359 / 67108864),
(11172999 / 536870912),
(4470903 / 134217728),
(5331601 / 268435456),
(-7807327 / 536870912)
],
#[
(-3256019 / 536870912),
(795277 / 268435456),
(5872671 / 536870912),
(5331601 / 268435456),
(6426279 / 536870912),
(-702091 / 67108864)
],
#[
(5925059 / 536870912),
(-3406829 / 536870912),
(6604405 / 536870912),
(-7807327 / 536870912),
(-702091 / 67108864),
(8691933 / 268435456)
]
],
#[
#[
(1679171 / 1610612736),
(2840233 / 1610612736),
(145505 / 536870912),
(-268551 / 134217728),
(-9447 / 536870912)
],
#[
(2840233 / 1610612736),
(18200473 / 1610612736),
(-732149 / 201326592),
(-12362617 / 1610612736),
(5606923 / 1610612736)
],
#[
(145505 / 536870912),
(-732149 / 201326592),
(3364459 / 1610612736),
(1281895 / 805306368),
(-465503 / 268435456)
],
#[
(-268551 / 134217728),
(-12362617 / 1610612736),
(1281895 / 805306368),
(9754421 / 1610612736),
(-715583 / 402653184)
],
#[
(-9447 / 536870912),
(5606923 / 1610612736),
(-465503 / 268435456),
(-715583 / 402653184),
(796719 / 536870912)
]
],
#[
#[
(972863 / 3221225472),
(-55727 / 6442450944),
(57645 / 536870912),
(-940613 / 2147483648)
],
#[
(-55727 / 6442450944),
(37013 / 536870912),
(-2431 / 2147483648),
(65001 / 536870912)
],
#[
(57645 / 536870912),
(-2431 / 2147483648),
(82671 / 2147483648),
(-492067 / 3221225472)
],
#[
(-940613 / 2147483648),
(65001 / 536870912),
(-492067 / 3221225472),
(5205545 / 6442450944)
]
],
#[
#[
(286057 / 32212254720),
(753307 / 32212254720),
(-575197 / 16106127360)
],
#[
(753307 / 32212254720),
(499003 / 8053063680),
(-126909 / 1342177280)
],
#[
(-575197 / 16106127360),
(-126909 / 1342177280),
(2326441 / 16106127360)
]
],
#[
#[
(1 / 125829120),
0
],
#[
0,
(1 / 125829120)
]
],
#[
#[
(1 / 880803840)
]
]
]

abbrev Width (k : Fin 8) := 8 - k.val

def fromBlock (data : Array (Array (Array ℚ))) (k : Fin 8) :
    Matrix (Fin (Width k)) (Fin (Width k)) ℚ :=
  fun i j => ((data[k.val]?.getD #[])[i.val]?.getD #[])[j.val]?.getD 0

noncomputable def coefficientMatrix (k : Fin 8) : Matrix (Fin (Width k)) (Fin (Width k)) ℝ :=
  fun i j => (fromBlock blocks k i j : ℝ)

noncomputable def block (k : Fin 8) (u v t : ℝ) : ℝ :=
  (∑ i, ∑ j, coefficientMatrix k i j * u ^ i.val * v ^ j.val) *
    Kissing8.Zg 3 k.val (t - u*v) (1-u^2) (1-v^2)

noncomputable def average (f : ℝ → ℝ → ℝ → ℝ) (u v t : ℝ) : ℝ :=
  (f u v t + f u t v + f v u t + f v t u + f t u v + f t v u) / 6

noncomputable def s (u v t : ℝ) : ℝ := ∑ k, average (block k) u v t

noncomputable def r (u v t : ℝ) : ℝ :=
  23 * s u v t + (s u u 1 + s v v 1 + s t t 1) + s 1 1 1 / 24

end Kissing4Arithmetic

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


