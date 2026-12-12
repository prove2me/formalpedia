-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:11:26.907569+00:00
-- url     : https://prove2.me/submissions/8286b420-4479-4ac9-8386-d18d06aff112

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-
Modified from the Google Research Lean release v1.0.0 for Prove2Me.
Split the upstream replay at complete witness trees. Imports use registered Prove2Me modules.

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
import Definitions.hex_c3.hex_6d.Def_YuHalf_Cert_Check4Fast

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 150000
set_option Elab.async false

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast
open YuHalf.Cert.Data

namespace YuHalf.Cert.Data

open YuHalf.Cert
open YuHalf.Cert.KernelEval
open YuHalf.Cert.ProfileEval
open YuHalf.Cert.Check4Eval
open YuHalf.Cert.Check4Fast

private theorem c4_B4_sub_119_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 127167472 134139020) (.lf 149334279 158055838)) (.spT (.lf 126671693 133212845) (.lf 148752079 156745889))) (.spC (.spT (.lf 125828053 132086018) (.lf 148101065 155516069)) (.spT (.lf 125686879 131371119) (.lf 147595601 154432931)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_119_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 125031929 130431809) (.lf 147164018 153426186)) (.spT (.lf 124787965 129615228) (.lf 146876869 152564739))) (.spC (.spT (.lf 124423205 128966673) (.lf 146447543 151563071)) (.spT (.lf 124301817 128274340) (.lf 146304667 150848693)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_119_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 124412048 127822925) (.lf 146098551 150080126)) (.spT (.lf 124229892 127142489) (.lf 145884644 149367103))) (.spC (.spT (.lf 124230011 126573023) (.lf 145884783 148797658)) (.spT (.lf 123945080 126003160) (.lf 145884783 148227795)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_119_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123944961 125504830) (.lf 145884644 147729443)) (.spT (.lf 123780792 125055730) (.lf 146027110 147302047))) (.spC (.spT (.lf 124126640 124973763) (.lf 146098482 146945605)) (.spT (.lf 124308555 124584702) (.lf 146312598 146588745)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_119 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 127167472 134139020) (.lf 149334279 158055838)) (.spT (.lf 126671693 133212845) (.lf 148752079 156745889))) (.spC (.spT (.lf 125828053 132086018) (.lf 148101065 155516069)) (.spT (.lf 125686879 131371119) (.lf 147595601 154432931)))) (.spC (.spC (.spT (.lf 125031929 130431809) (.lf 147164018 153426186)) (.spT (.lf 124787965 129615228) (.lf 146876869 152564739))) (.spC (.spT (.lf 124423205 128966673) (.lf 146447543 151563071)) (.spT (.lf 124301817 128274340) (.lf 146304667 150848693))))) (.spC (.spC (.spC (.spT (.lf 124412048 127822925) (.lf 146098551 150080126)) (.spT (.lf 124229892 127142489) (.lf 145884644 149367103))) (.spC (.spT (.lf 124230011 126573023) (.lf 145884783 148797658)) (.spT (.lf 123945080 126003160) (.lf 145884783 148227795)))) (.spC (.spC (.spT (.lf 123944961 125504830) (.lf 145884644 147729443)) (.spT (.lf 123780792 125055730) (.lf 146027110 147302047))) (.spC (.spT (.lf 124126640 124973763) (.lf 146098482 146945605)) (.spT (.lf 124308555 124584702) (.lf 146312598 146588745)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B4_sub_119_p0 c4_B4_sub_119_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B4_sub_119_p2 c4_B4_sub_119_p3))

private theorem c4_B4_sub_120_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 237847022 251233393) (.lf 237847022 251233393)) (.lf 348973990 348973990)) (.spT (.spC (.lf 236227441 248262019) (.lf 236227441 248262019)) (.lf 345050430 345050430))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_120_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 234851571 244452765) (.lf 341768149 341768149)) (.spT (.lf 233935971 241916848) (.lf 339087925 339087925))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_120_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 233260369 239643981) (.lf 336978738 336978738)) (.spT (.lf 233032576 237257424) (.lf 335416801 335416801))) (.spC (.spT (.lf 233259924 235869124) (.lf 334384853 334384853)) (.spT (.lf 233402434 234389662) (.lf 333871651 333871651)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_120 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 237847022 251233393) (.lf 237847022 251233393)) (.lf 348973990 348973990)) (.spT (.spC (.lf 236227441 248262019) (.lf 236227441 248262019)) (.lf 345050430 345050430))) (.spC (.spT (.lf 234851571 244452765) (.lf 341768149 341768149)) (.spT (.lf 233935971 241916848) (.lf 339087925 339087925)))) (.spC (.spC (.spT (.lf 233260369 239643981) (.lf 336978738 336978738)) (.spT (.lf 233032576 237257424) (.lf 335416801 335416801))) (.spC (.spT (.lf 233259924 235869124) (.lf 334384853 334384853)) (.spT (.lf 233402434 234389662) (.lf 333871651 333871651))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B4_sub_120_p0 c4_B4_sub_120_p1) c4_B4_sub_120_p2)

private theorem c4_B4_sub_121_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 413247487 438962266) (.lf 456982102 485374511)) (.spT (.lf 410037798 432223998) (.lf 453432727 478275760))) (.lf 625482516 664778936)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_121_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 407942354 426828254) (.lf 451115519 471763589)) (.spT (.lf 406348829 421276730) (.lf 449353349 466036537))) (.lf 618195341 645875774)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_121_p2 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 405675729 417226065) (.lf 448609014 461035539)) (.spT (.lf 405280334 413333598) (.lf 448171773 457100372))) (.lf 616415914 632132930)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_121_p3 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 405676502 410232767) (.lf 448609869 454042324)) (.spT (.lf 406468839 408615578) (.lf 449486060 451632798))) (.lf 619707586 624482898)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_121 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 413247487 438962266) (.lf 456982102 485374511)) (.spT (.lf 410037798 432223998) (.lf 453432727 478275760))) (.lf 625482516 664778936)) (.spT (.spC (.spT (.lf 407942354 426828254) (.lf 451115519 471763589)) (.spT (.lf 406348829 421276730) (.lf 449353349 466036537))) (.lf 618195341 645875774))) (.spC (.spT (.spC (.spT (.lf 405675729 417226065) (.lf 448609014 461035539)) (.spT (.lf 405280334 413333598) (.lf 448171773 457100372))) (.lf 616415914 632132930)) (.spT (.spC (.spT (.lf 405676502 410232767) (.lf 448609869 454042324)) (.spT (.lf 406468839 408615578) (.lf 449486060 451632798))) (.lf 619707586 624482898)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B4_sub_121_p0 c4_B4_sub_121_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B4_sub_121_p2 c4_B4_sub_121_p3))

private theorem c4_B4_sub_122_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 792793957 846902072) (.lf 874807125 935749671)) (.spT (.lf 785859899 823018095) (.lf 867155751 909394937))) (.lf 1184923937 1264727278)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_122_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 783118157 804948252) (.lf 865062559 889427018)) (.spT (.lf 785877851 793335002) (.lf 867175560 876326413))) (.lf 1184031781 1209648388)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_122 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 792793957 846902072) (.lf 874807125 935749671)) (.spT (.lf 785859899 823018095) (.lf 867155751 909394937))) (.lf 1184923937 1264727278)) (.spT (.spC (.spT (.lf 783118157 804948252) (.lf 865062559 889427018)) (.spT (.lf 785877851 793335002) (.lf 867175560 876326413))) (.lf 1184031781 1209648388))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B4_sub_122_p0 c4_B4_sub_122_p1)

private theorem c4_B4_sub_123_p0 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1488690648 1591938241) (.lf 1768615385 1903672607)) (.spT (.lf 1485218251 1520233260) (.lf 1772062978 1816639477))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_123_p1 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 2028727820 2197795286) (.spC (.lf 2278288908 2516562390) (.lf 2274094604 2474619350))) (.spT (.lf 2039213580 2092937686) (.lf 2290871820 2352984534))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_123 :
    evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1488690648 1591938241) (.lf 1768615385 1903672607)) (.spT (.lf 1485218251 1520233260) (.lf 1772062978 1816639477))) (.spC (.spT (.lf 2028727820 2197795286) (.spC (.lf 2278288908 2516562390) (.lf 2274094604 2474619350))) (.spT (.lf 2039213580 2092937686) (.lf 2290871820 2352984534)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B4_sub_123_p0 c4_B4_sub_123_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 127167472 134139020) (.lf 149334279 158055838)) (.spT (.lf 126671693 133212845) (.lf 148752079 156745889))) (.spC (.spT (.lf 125828053 132086018) (.lf 148101065 155516069)) (.spT (.lf 125686879 131371119) (.lf 147595601 154432931)))) (.spC (.spC (.spT (.lf 125031929 130431809) (.lf 147164018 153426186)) (.spT (.lf 124787965 129615228) (.lf 146876869 152564739))) (.spC (.spT (.lf 124423205 128966673) (.lf 146447543 151563071)) (.spT (.lf 124301817 128274340) (.lf 146304667 150848693))))) (.spC (.spC (.spC (.spT (.lf 124412048 127822925) (.lf 146098551 150080126)) (.spT (.lf 124229892 127142489) (.lf 145884644 149367103))) (.spC (.spT (.lf 124230011 126573023) (.lf 145884783 148797658)) (.spT (.lf 123945080 126003160) (.lf 145884783 148227795)))) (.spC (.spC (.spT (.lf 123944961 125504830) (.lf 145884644 147729443)) (.spT (.lf 123780792 125055730) (.lf 146027110 147302047))) (.spC (.spT (.lf 124126640 124973763) (.lf 146098482 146945605)) (.spT (.lf 124308555 124584702) (.lf 146312598 146588745)))))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 237847022 251233393) (.lf 237847022 251233393)) (.lf 348973990 348973990)) (.spT (.spC (.lf 236227441 248262019) (.lf 236227441 248262019)) (.lf 345050430 345050430))) (.spC (.spT (.lf 234851571 244452765) (.lf 341768149 341768149)) (.spT (.lf 233935971 241916848) (.lf 339087925 339087925)))) (.spC (.spC (.spT (.lf 233260369 239643981) (.lf 336978738 336978738)) (.spT (.lf 233032576 237257424) (.lf 335416801 335416801))) (.spC (.spT (.lf 233259924 235869124) (.lf 334384853 334384853)) (.spT (.lf 233402434 234389662) (.lf 333871651 333871651))))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 413247487 438962266) (.lf 456982102 485374511)) (.spT (.lf 410037798 432223998) (.lf 453432727 478275760))) (.lf 625482516 664778936)) (.spT (.spC (.spT (.lf 407942354 426828254) (.lf 451115519 471763589)) (.spT (.lf 406348829 421276730) (.lf 449353349 466036537))) (.lf 618195341 645875774))) (.spC (.spT (.spC (.spT (.lf 405675729 417226065) (.lf 448609014 461035539)) (.spT (.lf 405280334 413333598) (.lf 448171773 457100372))) (.lf 616415914 632132930)) (.spT (.spC (.spT (.lf 405676502 410232767) (.lf 448609869 454042324)) (.spT (.lf 406468839 408615578) (.lf 449486060 451632798))) (.lf 619707586 624482898)))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 792793957 846902072) (.lf 874807125 935749671)) (.spT (.lf 785859899 823018095) (.lf 867155751 909394937))) (.lf 1184923937 1264727278)) (.spT (.spC (.spT (.lf 783118157 804948252) (.lf 865062559 889427018)) (.spT (.lf 785877851 793335002) (.lf 867175560 876326413))) (.lf 1184031781 1209648388))) = true) ∧
    (evalC4Tree fn4_B4_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1488690648 1591938241) (.lf 1768615385 1903672607)) (.spT (.lf 1485218251 1520233260) (.lf 1772062978 1816639477))) (.spC (.spT (.lf 2028727820 2197795286) (.spC (.lf 2278288908 2516562390) (.lf 2274094604 2474619350))) (.spT (.lf 2039213580 2092937686) (.lf 2290871820 2352984534)))) = true) :=
  ⟨c4_B4_sub_119, c4_B4_sub_120, c4_B4_sub_121, c4_B4_sub_122, c4_B4_sub_123⟩
