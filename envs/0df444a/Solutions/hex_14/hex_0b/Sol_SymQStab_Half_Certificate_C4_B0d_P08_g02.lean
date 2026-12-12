-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P08_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:19.979014+00:00
-- url     : https://prove2.me/submissions/e767e54b-3684-4f00-b450-cd98ff8c4ef2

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_143_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 59934277 59934277) (.lf 63818272 66056960)) (.spT (.lf 59921693 59921693) (.lf 63818272 66056960))) (.spT (.lf 59904436 59904436) (.lf 63818272 66056960))) (.lf 85398128 85398128)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59884391 59884391) (.lf 63787202 66020778)) (.spT (.lf 59867656 59867656) (.lf 63787202 65989662))) (.lf 85432924 85432924)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59854148 59854148) (.lf 63818363 65984561)) (.spT (.lf 59843789 59843789) (.lf 63818363 65984561))) (.lf 85484130 85484130)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59836504 59836504) (.lf 63849525 65979459)) (.spT (.lf 59832219 59832219) (.lf 63849525 65948313))) (.lf 85550983 85550983)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59830866 59830866) (.lf 63849388 65942841)) (.spT (.lf 59832378 59832378) (.lf 63880564 65974017))) (.lf 85632779 85632779)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59836690 59836690) (.lf 63880595 65968701)) (.spT (.lf 59843741 59843741) (.lf 63911802 65968701))) (.lf 85728873 85728873)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59853472 59853472) (.lf 63942978 65969644)) (.spT (.lf 59865826 59865826) (.lf 63974231 66000897))) (.lf 85838668 85838668)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59880749 59880749) (.lf 64005392 65995293)) (.spT (.lf 59898187 59898187) (.lf 64036690 66026592))) (.lf 85961616 85961616)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59918091 59918091) (.lf 64066227 66050855)) (.spT (.lf 59940411 59940411) (.lf 64128914 66082198))) (.lf 86097209 86097209)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59965101 59965101) (.lf 64171600 66092876)) (.spT (.lf 59992116 59992116) (.lf 64202918 66155513))) (.lf 86244981 86244981)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60021412 60021412) (.lf 64245108 66149690)) (.spT (.lf 60052948 60052948) (.lf 64307725 66180999))) (.lf 86404499 86404499)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60086684 60086684) (.lf 64339340 66238071)) (.spT (.lf 60122581 60122581) (.lf 64433449 66269440))) (.lf 86575365 86575365)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p12 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60160601 60160601) (.lf 64465297 66321475)) (.spT (.lf 60200710 60200710) (.lf 64528190 66352921))) (.lf 86757209 86757209)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p13 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60242872 60242872) (.lf 64559821 66383857)) (.spT (.lf 60287054 60287054) (.lf 64654345 66446873))) (.lf 86949692 86949692)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p14 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60333225 60333225) (.lf 64717654 66504119)) (.spT (.lf 60381353 60381353) (.lf 64780824 66535704))) (.lf 87152498 87152498)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_143_p15 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60431408 60431408) (.lf 64844071 66592892)) (.spT (.lf 60483363 60483363) (.lf 64907395 66656216))) (.lf 87365336 87365336)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_143 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59934277 59934277) (.lf 63818272 66056960)) (.spT (.lf 59921693 59921693) (.lf 63818272 66056960))) (.spT (.lf 59904436 59904436) (.lf 63818272 66056960))) (.lf 85398128 85398128)) (.spT (.spC (.spT (.lf 59884391 59884391) (.lf 63787202 66020778)) (.spT (.lf 59867656 59867656) (.lf 63787202 65989662))) (.lf 85432924 85432924))) (.spC (.spT (.spC (.spT (.lf 59854148 59854148) (.lf 63818363 65984561)) (.spT (.lf 59843789 59843789) (.lf 63818363 65984561))) (.lf 85484130 85484130)) (.spT (.spC (.spT (.lf 59836504 59836504) (.lf 63849525 65979459)) (.spT (.lf 59832219 59832219) (.lf 63849525 65948313))) (.lf 85550983 85550983)))) (.spC (.spC (.spT (.spC (.spT (.lf 59830866 59830866) (.lf 63849388 65942841)) (.spT (.lf 59832378 59832378) (.lf 63880564 65974017))) (.lf 85632779 85632779)) (.spT (.spC (.spT (.lf 59836690 59836690) (.lf 63880595 65968701)) (.spT (.lf 59843741 59843741) (.lf 63911802 65968701))) (.lf 85728873 85728873))) (.spC (.spT (.spC (.spT (.lf 59853472 59853472) (.lf 63942978 65969644)) (.spT (.lf 59865826 59865826) (.lf 63974231 66000897))) (.lf 85838668 85838668)) (.spT (.spC (.spT (.lf 59880749 59880749) (.lf 64005392 65995293)) (.spT (.lf 59898187 59898187) (.lf 64036690 66026592))) (.lf 85961616 85961616))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59918091 59918091) (.lf 64066227 66050855)) (.spT (.lf 59940411 59940411) (.lf 64128914 66082198))) (.lf 86097209 86097209)) (.spT (.spC (.spT (.lf 59965101 59965101) (.lf 64171600 66092876)) (.spT (.lf 59992116 59992116) (.lf 64202918 66155513))) (.lf 86244981 86244981))) (.spC (.spT (.spC (.spT (.lf 60021412 60021412) (.lf 64245108 66149690)) (.spT (.lf 60052948 60052948) (.lf 64307725 66180999))) (.lf 86404499 86404499)) (.spT (.spC (.spT (.lf 60086684 60086684) (.lf 64339340 66238071)) (.spT (.lf 60122581 60122581) (.lf 64433449 66269440))) (.lf 86575365 86575365)))) (.spC (.spC (.spT (.spC (.spT (.lf 60160601 60160601) (.lf 64465297 66321475)) (.spT (.lf 60200710 60200710) (.lf 64528190 66352921))) (.lf 86757209 86757209)) (.spT (.spC (.spT (.lf 60242872 60242872) (.lf 64559821 66383857)) (.spT (.lf 60287054 60287054) (.lf 64654345 66446873))) (.lf 86949692 86949692))) (.spC (.spT (.spC (.spT (.lf 60333225 60333225) (.lf 64717654 66504119)) (.spT (.lf 60381353 60381353) (.lf 64780824 66535704))) (.lf 87152498 87152498)) (.spT (.spC (.spT (.lf 60431408 60431408) (.lf 64844071 66592892)) (.spT (.lf 60483363 60483363) (.lf 64907395 66656216))) (.lf 87365336 87365336)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p0 c4_B0d_sub_143_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p2 c4_B0d_sub_143_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p4 c4_B0d_sub_143_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p6 c4_B0d_sub_143_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p8 c4_B0d_sub_143_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p10 c4_B0d_sub_143_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p12 c4_B0d_sub_143_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) c4_B0d_sub_143_p14 c4_B0d_sub_143_p15))))

private theorem c4_B0d_sub_144_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105784050 105784050) (.lf 113535746 118082838)) (.spT (.lf 105878771 105878771) (.lf 113702221 118193821))) (.spC (.lf 153266690 159899043) (.lf 153266690 159899043))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_144_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105992570 105992570) (.lf 113868696 118281699)) (.spT (.lf 106124577 106124577) (.lf 114035740 118393062))) (.spC (.lf 153791319 160296721) (.lf 153791319 160296721))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_144_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106273989 106273989) (.lf 114257708 118536232)) (.spT (.lf 106440070 106440070) (.lf 114481305 118703929))) (.spC (.lf 154654790 161033888) (.lf 154654790 161033888))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_144_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106622143 106622143) (.lf 114722036 118919788)) (.spT (.lf 106819583 106819583) (.lf 115002256 119143964))) (.spC (.lf 155412159 161664729) (.lf 155412159 161664729))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_144_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107031815 107031815) (.lf 115336620 119359638)) (.spT (.lf 107258309 107258309) (.lf 115562107 119585125))) (.spC (.lf 156055691 162314660) (.lf 156055691 162314660))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_144_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107498576 107498576) (.lf 115901442 119823252)) (.spT (.lf 107752165 107752165) (.lf 116184681 120106491))) (.spC (.lf 157353322 163352088) (.lf 157353322 163352088))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_144_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108018660 108018660) (.lf 116468042 120326669)) (.spT (.lf 108297676 108297676) (.lf 116867296 120668886))) (.spC (.lf 158432306 164170638) (.lf 158432306 164170638))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_144_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108588860 108588860) (.lf 117226152 121011927)) (.spT (.lf 108891885 108891885) (.lf 117627219 121298403))) (.spC (.lf 159518522 165196888) (.lf 159518522 165196888))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_144 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105784050 105784050) (.lf 113535746 118082838)) (.spT (.lf 105878771 105878771) (.lf 113702221 118193821))) (.spC (.lf 153266690 159899043) (.lf 153266690 159899043))) (.spT (.spC (.spT (.lf 105992570 105992570) (.lf 113868696 118281699)) (.spT (.lf 106124577 106124577) (.lf 114035740 118393062))) (.spC (.lf 153791319 160296721) (.lf 153791319 160296721)))) (.spC (.spT (.spC (.spT (.lf 106273989 106273989) (.lf 114257708 118536232)) (.spT (.lf 106440070 106440070) (.lf 114481305 118703929))) (.spC (.lf 154654790 161033888) (.lf 154654790 161033888))) (.spT (.spC (.spT (.lf 106622143 106622143) (.lf 114722036 118919788)) (.spT (.lf 106819583 106819583) (.lf 115002256 119143964))) (.spC (.lf 155412159 161664729) (.lf 155412159 161664729))))) (.spC (.spC (.spT (.spC (.spT (.lf 107031815 107031815) (.lf 115336620 119359638)) (.spT (.lf 107258309 107258309) (.lf 115562107 119585125))) (.spC (.lf 156055691 162314660) (.lf 156055691 162314660))) (.spT (.spC (.spT (.lf 107498576 107498576) (.lf 115901442 119823252)) (.spT (.lf 107752165 107752165) (.lf 116184681 120106491))) (.spC (.lf 157353322 163352088) (.lf 157353322 163352088)))) (.spC (.spT (.spC (.spT (.lf 108018660 108018660) (.lf 116468042 120326669)) (.spT (.lf 108297676 108297676) (.lf 116867296 120668886))) (.spC (.lf 158432306 164170638) (.lf 158432306 164170638))) (.spT (.spC (.spT (.lf 108588860 108588860) (.lf 117226152 121011927)) (.spT (.lf 108891885 108891885) (.lf 117627219 121298403))) (.spC (.lf 159518522 165196888) (.lf 159518522 165196888)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B0d_sub_144_p0 c4_B0d_sub_144_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B0d_sub_144_p2 c4_B0d_sub_144_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B0d_sub_144_p4 c4_B0d_sub_144_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B0d_sub_144_p6 c4_B0d_sub_144_p7)))

private theorem c4_B0d_sub_145_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 197698914 197698914) (.lf 212376411 222930041)) (.spT (.lf 198489513 198489513) (.lf 213415435 223761260))) (.spC (.lf 290464803 307344931) (.lf 291603880 307914470))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_145_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 199396593 199396593) (.lf 214459358 224538996)) (.spT (.lf 200410996 200410996) (.lf 215826010 225590268))) (.spC (.lf 293744686 309750380) (.lf 295041254 309894444))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_145_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201525006 201525006) (.lf 217192873 226859139)) (.spT (.lf 202732109 202732109) (.lf 218683412 227923810))) (.spC (.lf 297780577 312931870) (.lf 298801872 312931870))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_145_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204026805 204026805) (.lf 220396308 229518307)) (.spT (.lf 205404453 205404453) (.lf 221800794 230706719))) (.spC (.lf 302172621 316712497) (.lf 303208980 316860548))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_145 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 197698914 197698914) (.lf 212376411 222930041)) (.spT (.lf 198489513 198489513) (.lf 213415435 223761260))) (.spC (.lf 290464803 307344931) (.lf 291603880 307914470))) (.spT (.spC (.spT (.lf 199396593 199396593) (.lf 214459358 224538996)) (.spT (.lf 200410996 200410996) (.lf 215826010 225590268))) (.spC (.lf 293744686 309750380) (.lf 295041254 309894444)))) (.spC (.spT (.spC (.spT (.lf 201525006 201525006) (.lf 217192873 226859139)) (.spT (.lf 202732109 202732109) (.lf 218683412 227923810))) (.spC (.lf 297780577 312931870) (.lf 298801872 312931870))) (.spT (.spC (.spT (.lf 204026805 204026805) (.lf 220396308 229518307)) (.spT (.lf 205404453 205404453) (.lf 221800794 230706719))) (.spC (.lf 302172621 316712497) (.lf 303208980 316860548))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B0d_sub_145_p0 c4_B0d_sub_145_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B0d_sub_145_p2 c4_B0d_sub_145_p3))

private theorem c4_B0d_sub_146_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 368784476 392652573) (.lf 445084712 478490339)) (.spT (.lf 373876175 396073167) (.lf 451229866 483096069))) (.spC (.spT (.lf 521903170 564425720) (.lf 559025990 607007778)) (.spT (.lf 527728148 569359711) (.lf 566450339 612507296)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_146_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 378101667 400151730) (.lf 458305050 488539133)) (.spT (.lf 384067768 405239704) (.lf 465536688 494190464))) (.spC (.spT (.lf 537405245 575328189) (.lf 575630723 619175060)) (.spT (.lf 546657180 583078689) (.lf 585540745 626536791)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_146 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 368784476 392652573) (.lf 445084712 478490339)) (.spT (.lf 373876175 396073167) (.lf 451229866 483096069))) (.spC (.spT (.lf 521903170 564425720) (.lf 559025990 607007778)) (.spT (.lf 527728148 569359711) (.lf 566450339 612507296)))) (.spT (.spC (.spT (.lf 378101667 400151730) (.lf 458305050 488539133)) (.spT (.lf 384067768 405239704) (.lf 465536688 494190464))) (.spC (.spT (.lf 537405245 575328189) (.lf 575630723 619175060)) (.spT (.lf 546657180 583078689) (.lf 585540745 626536791))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B0d_sub_146_p0 c4_B0d_sub_146_p1)

private theorem c4_B0d_sub_147_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 711800704 782811759) (.lf 711800704 782811759)) (.lf 857535762 956159775)) (.spT (.spC (.lf 735188928 799552419) (.lf 735188928 799552419)) (.lf 885550496 976029417))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_147_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 997742795 1130188131) (.lf 1068711948 1217855908)) (.spT (.lf 1032408974 1151635943) (.lf 1104688390 1239018520))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_147 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 711800704 782811759) (.lf 711800704 782811759)) (.lf 857535762 956159775)) (.spT (.spC (.lf 735188928 799552419) (.lf 735188928 799552419)) (.lf 885550496 976029417))) (.spC (.spT (.lf 997742795 1130188131) (.lf 1068711948 1217855908)) (.spT (.lf 1032408974 1151635943) (.lf 1104688390 1239018520)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0d_sub_147_p0 c4_B0d_sub_147_p1)

theorem c4_B0d_sub_148 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1335462161 1564822035) (.lf 1353973518 1574077713)) (.spC (.lf 1615470549 1922740421) (.lf 1615470549 1922740421))) (.spT (.spC (.lf 1842880518 2256373654) (.lf 1842880518 2256373654)) (.spC (.lf 2064637925 2585186360) (.lf 2064637925 2585186360)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59934277 59934277) (.lf 63818272 66056960)) (.spT (.lf 59921693 59921693) (.lf 63818272 66056960))) (.spT (.lf 59904436 59904436) (.lf 63818272 66056960))) (.lf 85398128 85398128)) (.spT (.spC (.spT (.lf 59884391 59884391) (.lf 63787202 66020778)) (.spT (.lf 59867656 59867656) (.lf 63787202 65989662))) (.lf 85432924 85432924))) (.spC (.spT (.spC (.spT (.lf 59854148 59854148) (.lf 63818363 65984561)) (.spT (.lf 59843789 59843789) (.lf 63818363 65984561))) (.lf 85484130 85484130)) (.spT (.spC (.spT (.lf 59836504 59836504) (.lf 63849525 65979459)) (.spT (.lf 59832219 59832219) (.lf 63849525 65948313))) (.lf 85550983 85550983)))) (.spC (.spC (.spT (.spC (.spT (.lf 59830866 59830866) (.lf 63849388 65942841)) (.spT (.lf 59832378 59832378) (.lf 63880564 65974017))) (.lf 85632779 85632779)) (.spT (.spC (.spT (.lf 59836690 59836690) (.lf 63880595 65968701)) (.spT (.lf 59843741 59843741) (.lf 63911802 65968701))) (.lf 85728873 85728873))) (.spC (.spT (.spC (.spT (.lf 59853472 59853472) (.lf 63942978 65969644)) (.spT (.lf 59865826 59865826) (.lf 63974231 66000897))) (.lf 85838668 85838668)) (.spT (.spC (.spT (.lf 59880749 59880749) (.lf 64005392 65995293)) (.spT (.lf 59898187 59898187) (.lf 64036690 66026592))) (.lf 85961616 85961616))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59918091 59918091) (.lf 64066227 66050855)) (.spT (.lf 59940411 59940411) (.lf 64128914 66082198))) (.lf 86097209 86097209)) (.spT (.spC (.spT (.lf 59965101 59965101) (.lf 64171600 66092876)) (.spT (.lf 59992116 59992116) (.lf 64202918 66155513))) (.lf 86244981 86244981))) (.spC (.spT (.spC (.spT (.lf 60021412 60021412) (.lf 64245108 66149690)) (.spT (.lf 60052948 60052948) (.lf 64307725 66180999))) (.lf 86404499 86404499)) (.spT (.spC (.spT (.lf 60086684 60086684) (.lf 64339340 66238071)) (.spT (.lf 60122581 60122581) (.lf 64433449 66269440))) (.lf 86575365 86575365)))) (.spC (.spC (.spT (.spC (.spT (.lf 60160601 60160601) (.lf 64465297 66321475)) (.spT (.lf 60200710 60200710) (.lf 64528190 66352921))) (.lf 86757209 86757209)) (.spT (.spC (.spT (.lf 60242872 60242872) (.lf 64559821 66383857)) (.spT (.lf 60287054 60287054) (.lf 64654345 66446873))) (.lf 86949692 86949692))) (.spC (.spT (.spC (.spT (.lf 60333225 60333225) (.lf 64717654 66504119)) (.spT (.lf 60381353 60381353) (.lf 64780824 66535704))) (.lf 87152498 87152498)) (.spT (.spC (.spT (.lf 60431408 60431408) (.lf 64844071 66592892)) (.spT (.lf 60483363 60483363) (.lf 64907395 66656216))) (.lf 87365336 87365336)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105784050 105784050) (.lf 113535746 118082838)) (.spT (.lf 105878771 105878771) (.lf 113702221 118193821))) (.spC (.lf 153266690 159899043) (.lf 153266690 159899043))) (.spT (.spC (.spT (.lf 105992570 105992570) (.lf 113868696 118281699)) (.spT (.lf 106124577 106124577) (.lf 114035740 118393062))) (.spC (.lf 153791319 160296721) (.lf 153791319 160296721)))) (.spC (.spT (.spC (.spT (.lf 106273989 106273989) (.lf 114257708 118536232)) (.spT (.lf 106440070 106440070) (.lf 114481305 118703929))) (.spC (.lf 154654790 161033888) (.lf 154654790 161033888))) (.spT (.spC (.spT (.lf 106622143 106622143) (.lf 114722036 118919788)) (.spT (.lf 106819583 106819583) (.lf 115002256 119143964))) (.spC (.lf 155412159 161664729) (.lf 155412159 161664729))))) (.spC (.spC (.spT (.spC (.spT (.lf 107031815 107031815) (.lf 115336620 119359638)) (.spT (.lf 107258309 107258309) (.lf 115562107 119585125))) (.spC (.lf 156055691 162314660) (.lf 156055691 162314660))) (.spT (.spC (.spT (.lf 107498576 107498576) (.lf 115901442 119823252)) (.spT (.lf 107752165 107752165) (.lf 116184681 120106491))) (.spC (.lf 157353322 163352088) (.lf 157353322 163352088)))) (.spC (.spT (.spC (.spT (.lf 108018660 108018660) (.lf 116468042 120326669)) (.spT (.lf 108297676 108297676) (.lf 116867296 120668886))) (.spC (.lf 158432306 164170638) (.lf 158432306 164170638))) (.spT (.spC (.spT (.lf 108588860 108588860) (.lf 117226152 121011927)) (.spT (.lf 108891885 108891885) (.lf 117627219 121298403))) (.spC (.lf 159518522 165196888) (.lf 159518522 165196888)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 197698914 197698914) (.lf 212376411 222930041)) (.spT (.lf 198489513 198489513) (.lf 213415435 223761260))) (.spC (.lf 290464803 307344931) (.lf 291603880 307914470))) (.spT (.spC (.spT (.lf 199396593 199396593) (.lf 214459358 224538996)) (.spT (.lf 200410996 200410996) (.lf 215826010 225590268))) (.spC (.lf 293744686 309750380) (.lf 295041254 309894444)))) (.spC (.spT (.spC (.spT (.lf 201525006 201525006) (.lf 217192873 226859139)) (.spT (.lf 202732109 202732109) (.lf 218683412 227923810))) (.spC (.lf 297780577 312931870) (.lf 298801872 312931870))) (.spT (.spC (.spT (.lf 204026805 204026805) (.lf 220396308 229518307)) (.spT (.lf 205404453 205404453) (.lf 221800794 230706719))) (.spC (.lf 302172621 316712497) (.lf 303208980 316860548))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 368784476 392652573) (.lf 445084712 478490339)) (.spT (.lf 373876175 396073167) (.lf 451229866 483096069))) (.spC (.spT (.lf 521903170 564425720) (.lf 559025990 607007778)) (.spT (.lf 527728148 569359711) (.lf 566450339 612507296)))) (.spT (.spC (.spT (.lf 378101667 400151730) (.lf 458305050 488539133)) (.spT (.lf 384067768 405239704) (.lf 465536688 494190464))) (.spC (.spT (.lf 537405245 575328189) (.lf 575630723 619175060)) (.spT (.lf 546657180 583078689) (.lf 585540745 626536791))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 711800704 782811759) (.lf 711800704 782811759)) (.lf 857535762 956159775)) (.spT (.spC (.lf 735188928 799552419) (.lf 735188928 799552419)) (.lf 885550496 976029417))) (.spC (.spT (.lf 997742795 1130188131) (.lf 1068711948 1217855908)) (.spT (.lf 1032408974 1151635943) (.lf 1104688390 1239018520)))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1335462161 1564822035) (.lf 1353973518 1574077713)) (.spC (.lf 1615470549 1922740421) (.lf 1615470549 1922740421))) (.spT (.spC (.lf 1842880518 2256373654) (.lf 1842880518 2256373654)) (.spC (.lf 2064637925 2585186360) (.lf 2064637925 2585186360)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) :=
  ⟨c4_B0d_sub_143, c4_B0d_sub_144, c4_B0d_sub_145, c4_B0d_sub_146, c4_B0d_sub_147, c4_B0d_sub_148, c4_B0d_bot_s1_3⟩
