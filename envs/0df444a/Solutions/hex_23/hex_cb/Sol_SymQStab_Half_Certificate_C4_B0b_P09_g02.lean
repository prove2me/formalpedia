-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P09_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:45.364829+00:00
-- url     : https://prove2.me/submissions/11090bf1-18ac-4b2c-bc33-6744fefa7b4f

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_143_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56600282 56600282) (.lf 60909726 62164065)) (.spT (.lf 56567700 56567700) (.lf 60909726 62134338))) (.lf 81372140 81372140)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56536316 56536316) (.lf 60879999 62104747)) (.spT (.lf 56506109 56506109) (.lf 60850287 62075035))) (.lf 81328299 81328299)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56477061 56477061) (.lf 60820575 62045575)) (.spT (.lf 56449153 56449153) (.lf 60790892 62015892))) (.lf 81290438 81290438)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56422366 56422366) (.lf 60771507 61981430)) (.spT (.lf 56396682 56396682) (.lf 60741892 61951814))) (.lf 81258367 81258367)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56372084 56372084) (.lf 60731570 61922225)) (.spT (.lf 56348554 56348554) (.lf 60701901 61892557))) (.lf 81231904 81231904)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56326077 56326077) (.lf 60712218 61887946)) (.spT (.lf 56304636 56304636) (.lf 60682631 61858359))) (.lf 81210877 81210877)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56284214 56284214) (.lf 60653001 61828854)) (.spT (.lf 56264796 56264796) (.lf 60653001 61828854))) (.lf 81195120 81195120)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56246368 56246368) (.lf 60623429 61809497)) (.spT (.lf 56228914 56228914) (.lf 60623429 61779925))) (.lf 81184478 81184478)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56212419 56212419) (.lf 60623486 61745655)) (.spT (.lf 56196871 56196871) (.lf 60593914 61745655))) (.lf 81178800 81178800)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56182254 56182254) (.lf 60593885 61716188)) (.spT (.lf 56168555 56168555) (.lf 60593885 61716188))) (.lf 81177944 81177944)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56155761 56155761) (.lf 60564342 61716202)) (.spT (.lf 56143860 56143860) (.lf 60564342 61686644))) (.lf 81181773 81181773)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56132838 56132838) (.lf 60564342 61686644)) (.spT (.lf 56122683 56122683) (.lf 60564342 61686644))) (.lf 81190158 81190158)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p12 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56113383 56113383) (.lf 60564356 61681685)) (.spT (.lf 56104927 56104927) (.lf 60564356 61652113))) (.lf 81202974 81202974)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p13 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56097303 56097303) (.lf 60564356 61652113)) (.spT (.lf 56090499 56090499) (.lf 60564356 61652113))) (.lf 81220102 81220102)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p14 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56084504 56084504) (.lf 60564342 61652115)) (.spT (.lf 56079309 56079309) (.lf 60564342 61652115))) (.lf 80385399 82023757)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_143_p15 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 56074901 56074901) (.lf 60564342 61647139)) (.spT (.lf 56071272 56071272) (.lf 60564342 61647139))) (.lf 80424669 82028733)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_143 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56600282 56600282) (.lf 60909726 62164065)) (.spT (.lf 56567700 56567700) (.lf 60909726 62134338))) (.lf 81372140 81372140)) (.spT (.spC (.spT (.lf 56536316 56536316) (.lf 60879999 62104747)) (.spT (.lf 56506109 56506109) (.lf 60850287 62075035))) (.lf 81328299 81328299))) (.spC (.spT (.spC (.spT (.lf 56477061 56477061) (.lf 60820575 62045575)) (.spT (.lf 56449153 56449153) (.lf 60790892 62015892))) (.lf 81290438 81290438)) (.spT (.spC (.spT (.lf 56422366 56422366) (.lf 60771507 61981430)) (.spT (.lf 56396682 56396682) (.lf 60741892 61951814))) (.lf 81258367 81258367)))) (.spC (.spC (.spT (.spC (.spT (.lf 56372084 56372084) (.lf 60731570 61922225)) (.spT (.lf 56348554 56348554) (.lf 60701901 61892557))) (.lf 81231904 81231904)) (.spT (.spC (.spT (.lf 56326077 56326077) (.lf 60712218 61887946)) (.spT (.lf 56304636 56304636) (.lf 60682631 61858359))) (.lf 81210877 81210877))) (.spC (.spT (.spC (.spT (.lf 56284214 56284214) (.lf 60653001 61828854)) (.spT (.lf 56264796 56264796) (.lf 60653001 61828854))) (.lf 81195120 81195120)) (.spT (.spC (.spT (.lf 56246368 56246368) (.lf 60623429 61809497)) (.spT (.lf 56228914 56228914) (.lf 60623429 61779925))) (.lf 81184478 81184478))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56212419 56212419) (.lf 60623486 61745655)) (.spT (.lf 56196871 56196871) (.lf 60593914 61745655))) (.lf 81178800 81178800)) (.spT (.spC (.spT (.lf 56182254 56182254) (.lf 60593885 61716188)) (.spT (.lf 56168555 56168555) (.lf 60593885 61716188))) (.lf 81177944 81177944))) (.spC (.spT (.spC (.spT (.lf 56155761 56155761) (.lf 60564342 61716202)) (.spT (.lf 56143860 56143860) (.lf 60564342 61686644))) (.lf 81181773 81181773)) (.spT (.spC (.spT (.lf 56132838 56132838) (.lf 60564342 61686644)) (.spT (.lf 56122683 56122683) (.lf 60564342 61686644))) (.lf 81190158 81190158)))) (.spC (.spC (.spT (.spC (.spT (.lf 56113383 56113383) (.lf 60564356 61681685)) (.spT (.lf 56104927 56104927) (.lf 60564356 61652113))) (.lf 81202974 81202974)) (.spT (.spC (.spT (.lf 56097303 56097303) (.lf 60564356 61652113)) (.spT (.lf 56090499 56090499) (.lf 60564356 61652113))) (.lf 81220102 81220102))) (.spC (.spT (.spC (.spT (.lf 56084504 56084504) (.lf 60564342 61652115)) (.spT (.lf 56079309 56079309) (.lf 60564342 61652115))) (.lf 80385399 82023757)) (.spT (.spC (.spT (.lf 56074901 56074901) (.lf 60564342 61647139)) (.spT (.lf 56071272 56071272) (.lf 60564342 61647139))) (.lf 80424669 82028733)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p0 c4_B0b_sub_143_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p2 c4_B0b_sub_143_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p4 c4_B0b_sub_143_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p6 c4_B0b_sub_143_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p8 c4_B0b_sub_143_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p10 c4_B0b_sub_143_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p12 c4_B0b_sub_143_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) c4_B0b_sub_143_p14 c4_B0b_sub_143_p15))))

private theorem c4_B0b_sub_144_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102853652 102853652) (.lf 122618215 122618215)) (.spT (.lf 102670130 102670130) (.lf 122426987 122426987))) (.spC (.spT (.lf 142382779 142382779) (.lf 149790136 154659860)) (.spT (.lf 142183844 142183844) (.lf 149570824 154440548)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_144_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102499414 102499414) (.lf 122250447 122250447)) (.spT (.lf 102340968 102340968) (.lf 122087982 122087982))) (.spC (.spT (.lf 142001480 142001480) (.lf 149351940 154282564)) (.spT (.lf 141834995 141834995) (.lf 149206160 154136783)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_144_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 102194289 102194289) (.lf 121939014 121939014)) (.spT (.lf 102058902 102058902) (.lf 121802999 121802999))) (.spC (.spT (.lf 141683738 141683738) (.lf 148988057 153951466)) (.spT (.lf 141547096 141547096) (.lf 148842632 153806041)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_144_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101934358 101934358) (.lf 121679425 121679425)) (.spT (.lf 101820235 101820235) (.lf 121567806 121567806))) (.spC (.spT (.lf 141424492 141424492) (.lf 148769919 153668668)) (.spT (.lf 141315378 141315378) (.lf 148697313 153596062)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_144_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101716133 101716133) (.lf 121467687 121467687)) (.spT (.lf 101621675 101621675) (.lf 121378635 121378635))) (.spC (.spT (.lf 141219242 141219242) (.lf 148625767 153459988)) (.spT (.lf 141135595 141135595) (.lf 148553267 153314987)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_144_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101536504 101536504) (.lf 121300241 121300241)) (.spT (.lf 101460283 101460283) (.lf 121232119 121232119))) (.spC (.spT (.lf 141063979 141063979) (.lf 148480696 153250903)) (.spT (.lf 141003956 141003956) (.lf 148480696 153178473)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_144_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101392691 101392691) (.lf 121173903 121173903)) (.spT (.lf 101333424 101333424) (.lf 121125246 121125246))) (.spC (.spT (.lf 140955116 140955116) (.lf 148443144 153115199)) (.spT (.lf 140917067 140917067) (.lf 148443144 153042682)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_144_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101282197 101282197) (.lf 121085818 121085818)) (.spT (.lf 101238735 101238735) (.lf 121055308 121055308))) (.spC (.spT (.lf 140889439 140889439) (.lf 148443144 153051722)) (.spT (.lf 140871881 140871881) (.lf 148443144 152979240)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_144 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102853652 102853652) (.lf 122618215 122618215)) (.spT (.lf 102670130 102670130) (.lf 122426987 122426987))) (.spC (.spT (.lf 142382779 142382779) (.lf 149790136 154659860)) (.spT (.lf 142183844 142183844) (.lf 149570824 154440548)))) (.spT (.spC (.spT (.lf 102499414 102499414) (.lf 122250447 122250447)) (.spT (.lf 102340968 102340968) (.lf 122087982 122087982))) (.spC (.spT (.lf 142001480 142001480) (.lf 149351940 154282564)) (.spT (.lf 141834995 141834995) (.lf 149206160 154136783))))) (.spC (.spT (.spC (.spT (.lf 102194289 102194289) (.lf 121939014 121939014)) (.spT (.lf 102058902 102058902) (.lf 121802999 121802999))) (.spC (.spT (.lf 141683738 141683738) (.lf 148988057 153951466)) (.spT (.lf 141547096 141547096) (.lf 148842632 153806041)))) (.spT (.spC (.spT (.lf 101934358 101934358) (.lf 121679425 121679425)) (.spT (.lf 101820235 101820235) (.lf 121567806 121567806))) (.spC (.spT (.lf 141424492 141424492) (.lf 148769919 153668668)) (.spT (.lf 141315378 141315378) (.lf 148697313 153596062)))))) (.spC (.spC (.spT (.spC (.spT (.lf 101716133 101716133) (.lf 121467687 121467687)) (.spT (.lf 101621675 101621675) (.lf 121378635 121378635))) (.spC (.spT (.lf 141219242 141219242) (.lf 148625767 153459988)) (.spT (.lf 141135595 141135595) (.lf 148553267 153314987)))) (.spT (.spC (.spT (.lf 101536504 101536504) (.lf 121300241 121300241)) (.spT (.lf 101460283 101460283) (.lf 121232119 121232119))) (.spC (.spT (.lf 141063979 141063979) (.lf 148480696 153250903)) (.spT (.lf 141003956 141003956) (.lf 148480696 153178473))))) (.spC (.spT (.spC (.spT (.lf 101392691 101392691) (.lf 121173903 121173903)) (.spT (.lf 101333424 101333424) (.lf 121125246 121125246))) (.spC (.spT (.lf 140955116 140955116) (.lf 148443144 153115199)) (.spT (.lf 140917067 140917067) (.lf 148443144 153042682)))) (.spT (.spC (.spT (.lf 101282197 101282197) (.lf 121085818 121085818)) (.spT (.lf 101238735 101238735) (.lf 121055308 121055308))) (.spC (.spT (.lf 140889439 140889439) (.lf 148443144 153051722)) (.spT (.lf 140871881 140871881) (.lf 148443144 152979240))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B0b_sub_144_p0 c4_B0b_sub_144_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B0b_sub_144_p2 c4_B0b_sub_144_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B0b_sub_144_p4 c4_B0b_sub_144_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B0b_sub_144_p6 c4_B0b_sub_144_p7)))

private theorem c4_B0b_sub_145_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101202779 101202779) (.lf 121033419 121033419)) (.spT (.lf 101174084 101174084) (.lf 121019870 121019870))) (.spC (.spT (.lf 140864058 140864058) (.lf 148443463 152989374)) (.spT (.lf 140865655 140865655) (.lf 148443463 152916892)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_145_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101152415 101152415) (.lf 121014393 121014393)) (.spT (.lf 101137550 101137550) (.lf 121016734 121016734))) (.spC (.spT (.lf 140876371 140876371) (.lf 148515981 152926777)) (.spT (.lf 140895918 140895918) (.lf 148515981 152926777)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_145_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101129278 101129278) (.lf 121026652 121026652)) (.spT (.lf 101127396 101127396) (.lf 121043915 121043915))) (.spC (.spT (.lf 140924025 140924025) (.lf 148588498 153009215)) (.spT (.lf 140960434 140960434) (.lf 148661051 153009215)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_145_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101131712 101131712) (.lf 121068304 121068304)) (.spT (.lf 101142045 101142045) (.lf 121099611 121099611))) (.spC (.spT (.lf 141004896 141004896) (.lf 148733675 153019550)) (.spT (.lf 141057178 141057178) (.lf 148806299 153092174)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_145_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101158218 101158218) (.lf 121137636 121137636)) (.spT (.lf 101180067 101180067) (.lf 121182190 121182190))) (.spC (.spT (.lf 141117054 141117054) (.lf 148912596 153174902)) (.spT (.lf 141184313 141184313) (.lf 148985414 153174902)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_145_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101207432 101207432) (.lf 121233091 121233091)) (.spT (.lf 101240162 101240162) (.lf 121290167 121290167))) (.spC (.spT (.lf 141258750 141258750) (.lf 149130978 153258023)) (.spT (.lf 141340171 141340171) (.lf 149203867 153330912)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_145_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101278113 101278113) (.lf 121353251 121353251)) (.spT (.lf 101321145 101321145) (.lf 121422188 121422188))) (.spC (.spT (.lf 141428390 141428390) (.lf 149349681 153483277)) (.spT (.lf 141523231 141523231) (.lf 149422677 153556273)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_145_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 101369128 101369128) (.lf 121496826 121496826)) (.spT (.lf 101421934 101421934) (.lf 121577021 121577021))) (.spC (.spT (.lf 141624524 141624524) (.lf 149533993 153596129)) (.spT (.lf 141732107 141732107) (.lf 149679951 153742087)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_145 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101202779 101202779) (.lf 121033419 121033419)) (.spT (.lf 101174084 101174084) (.lf 121019870 121019870))) (.spC (.spT (.lf 140864058 140864058) (.lf 148443463 152989374)) (.spT (.lf 140865655 140865655) (.lf 148443463 152916892)))) (.spT (.spC (.spT (.lf 101152415 101152415) (.lf 121014393 121014393)) (.spT (.lf 101137550 101137550) (.lf 121016734 121016734))) (.spC (.spT (.lf 140876371 140876371) (.lf 148515981 152926777)) (.spT (.lf 140895918 140895918) (.lf 148515981 152926777))))) (.spC (.spT (.spC (.spT (.lf 101129278 101129278) (.lf 121026652 121026652)) (.spT (.lf 101127396 101127396) (.lf 121043915 121043915))) (.spC (.spT (.lf 140924025 140924025) (.lf 148588498 153009215)) (.spT (.lf 140960434 140960434) (.lf 148661051 153009215)))) (.spT (.spC (.spT (.lf 101131712 101131712) (.lf 121068304 121068304)) (.spT (.lf 101142045 101142045) (.lf 121099611 121099611))) (.spC (.spT (.lf 141004896 141004896) (.lf 148733675 153019550)) (.spT (.lf 141057178 141057178) (.lf 148806299 153092174)))))) (.spC (.spC (.spT (.spC (.spT (.lf 101158218 101158218) (.lf 121137636 121137636)) (.spT (.lf 101180067 101180067) (.lf 121182190 121182190))) (.spC (.spT (.lf 141117054 141117054) (.lf 148912596 153174902)) (.spT (.lf 141184313 141184313) (.lf 148985414 153174902)))) (.spT (.spC (.spT (.lf 101207432 101207432) (.lf 121233091 121233091)) (.spT (.lf 101240162 101240162) (.lf 121290167 121290167))) (.spC (.spT (.lf 141258750 141258750) (.lf 149130978 153258023)) (.spT (.lf 141340171 141340171) (.lf 149203867 153330912))))) (.spC (.spT (.spC (.spT (.lf 101278113 101278113) (.lf 121353251 121353251)) (.spT (.lf 101321145 101321145) (.lf 121422188 121422188))) (.spC (.spT (.lf 141428390 141428390) (.lf 149349681 153483277)) (.spT (.lf 141523231 141523231) (.lf 149422677 153556273)))) (.spT (.spC (.spT (.lf 101369128 101369128) (.lf 121496826 121496826)) (.spT (.lf 101421934 101421934) (.lf 121577021 121577021))) (.spC (.spT (.lf 141624524 141624524) (.lf 149533993 153596129)) (.spT (.lf 141732107 141732107) (.lf 149679951 153742087))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B0b_sub_145_p0 c4_B0b_sub_145_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B0b_sub_145_p2 c4_B0b_sub_145_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B0b_sub_145_p4 c4_B0b_sub_145_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B0b_sub_145_p6 c4_B0b_sub_145_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56600282 56600282) (.lf 60909726 62164065)) (.spT (.lf 56567700 56567700) (.lf 60909726 62134338))) (.lf 81372140 81372140)) (.spT (.spC (.spT (.lf 56536316 56536316) (.lf 60879999 62104747)) (.spT (.lf 56506109 56506109) (.lf 60850287 62075035))) (.lf 81328299 81328299))) (.spC (.spT (.spC (.spT (.lf 56477061 56477061) (.lf 60820575 62045575)) (.spT (.lf 56449153 56449153) (.lf 60790892 62015892))) (.lf 81290438 81290438)) (.spT (.spC (.spT (.lf 56422366 56422366) (.lf 60771507 61981430)) (.spT (.lf 56396682 56396682) (.lf 60741892 61951814))) (.lf 81258367 81258367)))) (.spC (.spC (.spT (.spC (.spT (.lf 56372084 56372084) (.lf 60731570 61922225)) (.spT (.lf 56348554 56348554) (.lf 60701901 61892557))) (.lf 81231904 81231904)) (.spT (.spC (.spT (.lf 56326077 56326077) (.lf 60712218 61887946)) (.spT (.lf 56304636 56304636) (.lf 60682631 61858359))) (.lf 81210877 81210877))) (.spC (.spT (.spC (.spT (.lf 56284214 56284214) (.lf 60653001 61828854)) (.spT (.lf 56264796 56264796) (.lf 60653001 61828854))) (.lf 81195120 81195120)) (.spT (.spC (.spT (.lf 56246368 56246368) (.lf 60623429 61809497)) (.spT (.lf 56228914 56228914) (.lf 60623429 61779925))) (.lf 81184478 81184478))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 56212419 56212419) (.lf 60623486 61745655)) (.spT (.lf 56196871 56196871) (.lf 60593914 61745655))) (.lf 81178800 81178800)) (.spT (.spC (.spT (.lf 56182254 56182254) (.lf 60593885 61716188)) (.spT (.lf 56168555 56168555) (.lf 60593885 61716188))) (.lf 81177944 81177944))) (.spC (.spT (.spC (.spT (.lf 56155761 56155761) (.lf 60564342 61716202)) (.spT (.lf 56143860 56143860) (.lf 60564342 61686644))) (.lf 81181773 81181773)) (.spT (.spC (.spT (.lf 56132838 56132838) (.lf 60564342 61686644)) (.spT (.lf 56122683 56122683) (.lf 60564342 61686644))) (.lf 81190158 81190158)))) (.spC (.spC (.spT (.spC (.spT (.lf 56113383 56113383) (.lf 60564356 61681685)) (.spT (.lf 56104927 56104927) (.lf 60564356 61652113))) (.lf 81202974 81202974)) (.spT (.spC (.spT (.lf 56097303 56097303) (.lf 60564356 61652113)) (.spT (.lf 56090499 56090499) (.lf 60564356 61652113))) (.lf 81220102 81220102))) (.spC (.spT (.spC (.spT (.lf 56084504 56084504) (.lf 60564342 61652115)) (.spT (.lf 56079309 56079309) (.lf 60564342 61652115))) (.lf 80385399 82023757)) (.spT (.spC (.spT (.lf 56074901 56074901) (.lf 60564342 61647139)) (.spT (.lf 56071272 56071272) (.lf 60564342 61647139))) (.lf 80424669 82028733)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 102853652 102853652) (.lf 122618215 122618215)) (.spT (.lf 102670130 102670130) (.lf 122426987 122426987))) (.spC (.spT (.lf 142382779 142382779) (.lf 149790136 154659860)) (.spT (.lf 142183844 142183844) (.lf 149570824 154440548)))) (.spT (.spC (.spT (.lf 102499414 102499414) (.lf 122250447 122250447)) (.spT (.lf 102340968 102340968) (.lf 122087982 122087982))) (.spC (.spT (.lf 142001480 142001480) (.lf 149351940 154282564)) (.spT (.lf 141834995 141834995) (.lf 149206160 154136783))))) (.spC (.spT (.spC (.spT (.lf 102194289 102194289) (.lf 121939014 121939014)) (.spT (.lf 102058902 102058902) (.lf 121802999 121802999))) (.spC (.spT (.lf 141683738 141683738) (.lf 148988057 153951466)) (.spT (.lf 141547096 141547096) (.lf 148842632 153806041)))) (.spT (.spC (.spT (.lf 101934358 101934358) (.lf 121679425 121679425)) (.spT (.lf 101820235 101820235) (.lf 121567806 121567806))) (.spC (.spT (.lf 141424492 141424492) (.lf 148769919 153668668)) (.spT (.lf 141315378 141315378) (.lf 148697313 153596062)))))) (.spC (.spC (.spT (.spC (.spT (.lf 101716133 101716133) (.lf 121467687 121467687)) (.spT (.lf 101621675 101621675) (.lf 121378635 121378635))) (.spC (.spT (.lf 141219242 141219242) (.lf 148625767 153459988)) (.spT (.lf 141135595 141135595) (.lf 148553267 153314987)))) (.spT (.spC (.spT (.lf 101536504 101536504) (.lf 121300241 121300241)) (.spT (.lf 101460283 101460283) (.lf 121232119 121232119))) (.spC (.spT (.lf 141063979 141063979) (.lf 148480696 153250903)) (.spT (.lf 141003956 141003956) (.lf 148480696 153178473))))) (.spC (.spT (.spC (.spT (.lf 101392691 101392691) (.lf 121173903 121173903)) (.spT (.lf 101333424 101333424) (.lf 121125246 121125246))) (.spC (.spT (.lf 140955116 140955116) (.lf 148443144 153115199)) (.spT (.lf 140917067 140917067) (.lf 148443144 153042682)))) (.spT (.spC (.spT (.lf 101282197 101282197) (.lf 121085818 121085818)) (.spT (.lf 101238735 101238735) (.lf 121055308 121055308))) (.spC (.spT (.lf 140889439 140889439) (.lf 148443144 153051722)) (.spT (.lf 140871881 140871881) (.lf 148443144 152979240))))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 101202779 101202779) (.lf 121033419 121033419)) (.spT (.lf 101174084 101174084) (.lf 121019870 121019870))) (.spC (.spT (.lf 140864058 140864058) (.lf 148443463 152989374)) (.spT (.lf 140865655 140865655) (.lf 148443463 152916892)))) (.spT (.spC (.spT (.lf 101152415 101152415) (.lf 121014393 121014393)) (.spT (.lf 101137550 101137550) (.lf 121016734 121016734))) (.spC (.spT (.lf 140876371 140876371) (.lf 148515981 152926777)) (.spT (.lf 140895918 140895918) (.lf 148515981 152926777))))) (.spC (.spT (.spC (.spT (.lf 101129278 101129278) (.lf 121026652 121026652)) (.spT (.lf 101127396 101127396) (.lf 121043915 121043915))) (.spC (.spT (.lf 140924025 140924025) (.lf 148588498 153009215)) (.spT (.lf 140960434 140960434) (.lf 148661051 153009215)))) (.spT (.spC (.spT (.lf 101131712 101131712) (.lf 121068304 121068304)) (.spT (.lf 101142045 101142045) (.lf 121099611 121099611))) (.spC (.spT (.lf 141004896 141004896) (.lf 148733675 153019550)) (.spT (.lf 141057178 141057178) (.lf 148806299 153092174)))))) (.spC (.spC (.spT (.spC (.spT (.lf 101158218 101158218) (.lf 121137636 121137636)) (.spT (.lf 101180067 101180067) (.lf 121182190 121182190))) (.spC (.spT (.lf 141117054 141117054) (.lf 148912596 153174902)) (.spT (.lf 141184313 141184313) (.lf 148985414 153174902)))) (.spT (.spC (.spT (.lf 101207432 101207432) (.lf 121233091 121233091)) (.spT (.lf 101240162 101240162) (.lf 121290167 121290167))) (.spC (.spT (.lf 141258750 141258750) (.lf 149130978 153258023)) (.spT (.lf 141340171 141340171) (.lf 149203867 153330912))))) (.spC (.spT (.spC (.spT (.lf 101278113 101278113) (.lf 121353251 121353251)) (.spT (.lf 101321145 101321145) (.lf 121422188 121422188))) (.spC (.spT (.lf 141428390 141428390) (.lf 149349681 153483277)) (.spT (.lf 141523231 141523231) (.lf 149422677 153556273)))) (.spT (.spC (.spT (.lf 101369128 101369128) (.lf 121496826 121496826)) (.spT (.lf 101421934 101421934) (.lf 121577021 121577021))) (.spC (.spT (.lf 141624524 141624524) (.lf 149533993 153596129)) (.spT (.lf 141732107 141732107) (.lf 149679951 153742087))))))) = true) :=
  ⟨c4_B0b_sub_143, c4_B0b_sub_144, c4_B0b_sub_145⟩
