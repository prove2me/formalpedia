-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:42.815625+00:00
-- url     : https://prove2.me/submissions/0349cec8-ddbd-4a4d-b54c-7b2fa2e918da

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_70_p0 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 14276055 20209818) (.lf 16443960 23293060)) (.spT (.lf 14259997 20185777) (.lf 16443960 23269019))) (.lf 20799247 29451810)) (.spT (.spT (.lf 14257292 20143411) (.lf 16403896 23219141)) (.lf 20789096 29390904))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p1 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14218308 20068560) (.lf 16395886 23142788)) (.spT (.lf 14204436 20007575) (.lf 16379890 23078804))) (.lf 20758673 29289523)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p2 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14151674 19921369) (.lf 16355885 23020043)) (.spT (.lf 14155916 19863531) (.lf 16323940 22956152))) (.lf 20728250 29157769)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p3 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14110268 19805134) (.lf 16308029 22894741)) (.spT (.lf 14064654 19712568) (.lf 16292088 22830976))) (.lf 20687804 29036433)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p4 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14037317 19651951) (.lf 16260422 22764297)) (.spT (.lf 14023569 19591295) (.lf 16244496 22700593))) (.lf 20667818 28915981)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p5 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14009927 19549044) (.lf 16228694 22655318)) (.spT (.lf 13982484 19491550) (.lf 16196904 22591738))) (.lf 20627490 28794999)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p6 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13968856 19427568) (.lf 16181118 22524735)) (.spT (.lf 13955147 19382969) (.lf 16165239 22477097))) (.lf 20607385 28674311)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p7 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13939092 19319852) (.lf 16146640 22410420)) (.spT (.lf 13925532 19275738) (.lf 16130934 22363300))) (.lf 20587281 28553683)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p8 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13848983 19212183) (.lf 16115180 22296729)) (.spT (.lf 13884840 19171115) (.lf 16083797 22249654))) (.lf 25066245 34720011)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p9 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13808502 19112819) (.lf 16068075 22188349)) (.spT (.lf 13795043 19037481) (.lf 16052414 22141366))) (.lf 25017335 34587390)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p10 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13781558 19008892) (.lf 16036723 22078421)) (.spT (.lf 13768113 18933659) (.lf 16021077 22031484))) (.lf 24992880 34480988)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p11 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13754681 18905218) (.lf 16005447 21968761)) (.spT (.lf 13734532 18831600) (.lf 15982001 21921870))) (.lf 24968497 34374858)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p12 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13714436 18804559) (.lf 15958617 21859138)) (.spT (.lf 13669878 18729564) (.lf 15943002 21812293))) (.lf 24944161 34268759)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p13 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13632080 18649869) (.lf 15935217 21762216)) (.spT (.lf 13618728 18606095) (.lf 15919609 21715394))) (.lf 24931981 34165777)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p14 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13605435 18562137) (.lf 15904071 21668400)) (.spT (.lf 13592097 18518405) (.lf 15888478 21621624))) (.lf 24907646 34059854)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_70_p15 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13572131 18482981) (.lf 15865139 21581641)) (.spT (.lf 13558799 18423687) (.lf 15849555 21519303))) (.lf 24895490 33967048)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_70 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14276055 20209818) (.lf 16443960 23293060)) (.spT (.lf 14259997 20185777) (.lf 16443960 23269019))) (.lf 20799247 29451810)) (.spT (.spT (.lf 14257292 20143411) (.lf 16403896 23219141)) (.lf 20789096 29390904))) (.spT (.spC (.spT (.lf 14218308 20068560) (.lf 16395886 23142788)) (.spT (.lf 14204436 20007575) (.lf 16379890 23078804))) (.lf 20758673 29289523))) (.spC (.spT (.spC (.spT (.lf 14151674 19921369) (.lf 16355885 23020043)) (.spT (.lf 14155916 19863531) (.lf 16323940 22956152))) (.lf 20728250 29157769)) (.spT (.spC (.spT (.lf 14110268 19805134) (.lf 16308029 22894741)) (.spT (.lf 14064654 19712568) (.lf 16292088 22830976))) (.lf 20687804 29036433)))) (.spC (.spC (.spT (.spC (.spT (.lf 14037317 19651951) (.lf 16260422 22764297)) (.spT (.lf 14023569 19591295) (.lf 16244496 22700593))) (.lf 20667818 28915981)) (.spT (.spC (.spT (.lf 14009927 19549044) (.lf 16228694 22655318)) (.spT (.lf 13982484 19491550) (.lf 16196904 22591738))) (.lf 20627490 28794999))) (.spC (.spT (.spC (.spT (.lf 13968856 19427568) (.lf 16181118 22524735)) (.spT (.lf 13955147 19382969) (.lf 16165239 22477097))) (.lf 20607385 28674311)) (.spT (.spC (.spT (.lf 13939092 19319852) (.lf 16146640 22410420)) (.spT (.lf 13925532 19275738) (.lf 16130934 22363300))) (.lf 20587281 28553683))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13848983 19212183) (.lf 16115180 22296729)) (.spT (.lf 13884840 19171115) (.lf 16083797 22249654))) (.lf 25066245 34720011)) (.spT (.spC (.spT (.lf 13808502 19112819) (.lf 16068075 22188349)) (.spT (.lf 13795043 19037481) (.lf 16052414 22141366))) (.lf 25017335 34587390))) (.spC (.spT (.spC (.spT (.lf 13781558 19008892) (.lf 16036723 22078421)) (.spT (.lf 13768113 18933659) (.lf 16021077 22031484))) (.lf 24992880 34480988)) (.spT (.spC (.spT (.lf 13754681 18905218) (.lf 16005447 21968761)) (.spT (.lf 13734532 18831600) (.lf 15982001 21921870))) (.lf 24968497 34374858)))) (.spC (.spC (.spT (.spC (.spT (.lf 13714436 18804559) (.lf 15958617 21859138)) (.spT (.lf 13669878 18729564) (.lf 15943002 21812293))) (.lf 24944161 34268759)) (.spT (.spC (.spT (.lf 13632080 18649869) (.lf 15935217 21762216)) (.spT (.lf 13618728 18606095) (.lf 15919609 21715394))) (.lf 24931981 34165777))) (.spC (.spT (.spC (.spT (.lf 13605435 18562137) (.lf 15904071 21668400)) (.spT (.lf 13592097 18518405) (.lf 15888478 21621624))) (.lf 24907646 34059854)) (.spT (.spC (.spT (.lf 13572131 18482981) (.lf 15865139 21581641)) (.spT (.lf 13558799 18423687) (.lf 15849555 21519303))) (.lf 24895490 33967048)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p0 c4_B12_sub_70_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p2 c4_B12_sub_70_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p4 c4_B12_sub_70_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p6 c4_B12_sub_70_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p8 c4_B12_sub_70_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p10 c4_B12_sub_70_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p12 c4_B12_sub_70_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) c4_B12_sub_70_p14 c4_B12_sub_70_p15))))

private theorem c4_B12_sub_71_p0 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13497374 18378954) (.lf 15850127 21474682)) (.spT (.lf 13539309 18336806) (.lf 15826773 21427972))) (.lf 24871933 33863939)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p1 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13467371 18296278) (.lf 15814894 21385125)) (.spT (.lf 13454258 18253089) (.lf 15799495 21338928))) (.lf 25006924 33778149)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p2 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13441148 18205775) (.lf 15784100 21288607)) (.spT (.lf 13434594 18161103) (.lf 15776404 21242432))) (.lf 24994737 33675591)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p3 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13421484 18118316) (.lf 15761009 21196638)) (.spT (.lf 13408383 18075168) (.lf 15745625 21150486))) (.lf 24982533 33592958)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p4 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13395293 17976381) (.lf 15730252 21110142)) (.spT (.lf 13388745 17993199) (.lf 15722564 21064012))) (.lf 24970340 33500412)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p5 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13375667 17950494) (.lf 15707206 21018308)) (.spT (.lf 13362580 17907389) (.lf 15691837 20972201))) (.lf 24958153 33417900)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p6 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13357147 17877534) (.lf 15685457 20941100)) (.spT (.lf 13344191 17827257) (.lf 15670243 20887851))) (.lf 24958130 33348287)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p7 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13337682 17795694) (.lf 15662599 20854795)) (.spT (.lf 13337682 17650520) (.lf 15662599 20831985))) (.lf 25104846 33255930)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p8 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13305312 17714125) (.lf 15624587 20765802)) (.spT (.lf 13311783 17682243) (.lf 15632186 20735404))) (.lf 25092642 33183707)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p9 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13298815 17639248) (.lf 15616957 20689435)) (.spT (.lf 13292347 17602752) (.lf 15609362 20651456))) (.lf 25080390 33101276)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p10 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13285879 17450825) (.lf 15601766 20619934)) (.spT (.lf 13272942 17423528) (.lf 15586574 20589551))) (.lf 25080390 33031775)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p11 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13212057 17430157) (.lf 15586574 20535295)) (.spT (.lf 13199180 17402800) (.lf 15571383 20504912))) (.lf 25080390 32962328)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p12 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13192744 17368415) (.lf 15563791 20469014)) (.spT (.lf 13179873 17325888) (.lf 15548606 20423462))) (.lf 25068161 32889988)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p13 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13173438 17292539) (.lf 15541014 20388600)) (.spT (.lf 13167002 17203005) (.lf 15533422 20358232))) (.lf 25068161 32899904)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p14 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13160567 17226150) (.lf 15525830 20319187)) (.spT (.lf 13123822 17159393) (.lf 15518238 20281226))) (.lf 25068161 32830491)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_71_p15 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13123822 17130264) (.lf 15518238 20252097)) (.spT (.lf 13110981 17072671) (.lf 15503054 20221729))) (.lf 25068161 32770994)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_71 :
    evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13497374 18378954) (.lf 15850127 21474682)) (.spT (.lf 13539309 18336806) (.lf 15826773 21427972))) (.lf 24871933 33863939)) (.spT (.spC (.spT (.lf 13467371 18296278) (.lf 15814894 21385125)) (.spT (.lf 13454258 18253089) (.lf 15799495 21338928))) (.lf 25006924 33778149))) (.spC (.spT (.spC (.spT (.lf 13441148 18205775) (.lf 15784100 21288607)) (.spT (.lf 13434594 18161103) (.lf 15776404 21242432))) (.lf 24994737 33675591)) (.spT (.spC (.spT (.lf 13421484 18118316) (.lf 15761009 21196638)) (.spT (.lf 13408383 18075168) (.lf 15745625 21150486))) (.lf 24982533 33592958)))) (.spC (.spC (.spT (.spC (.spT (.lf 13395293 17976381) (.lf 15730252 21110142)) (.spT (.lf 13388745 17993199) (.lf 15722564 21064012))) (.lf 24970340 33500412)) (.spT (.spC (.spT (.lf 13375667 17950494) (.lf 15707206 21018308)) (.spT (.lf 13362580 17907389) (.lf 15691837 20972201))) (.lf 24958153 33417900))) (.spC (.spT (.spC (.spT (.lf 13357147 17877534) (.lf 15685457 20941100)) (.spT (.lf 13344191 17827257) (.lf 15670243 20887851))) (.lf 24958130 33348287)) (.spT (.spC (.spT (.lf 13337682 17795694) (.lf 15662599 20854795)) (.spT (.lf 13337682 17650520) (.lf 15662599 20831985))) (.lf 25104846 33255930))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13305312 17714125) (.lf 15624587 20765802)) (.spT (.lf 13311783 17682243) (.lf 15632186 20735404))) (.lf 25092642 33183707)) (.spT (.spC (.spT (.lf 13298815 17639248) (.lf 15616957 20689435)) (.spT (.lf 13292347 17602752) (.lf 15609362 20651456))) (.lf 25080390 33101276))) (.spC (.spT (.spC (.spT (.lf 13285879 17450825) (.lf 15601766 20619934)) (.spT (.lf 13272942 17423528) (.lf 15586574 20589551))) (.lf 25080390 33031775)) (.spT (.spC (.spT (.lf 13212057 17430157) (.lf 15586574 20535295)) (.spT (.lf 13199180 17402800) (.lf 15571383 20504912))) (.lf 25080390 32962328)))) (.spC (.spC (.spT (.spC (.spT (.lf 13192744 17368415) (.lf 15563791 20469014)) (.spT (.lf 13179873 17325888) (.lf 15548606 20423462))) (.lf 25068161 32889988)) (.spT (.spC (.spT (.lf 13173438 17292539) (.lf 15541014 20388600)) (.spT (.lf 13167002 17203005) (.lf 15533422 20358232))) (.lf 25068161 32899904))) (.spC (.spT (.spC (.spT (.lf 13160567 17226150) (.lf 15525830 20319187)) (.spT (.lf 13123822 17159393) (.lf 15518238 20281226))) (.lf 25068161 32830491)) (.spT (.spC (.spT (.lf 13123822 17130264) (.lf 15518238 20252097)) (.spT (.lf 13110981 17072671) (.lf 15503054 20221729))) (.lf 25068161 32770994)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p0 c4_B12_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p2 c4_B12_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p4 c4_B12_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p6 c4_B12_sub_71_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p8 c4_B12_sub_71_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p10 c4_B12_sub_71_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p12 c4_B12_sub_71_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B12_sub_71_p14 c4_B12_sub_71_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14276055 20209818) (.lf 16443960 23293060)) (.spT (.lf 14259997 20185777) (.lf 16443960 23269019))) (.lf 20799247 29451810)) (.spT (.spT (.lf 14257292 20143411) (.lf 16403896 23219141)) (.lf 20789096 29390904))) (.spT (.spC (.spT (.lf 14218308 20068560) (.lf 16395886 23142788)) (.spT (.lf 14204436 20007575) (.lf 16379890 23078804))) (.lf 20758673 29289523))) (.spC (.spT (.spC (.spT (.lf 14151674 19921369) (.lf 16355885 23020043)) (.spT (.lf 14155916 19863531) (.lf 16323940 22956152))) (.lf 20728250 29157769)) (.spT (.spC (.spT (.lf 14110268 19805134) (.lf 16308029 22894741)) (.spT (.lf 14064654 19712568) (.lf 16292088 22830976))) (.lf 20687804 29036433)))) (.spC (.spC (.spT (.spC (.spT (.lf 14037317 19651951) (.lf 16260422 22764297)) (.spT (.lf 14023569 19591295) (.lf 16244496 22700593))) (.lf 20667818 28915981)) (.spT (.spC (.spT (.lf 14009927 19549044) (.lf 16228694 22655318)) (.spT (.lf 13982484 19491550) (.lf 16196904 22591738))) (.lf 20627490 28794999))) (.spC (.spT (.spC (.spT (.lf 13968856 19427568) (.lf 16181118 22524735)) (.spT (.lf 13955147 19382969) (.lf 16165239 22477097))) (.lf 20607385 28674311)) (.spT (.spC (.spT (.lf 13939092 19319852) (.lf 16146640 22410420)) (.spT (.lf 13925532 19275738) (.lf 16130934 22363300))) (.lf 20587281 28553683))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13848983 19212183) (.lf 16115180 22296729)) (.spT (.lf 13884840 19171115) (.lf 16083797 22249654))) (.lf 25066245 34720011)) (.spT (.spC (.spT (.lf 13808502 19112819) (.lf 16068075 22188349)) (.spT (.lf 13795043 19037481) (.lf 16052414 22141366))) (.lf 25017335 34587390))) (.spC (.spT (.spC (.spT (.lf 13781558 19008892) (.lf 16036723 22078421)) (.spT (.lf 13768113 18933659) (.lf 16021077 22031484))) (.lf 24992880 34480988)) (.spT (.spC (.spT (.lf 13754681 18905218) (.lf 16005447 21968761)) (.spT (.lf 13734532 18831600) (.lf 15982001 21921870))) (.lf 24968497 34374858)))) (.spC (.spC (.spT (.spC (.spT (.lf 13714436 18804559) (.lf 15958617 21859138)) (.spT (.lf 13669878 18729564) (.lf 15943002 21812293))) (.lf 24944161 34268759)) (.spT (.spC (.spT (.lf 13632080 18649869) (.lf 15935217 21762216)) (.spT (.lf 13618728 18606095) (.lf 15919609 21715394))) (.lf 24931981 34165777))) (.spC (.spT (.spC (.spT (.lf 13605435 18562137) (.lf 15904071 21668400)) (.spT (.lf 13592097 18518405) (.lf 15888478 21621624))) (.lf 24907646 34059854)) (.spT (.spC (.spT (.lf 13572131 18482981) (.lf 15865139 21581641)) (.spT (.lf 13558799 18423687) (.lf 15849555 21519303))) (.lf 24895490 33967048)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13497374 18378954) (.lf 15850127 21474682)) (.spT (.lf 13539309 18336806) (.lf 15826773 21427972))) (.lf 24871933 33863939)) (.spT (.spC (.spT (.lf 13467371 18296278) (.lf 15814894 21385125)) (.spT (.lf 13454258 18253089) (.lf 15799495 21338928))) (.lf 25006924 33778149))) (.spC (.spT (.spC (.spT (.lf 13441148 18205775) (.lf 15784100 21288607)) (.spT (.lf 13434594 18161103) (.lf 15776404 21242432))) (.lf 24994737 33675591)) (.spT (.spC (.spT (.lf 13421484 18118316) (.lf 15761009 21196638)) (.spT (.lf 13408383 18075168) (.lf 15745625 21150486))) (.lf 24982533 33592958)))) (.spC (.spC (.spT (.spC (.spT (.lf 13395293 17976381) (.lf 15730252 21110142)) (.spT (.lf 13388745 17993199) (.lf 15722564 21064012))) (.lf 24970340 33500412)) (.spT (.spC (.spT (.lf 13375667 17950494) (.lf 15707206 21018308)) (.spT (.lf 13362580 17907389) (.lf 15691837 20972201))) (.lf 24958153 33417900))) (.spC (.spT (.spC (.spT (.lf 13357147 17877534) (.lf 15685457 20941100)) (.spT (.lf 13344191 17827257) (.lf 15670243 20887851))) (.lf 24958130 33348287)) (.spT (.spC (.spT (.lf 13337682 17795694) (.lf 15662599 20854795)) (.spT (.lf 13337682 17650520) (.lf 15662599 20831985))) (.lf 25104846 33255930))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13305312 17714125) (.lf 15624587 20765802)) (.spT (.lf 13311783 17682243) (.lf 15632186 20735404))) (.lf 25092642 33183707)) (.spT (.spC (.spT (.lf 13298815 17639248) (.lf 15616957 20689435)) (.spT (.lf 13292347 17602752) (.lf 15609362 20651456))) (.lf 25080390 33101276))) (.spC (.spT (.spC (.spT (.lf 13285879 17450825) (.lf 15601766 20619934)) (.spT (.lf 13272942 17423528) (.lf 15586574 20589551))) (.lf 25080390 33031775)) (.spT (.spC (.spT (.lf 13212057 17430157) (.lf 15586574 20535295)) (.spT (.lf 13199180 17402800) (.lf 15571383 20504912))) (.lf 25080390 32962328)))) (.spC (.spC (.spT (.spC (.spT (.lf 13192744 17368415) (.lf 15563791 20469014)) (.spT (.lf 13179873 17325888) (.lf 15548606 20423462))) (.lf 25068161 32889988)) (.spT (.spC (.spT (.lf 13173438 17292539) (.lf 15541014 20388600)) (.spT (.lf 13167002 17203005) (.lf 15533422 20358232))) (.lf 25068161 32899904))) (.spC (.spT (.spC (.spT (.lf 13160567 17226150) (.lf 15525830 20319187)) (.spT (.lf 13123822 17159393) (.lf 15518238 20281226))) (.lf 25068161 32830491)) (.spT (.spC (.spT (.lf 13123822 17130264) (.lf 15518238 20252097)) (.spT (.lf 13110981 17072671) (.lf 15503054 20221729))) (.lf 25068161 32770994)))))) = true) :=
  ⟨c4_B12_sub_70, c4_B12_sub_71⟩
