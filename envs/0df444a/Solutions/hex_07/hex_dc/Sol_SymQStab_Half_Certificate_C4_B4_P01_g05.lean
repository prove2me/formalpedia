-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:42.01507+00:00
-- url     : https://prove2.me/submissions/55e90024-a512-421e-b62a-a197f4633bd9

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

private theorem c4_B4_sub_41_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11888168 14695429) (.lf 14492243 17922217)) (.spT (.lf 11864971 14602809) (.lf 14463965 17879801))) (.lf 24951626 30874236)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11841809 14576510) (.lf 14435729 17847105)) (.spT (.spC (.lf 11818658 14540571) (.lf 11818658 14540571)) (.lf 14407507 17804772))) (.lf 24902916 30871116)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 11789818 14511279) (.lf 11732250 14488252)) (.lf 14372349 17767514)) (.spT (.spC (.lf 11766723 14475427) (.lf 11697777 14452445)) (.lf 14344196 17725284))) (.lf 24842147 30787897)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 11699677 14435730) (.lf 11676826 14412880)) (.lf 14330705 17682531)) (.spT (.spC (.spT (.lf 11689727 11689727) (.lf 11665578 14391423)) (.spT (.lf 11671470 11671470) (.lf 11642771 14368616))) (.lf 14302905 17654731))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24793675 30775106) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 11598611 14320472) (.spT (.lf 11635206 11635206) (.lf 11621265 14331799))) (.lf 14275214 17610463)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11617196 11617196) (.lf 11597645 14307966)) (.spT (.lf 11599269 11599269) (.lf 11591965 14290928))) (.lf 14247468 17568844)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24745673 30705436) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p8 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11581422 11581422) (.lf 11575015 14274228)) (.spT (.lf 11563655 11563655) (.lf 11563678 14251554))) (.lf 14219668 17528743)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p9 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11545968 11545968) (.lf 11547872 14230244)) (.spT (.lf 11528359 11528359) (.lf 11530981 14213353))) (.lf 14191976 17501051)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p10 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24697389 30473403) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p11 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11510830 11510830) (.lf 11519712 14193938)) (.spT (.lf 11493379 11493379) (.lf 11502845 14171449))) (.lf 14171187 17459954)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p12 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11476005 11476005) (.lf 11491645 14154552)) (.spT (.lf 11458709 11458709) (.lf 11480423 14132107))) (.lf 14143563 17425423)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p13 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24789256 30552759) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p14 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11441489 11441489) (.lf 11463617 14113491)) (.spT (.lf 11424345 11424345) (.lf 11446816 14096690))) (.lf 14115959 17389179)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p15 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11407276 11407276) (.lf 11430739 14073381)) (.spT (.lf 11390283 11390283) (.lf 11419609 14056686))) (.lf 14095271 17354700)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_41_p16 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24752961 30476682) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_41 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11888168 14695429) (.lf 14492243 17922217)) (.spT (.lf 11864971 14602809) (.lf 14463965 17879801))) (.lf 24951626 30874236)) (.spT (.spC (.spT (.lf 11841809 14576510) (.lf 14435729 17847105)) (.spT (.spC (.lf 11818658 14540571) (.lf 11818658 14540571)) (.lf 14407507 17804772))) (.lf 24902916 30871116))) (.spC (.spT (.spC (.spT (.spC (.lf 11789818 14511279) (.lf 11732250 14488252)) (.lf 14372349 17767514)) (.spT (.spC (.lf 11766723 14475427) (.lf 11697777 14452445)) (.lf 14344196 17725284))) (.lf 24842147 30787897)) (.spT (.spC (.spT (.spC (.lf 11699677 14435730) (.lf 11676826 14412880)) (.lf 14330705 17682531)) (.spT (.spC (.spT (.lf 11689727 11689727) (.lf 11665578 14391423)) (.spT (.lf 11671470 11671470) (.lf 11642771 14368616))) (.lf 14302905 17654731))) (.lf 24793675 30775106)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11598611 14320472) (.spT (.lf 11635206 11635206) (.lf 11621265 14331799))) (.lf 14275214 17610463)) (.spT (.spC (.spT (.lf 11617196 11617196) (.lf 11597645 14307966)) (.spT (.lf 11599269 11599269) (.lf 11591965 14290928))) (.lf 14247468 17568844))) (.lf 24745673 30705436)) (.spT (.spC (.spT (.spC (.spT (.lf 11581422 11581422) (.lf 11575015 14274228)) (.spT (.lf 11563655 11563655) (.lf 11563678 14251554))) (.lf 14219668 17528743)) (.spT (.spC (.spT (.lf 11545968 11545968) (.lf 11547872 14230244)) (.spT (.lf 11528359 11528359) (.lf 11530981 14213353))) (.lf 14191976 17501051))) (.lf 24697389 30473403))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11510830 11510830) (.lf 11519712 14193938)) (.spT (.lf 11493379 11493379) (.lf 11502845 14171449))) (.lf 14171187 17459954)) (.spT (.spC (.spT (.lf 11476005 11476005) (.lf 11491645 14154552)) (.spT (.lf 11458709 11458709) (.lf 11480423 14132107))) (.lf 14143563 17425423))) (.lf 24789256 30552759)) (.spT (.spC (.spT (.spC (.spT (.lf 11441489 11441489) (.lf 11463617 14113491)) (.spT (.lf 11424345 11424345) (.lf 11446816 14096690))) (.lf 14115959 17389179)) (.spT (.spC (.spT (.lf 11407276 11407276) (.lf 11430739 14073381)) (.spT (.lf 11390283 11390283) (.lf 11419609 14056686))) (.lf 14095271 17354700))) (.lf 24752961 30476682))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B4_sub_41_p0 c4_B4_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B4_sub_41_p2 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B4_sub_41_p3 c4_B4_sub_41_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B4_sub_41_p5 c4_B4_sub_41_p6) c4_B4_sub_41_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B4_sub_41_p8 c4_B4_sub_41_p9) c4_B4_sub_41_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B4_sub_41_p11 c4_B4_sub_41_p12) c4_B4_sub_41_p13) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B4_sub_41_p14 c4_B4_sub_41_p15) c4_B4_sub_41_p16))))

private theorem c4_B4_sub_42_p0 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11373364 11373364) (.lf 11402866 14033517)) (.spT (.lf 11356520 11356520) (.lf 11397309 14022403))) (.lf 14074605 17321139)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p1 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11339749 11339749) (.lf 11380573 14000003)) (.spT (.lf 11323051 11323051) (.lf 11369480 13983365))) (.lf 14047089 17286744)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p2 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24692508 30404195) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p3 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11306426 11306426) (.lf 11358165 13965788)) (.spT (.lf 11289873 11289873) (.lf 11347095 13949183))) (.lf 14019432 17246058)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p4 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11273392 11273392) (.lf 11324976 13928281)) (.spT (.lf 11256982 11256982) (.lf 11313927 13906184))) (.lf 13992103 17218729)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p5 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24656355 30489143) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p6 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11240643 11240643) (.lf 11302881 13890601)) (.spT (.lf 11224374 11224374) (.lf 11286332 13874052))) (.lf 13971620 17181748)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p7 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11208176 11208176) (.lf 11270180 13855924)) (.spT (.lf 11192047 11192047) (.lf 11259217 13833998))) (.lf 13951164 17147655)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p8 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24759216 30419450) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p9 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11175986 11175986) (.lf 11248190 13811088)) (.spT (.lf 11159995 11159995) (.lf 11237248 13800146))) (.lf 13923942 17117641)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p10 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11144071 11144071) (.lf 11215332 13780293)) (.spT (.lf 11128216 11128216) (.lf 11215332 13769361))) (.lf 13910331 17083614)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p11 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24710905 30349930) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p12 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11112427 11112427) (.lf 11192909 13750231)) (.spT (.lf 11096706 11096706) (.lf 11182000 13728413))) (.lf 13882521 17046949)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p13 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11081051 11081051) (.lf 11176569 13717129)) (.spT (.lf 11065462 11065462) (.lf 11165676 13706235))) (.lf 13862254 17019927)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p14 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24662806 30280649) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p15 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11049939 11049939) (.lf 11149336 13677326)) (.spT (.lf 11034481 11034481) (.lf 11138459 13666449))) (.lf 13841968 16986802)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p16 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11019088 11019088) (.lf 11122174 13644321)) (.spT (.lf 11003759 11003759) (.lf 11111313 13633459))) (.lf 13821731 16959820)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p17 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24626714 30214627) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p18 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10988494 10988494) (.lf 11100412 13613609)) (.spT (.lf 10973293 10973293) (.lf 11078731 13591929))) (.lf 13794686 16922620)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p19 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10958156 10958156) (.lf 11067912 13582310)) (.spT (.lf 10943081 10943081) (.lf 11057093 13571491))) (.lf 13767744 16895678)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p20 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 24590528 30307894) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p21 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10928068 10928068) (.lf 11040734 13547052)) (.spT (.lf 10913118 10913118) (.lf 11019337 13525655))) (.lf 13747635 16876557)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p22 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10898229 10898229) (.lf 11003093 13504217)) (.spT (.lf 10883402 10883402) (.lf 10992421 13493544))) (.lf 13714055 16836262)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_42_p23 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 24518626 30372197) (.lf 24518626 30372197)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_42 :
    evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11373364 11373364) (.lf 11402866 14033517)) (.spT (.lf 11356520 11356520) (.lf 11397309 14022403))) (.lf 14074605 17321139)) (.spT (.spC (.spT (.lf 11339749 11339749) (.lf 11380573 14000003)) (.spT (.lf 11323051 11323051) (.lf 11369480 13983365))) (.lf 14047089 17286744))) (.lf 24692508 30404195)) (.spT (.spC (.spT (.spC (.spT (.lf 11306426 11306426) (.lf 11358165 13965788)) (.spT (.lf 11289873 11289873) (.lf 11347095 13949183))) (.lf 14019432 17246058)) (.spT (.spC (.spT (.lf 11273392 11273392) (.lf 11324976 13928281)) (.spT (.lf 11256982 11256982) (.lf 11313927 13906184))) (.lf 13992103 17218729))) (.lf 24656355 30489143))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11240643 11240643) (.lf 11302881 13890601)) (.spT (.lf 11224374 11224374) (.lf 11286332 13874052))) (.lf 13971620 17181748)) (.spT (.spC (.spT (.lf 11208176 11208176) (.lf 11270180 13855924)) (.spT (.lf 11192047 11192047) (.lf 11259217 13833998))) (.lf 13951164 17147655))) (.lf 24759216 30419450)) (.spT (.spC (.spT (.spC (.spT (.lf 11175986 11175986) (.lf 11248190 13811088)) (.spT (.lf 11159995 11159995) (.lf 11237248 13800146))) (.lf 13923942 17117641)) (.spT (.spC (.spT (.lf 11144071 11144071) (.lf 11215332 13780293)) (.spT (.lf 11128216 11128216) (.lf 11215332 13769361))) (.lf 13910331 17083614))) (.lf 24710905 30349930)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11112427 11112427) (.lf 11192909 13750231)) (.spT (.lf 11096706 11096706) (.lf 11182000 13728413))) (.lf 13882521 17046949)) (.spT (.spC (.spT (.lf 11081051 11081051) (.lf 11176569 13717129)) (.spT (.lf 11065462 11065462) (.lf 11165676 13706235))) (.lf 13862254 17019927))) (.lf 24662806 30280649)) (.spT (.spC (.spT (.spC (.spT (.lf 11049939 11049939) (.lf 11149336 13677326)) (.spT (.lf 11034481 11034481) (.lf 11138459 13666449))) (.lf 13841968 16986802)) (.spT (.spC (.spT (.lf 11019088 11019088) (.lf 11122174 13644321)) (.spT (.lf 11003759 11003759) (.lf 11111313 13633459))) (.lf 13821731 16959820))) (.lf 24626714 30214627))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10988494 10988494) (.lf 11100412 13613609)) (.spT (.lf 10973293 10973293) (.lf 11078731 13591929))) (.lf 13794686 16922620)) (.spT (.spC (.spT (.lf 10958156 10958156) (.lf 11067912 13582310)) (.spT (.lf 10943081 10943081) (.lf 11057093 13571491))) (.lf 13767744 16895678))) (.lf 24590528 30307894)) (.spT (.spC (.spT (.spC (.spT (.lf 10928068 10928068) (.lf 11040734 13547052)) (.spT (.lf 10913118 10913118) (.lf 11019337 13525655))) (.lf 13747635 16876557)) (.spT (.spC (.spT (.lf 10898229 10898229) (.lf 11003093 13504217)) (.spT (.lf 10883402 10883402) (.lf 10992421 13493544))) (.lf 13714055 16836262))) (.spC (.lf 24518626 30372197) (.lf 24518626 30372197)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p0 c4_B4_sub_42_p1) c4_B4_sub_42_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p3 c4_B4_sub_42_p4) c4_B4_sub_42_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p6 c4_B4_sub_42_p7) c4_B4_sub_42_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p9 c4_B4_sub_42_p10) c4_B4_sub_42_p11))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p12 c4_B4_sub_42_p13) c4_B4_sub_42_p14) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p15 c4_B4_sub_42_p16) c4_B4_sub_42_p17)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p18 c4_B4_sub_42_p19) c4_B4_sub_42_p20) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B4_sub_42_p21 c4_B4_sub_42_p22) c4_B4_sub_42_p23))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11888168 14695429) (.lf 14492243 17922217)) (.spT (.lf 11864971 14602809) (.lf 14463965 17879801))) (.lf 24951626 30874236)) (.spT (.spC (.spT (.lf 11841809 14576510) (.lf 14435729 17847105)) (.spT (.spC (.lf 11818658 14540571) (.lf 11818658 14540571)) (.lf 14407507 17804772))) (.lf 24902916 30871116))) (.spC (.spT (.spC (.spT (.spC (.lf 11789818 14511279) (.lf 11732250 14488252)) (.lf 14372349 17767514)) (.spT (.spC (.lf 11766723 14475427) (.lf 11697777 14452445)) (.lf 14344196 17725284))) (.lf 24842147 30787897)) (.spT (.spC (.spT (.spC (.lf 11699677 14435730) (.lf 11676826 14412880)) (.lf 14330705 17682531)) (.spT (.spC (.spT (.lf 11689727 11689727) (.lf 11665578 14391423)) (.spT (.lf 11671470 11671470) (.lf 11642771 14368616))) (.lf 14302905 17654731))) (.lf 24793675 30775106)))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 11598611 14320472) (.spT (.lf 11635206 11635206) (.lf 11621265 14331799))) (.lf 14275214 17610463)) (.spT (.spC (.spT (.lf 11617196 11617196) (.lf 11597645 14307966)) (.spT (.lf 11599269 11599269) (.lf 11591965 14290928))) (.lf 14247468 17568844))) (.lf 24745673 30705436)) (.spT (.spC (.spT (.spC (.spT (.lf 11581422 11581422) (.lf 11575015 14274228)) (.spT (.lf 11563655 11563655) (.lf 11563678 14251554))) (.lf 14219668 17528743)) (.spT (.spC (.spT (.lf 11545968 11545968) (.lf 11547872 14230244)) (.spT (.lf 11528359 11528359) (.lf 11530981 14213353))) (.lf 14191976 17501051))) (.lf 24697389 30473403))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11510830 11510830) (.lf 11519712 14193938)) (.spT (.lf 11493379 11493379) (.lf 11502845 14171449))) (.lf 14171187 17459954)) (.spT (.spC (.spT (.lf 11476005 11476005) (.lf 11491645 14154552)) (.spT (.lf 11458709 11458709) (.lf 11480423 14132107))) (.lf 14143563 17425423))) (.lf 24789256 30552759)) (.spT (.spC (.spT (.spC (.spT (.lf 11441489 11441489) (.lf 11463617 14113491)) (.spT (.lf 11424345 11424345) (.lf 11446816 14096690))) (.lf 14115959 17389179)) (.spT (.spC (.spT (.lf 11407276 11407276) (.lf 11430739 14073381)) (.spT (.lf 11390283 11390283) (.lf 11419609 14056686))) (.lf 14095271 17354700))) (.lf 24752961 30476682))))) = true) ∧
    (evalC4Tree fn4_B4_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11373364 11373364) (.lf 11402866 14033517)) (.spT (.lf 11356520 11356520) (.lf 11397309 14022403))) (.lf 14074605 17321139)) (.spT (.spC (.spT (.lf 11339749 11339749) (.lf 11380573 14000003)) (.spT (.lf 11323051 11323051) (.lf 11369480 13983365))) (.lf 14047089 17286744))) (.lf 24692508 30404195)) (.spT (.spC (.spT (.spC (.spT (.lf 11306426 11306426) (.lf 11358165 13965788)) (.spT (.lf 11289873 11289873) (.lf 11347095 13949183))) (.lf 14019432 17246058)) (.spT (.spC (.spT (.lf 11273392 11273392) (.lf 11324976 13928281)) (.spT (.lf 11256982 11256982) (.lf 11313927 13906184))) (.lf 13992103 17218729))) (.lf 24656355 30489143))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11240643 11240643) (.lf 11302881 13890601)) (.spT (.lf 11224374 11224374) (.lf 11286332 13874052))) (.lf 13971620 17181748)) (.spT (.spC (.spT (.lf 11208176 11208176) (.lf 11270180 13855924)) (.spT (.lf 11192047 11192047) (.lf 11259217 13833998))) (.lf 13951164 17147655))) (.lf 24759216 30419450)) (.spT (.spC (.spT (.spC (.spT (.lf 11175986 11175986) (.lf 11248190 13811088)) (.spT (.lf 11159995 11159995) (.lf 11237248 13800146))) (.lf 13923942 17117641)) (.spT (.spC (.spT (.lf 11144071 11144071) (.lf 11215332 13780293)) (.spT (.lf 11128216 11128216) (.lf 11215332 13769361))) (.lf 13910331 17083614))) (.lf 24710905 30349930)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11112427 11112427) (.lf 11192909 13750231)) (.spT (.lf 11096706 11096706) (.lf 11182000 13728413))) (.lf 13882521 17046949)) (.spT (.spC (.spT (.lf 11081051 11081051) (.lf 11176569 13717129)) (.spT (.lf 11065462 11065462) (.lf 11165676 13706235))) (.lf 13862254 17019927))) (.lf 24662806 30280649)) (.spT (.spC (.spT (.spC (.spT (.lf 11049939 11049939) (.lf 11149336 13677326)) (.spT (.lf 11034481 11034481) (.lf 11138459 13666449))) (.lf 13841968 16986802)) (.spT (.spC (.spT (.lf 11019088 11019088) (.lf 11122174 13644321)) (.spT (.lf 11003759 11003759) (.lf 11111313 13633459))) (.lf 13821731 16959820))) (.lf 24626714 30214627))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10988494 10988494) (.lf 11100412 13613609)) (.spT (.lf 10973293 10973293) (.lf 11078731 13591929))) (.lf 13794686 16922620)) (.spT (.spC (.spT (.lf 10958156 10958156) (.lf 11067912 13582310)) (.spT (.lf 10943081 10943081) (.lf 11057093 13571491))) (.lf 13767744 16895678))) (.lf 24590528 30307894)) (.spT (.spC (.spT (.spC (.spT (.lf 10928068 10928068) (.lf 11040734 13547052)) (.spT (.lf 10913118 10913118) (.lf 11019337 13525655))) (.lf 13747635 16876557)) (.spT (.spC (.spT (.lf 10898229 10898229) (.lf 11003093 13504217)) (.spT (.lf 10883402 10883402) (.lf 10992421 13493544))) (.lf 13714055 16836262))) (.spC (.lf 24518626 30372197) (.lf 24518626 30372197)))))) = true) :=
  ⟨c4_B4_sub_41, c4_B4_sub_42⟩
