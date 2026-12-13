-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:42:28.603749+00:00
-- url     : https://prove2.me/submissions/ab402560-4372-4a55-ad98-ec8225f51a81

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_32_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16439945 16439945) (.lf 17993098 19369390)) (.spT (.lf 16392237 16392237) (.lf 17949212 19325505))) (.spT (.lf 16321362 16321362) (.lf 17888114 19246921))) (.lf 27624383 27624383)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16228122 16228122) (.lf 17801003 19158187)) (.spT (.lf 16136293 16136293) (.lf 17714212 19062716))) (.lf 27459042 27459042)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16045842 16045842) (.lf 17627860 18960150)) (.spT (.lf 15956740 15956740) (.lf 17541703 18873992))) (.lf 27299144 27299144)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15868955 15868955) (.lf 17456899 18786920)) (.spT (.lf 15782458 15782458) (.lf 17388775 18701765))) (.lf 27144446 27144446)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15697222 15697222) (.lf 17304415 18617988)) (.spT (.lf 15613219 15613219) (.lf 17220085 18516792))) (.lf 26994716 26994716)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15530423 15530423) (.lf 17152905 18437189)) (.spT (.lf 15448807 15448807) (.lf 17069314 18361957))) (.lf 26849736 26849736)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15368346 15368346) (.lf 17002210 18270308)) (.spT (.lf 15289016 15289016) (.lf 16927857 18195955))) (.lf 26709302 26709302)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15210793 15210793) (.lf 16860390 18120395)) (.spT (.lf 15133654 15133654) (.lf 16778702 18038707))) (.lf 26573221 26573221)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15057577 15057577) (.lf 16722152 17958269)) (.spT (.lf 14982540 14982540) (.lf 16640977 17877094))) (.lf 26441310 26441310)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14908521 14908521) (.lf 16567919 17801942)) (.spT (.lf 14835501 14835501) (.lf 16503389 17721280))) (.lf 25351741 27256135)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14763458 14763458) (.lf 16439078 17652369)) (.spT (.lf 14692374 14692374) (.lf 16374894 17580163))) (.lf 25215976 27088025)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14622230 14622230) (.lf 16311117 17518546)) (.spT (.lf 14553006 14553006) (.lf 16263284 17454768))) (.lf 25056381 26926371)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p12 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14484685 14484685) (.lf 16182903 17374787)) (.spT (.lf 14417249 14417249) (.lf 16111891 17295884))) (.lf 25002594 26861302)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p13 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14350681 14350681) (.lf 16056071 17229133)) (.spT (.lf 14284965 14284965) (.lf 15993474 17166536))) (.lf 24856380 26773072)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p14 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14220085 14220085) (.lf 15938433 17097938)) (.spT (.lf 14156023 14156023) (.lf 15876356 17035860))) (.lf 24791325 26665964)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_32_p15 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14092766 14092766) (.lf 15822151 16970367)) (.spT (.lf 14030298 14030298) (.lf 15768098 16908592))) (.spC (.lf 24670510 26563116) (.lf 24670510 26563116))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_32 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16439945 16439945) (.lf 17993098 19369390)) (.spT (.lf 16392237 16392237) (.lf 17949212 19325505))) (.spT (.lf 16321362 16321362) (.lf 17888114 19246921))) (.lf 27624383 27624383)) (.spT (.spC (.spT (.lf 16228122 16228122) (.lf 17801003 19158187)) (.spT (.lf 16136293 16136293) (.lf 17714212 19062716))) (.lf 27459042 27459042))) (.spC (.spT (.spC (.spT (.lf 16045842 16045842) (.lf 17627860 18960150)) (.spT (.lf 15956740 15956740) (.lf 17541703 18873992))) (.lf 27299144 27299144)) (.spT (.spC (.spT (.lf 15868955 15868955) (.lf 17456899 18786920)) (.spT (.lf 15782458 15782458) (.lf 17388775 18701765))) (.lf 27144446 27144446)))) (.spC (.spC (.spT (.spC (.spT (.lf 15697222 15697222) (.lf 17304415 18617988)) (.spT (.lf 15613219 15613219) (.lf 17220085 18516792))) (.lf 26994716 26994716)) (.spT (.spC (.spT (.lf 15530423 15530423) (.lf 17152905 18437189)) (.spT (.lf 15448807 15448807) (.lf 17069314 18361957))) (.lf 26849736 26849736))) (.spC (.spT (.spC (.spT (.lf 15368346 15368346) (.lf 17002210 18270308)) (.spT (.lf 15289016 15289016) (.lf 16927857 18195955))) (.lf 26709302 26709302)) (.spT (.spC (.spT (.lf 15210793 15210793) (.lf 16860390 18120395)) (.spT (.lf 15133654 15133654) (.lf 16778702 18038707))) (.lf 26573221 26573221))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15057577 15057577) (.lf 16722152 17958269)) (.spT (.lf 14982540 14982540) (.lf 16640977 17877094))) (.lf 26441310 26441310)) (.spT (.spC (.spT (.lf 14908521 14908521) (.lf 16567919 17801942)) (.spT (.lf 14835501 14835501) (.lf 16503389 17721280))) (.lf 25351741 27256135))) (.spC (.spT (.spC (.spT (.lf 14763458 14763458) (.lf 16439078 17652369)) (.spT (.lf 14692374 14692374) (.lf 16374894 17580163))) (.lf 25215976 27088025)) (.spT (.spC (.spT (.lf 14622230 14622230) (.lf 16311117 17518546)) (.spT (.lf 14553006 14553006) (.lf 16263284 17454768))) (.lf 25056381 26926371)))) (.spC (.spC (.spT (.spC (.spT (.lf 14484685 14484685) (.lf 16182903 17374787)) (.spT (.lf 14417249 14417249) (.lf 16111891 17295884))) (.lf 25002594 26861302)) (.spT (.spC (.spT (.lf 14350681 14350681) (.lf 16056071 17229133)) (.spT (.lf 14284965 14284965) (.lf 15993474 17166536))) (.lf 24856380 26773072))) (.spC (.spT (.spC (.spT (.lf 14220085 14220085) (.lf 15938433 17097938)) (.spT (.lf 14156023 14156023) (.lf 15876356 17035860))) (.lf 24791325 26665964)) (.spT (.spC (.spT (.lf 14092766 14092766) (.lf 15822151 16970367)) (.spT (.lf 14030298 14030298) (.lf 15768098 16908592))) (.spC (.lf 24670510 26563116) (.lf 24670510 26563116))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p0 c4_B1a_sub_32_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p2 c4_B1a_sub_32_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p4 c4_B1a_sub_32_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p6 c4_B1a_sub_32_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p8 c4_B1a_sub_32_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p10 c4_B1a_sub_32_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p12 c4_B1a_sub_32_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B1a_sub_32_p14 c4_B1a_sub_32_p15))))

private theorem c4_B1a_sub_33_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13968604 13968604) (.lf 15710821 16845401)) (.spT (.lf 13907670 13907670) (.lf 15649690 16784270))) (.spC (.lf 24614839 26424400) (.lf 24614839 26424400))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_33_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13847482 13847482) (.lf 15585958 16718033)) (.spT (.lf 13788027 13788027) (.lf 15540562 16657505))) (.spC (.lf 24573142 26361548) (.lf 24573142 26361548))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_33_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13729291 13729291) (.lf 15494692 16598557)) (.spT (.lf 13671261 13671261) (.lf 15426997 16545906))) (.spC (.lf 24429251 26215691) (.lf 24429251 26215691))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_33_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13613925 13613925) (.lf 15374345 16485788)) (.spT (.lf 13557270 13557270) (.lf 15329391 16425849))) (.spC (.lf 24334010 26157909) (.lf 24286483 26086618))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_33_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13501285 13501285) (.lf 15277496 16373018)) (.spT (.lf 13445956 13445956) (.lf 15225303 16320826))) (.spC (.lf 24216123 26038124) (.spT (.lf 22774148 22774148) (.lf 24204299 25990827)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_33_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13391274 13391274) (.lf 15180785 16263129)) (.spT (.lf 13337227 13337227) (.lf 18008845 18008845))) (.spC (.lf 24098111 25918232) (.spT (.lf 22680463 22680463) (.lf 24121644 25894699)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_33_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12837134 13735404) (.lf 17959168 17959168)) (.spT (.lf 12799599 13691039) (.lf 17910094 17910094))) (.spC (.spT (.lf 22634532 22634532) (.lf 24080881 25844655)) (.spT (.lf 22589195 22589195) (.lf 24033894 25809415)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_33_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12697416 13590820) (.lf 17861613 17861613)) (.spT (.lf 12718540 13546799) (.lf 17813716 17813716))) (.spC (.spT (.lf 22544442 22544442) (.lf 23986999 25753767)) (.spT (.lf 22500262 22500262) (.lf 23951896 25706963)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_33 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13968604 13968604) (.lf 15710821 16845401)) (.spT (.lf 13907670 13907670) (.lf 15649690 16784270))) (.spC (.lf 24614839 26424400) (.lf 24614839 26424400))) (.spT (.spC (.spT (.lf 13847482 13847482) (.lf 15585958 16718033)) (.spT (.lf 13788027 13788027) (.lf 15540562 16657505))) (.spC (.lf 24573142 26361548) (.lf 24573142 26361548)))) (.spC (.spT (.spC (.spT (.lf 13729291 13729291) (.lf 15494692 16598557)) (.spT (.lf 13671261 13671261) (.lf 15426997 16545906))) (.spC (.lf 24429251 26215691) (.lf 24429251 26215691))) (.spT (.spC (.spT (.lf 13613925 13613925) (.lf 15374345 16485788)) (.spT (.lf 13557270 13557270) (.lf 15329391 16425849))) (.spC (.lf 24334010 26157909) (.lf 24286483 26086618))))) (.spC (.spC (.spT (.spC (.spT (.lf 13501285 13501285) (.lf 15277496 16373018)) (.spT (.lf 13445956 13445956) (.lf 15225303 16320826))) (.spC (.lf 24216123 26038124) (.spT (.lf 22774148 22774148) (.lf 24204299 25990827)))) (.spT (.spC (.spT (.lf 13391274 13391274) (.lf 15180785 16263129)) (.spT (.lf 13337227 13337227) (.lf 18008845 18008845))) (.spC (.lf 24098111 25918232) (.spT (.lf 22680463 22680463) (.lf 24121644 25894699))))) (.spC (.spT (.spC (.spT (.lf 12837134 13735404) (.lf 17959168 17959168)) (.spT (.lf 12799599 13691039) (.lf 17910094 17910094))) (.spC (.spT (.lf 22634532 22634532) (.lf 24080881 25844655)) (.spT (.lf 22589195 22589195) (.lf 24033894 25809415)))) (.spT (.spC (.spT (.lf 12697416 13590820) (.lf 17861613 17861613)) (.spT (.lf 12718540 13546799) (.lf 17813716 17813716))) (.spC (.spT (.lf 22544442 22544442) (.lf 23986999 25753767)) (.spT (.lf 22500262 22500262) (.lf 23951896 25706963))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) c4_B1a_sub_33_p0 c4_B1a_sub_33_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) c4_B1a_sub_33_p2 c4_B1a_sub_33_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) c4_B1a_sub_33_p4 c4_B1a_sub_33_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) c4_B1a_sub_33_p6 c4_B1a_sub_33_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16439945 16439945) (.lf 17993098 19369390)) (.spT (.lf 16392237 16392237) (.lf 17949212 19325505))) (.spT (.lf 16321362 16321362) (.lf 17888114 19246921))) (.lf 27624383 27624383)) (.spT (.spC (.spT (.lf 16228122 16228122) (.lf 17801003 19158187)) (.spT (.lf 16136293 16136293) (.lf 17714212 19062716))) (.lf 27459042 27459042))) (.spC (.spT (.spC (.spT (.lf 16045842 16045842) (.lf 17627860 18960150)) (.spT (.lf 15956740 15956740) (.lf 17541703 18873992))) (.lf 27299144 27299144)) (.spT (.spC (.spT (.lf 15868955 15868955) (.lf 17456899 18786920)) (.spT (.lf 15782458 15782458) (.lf 17388775 18701765))) (.lf 27144446 27144446)))) (.spC (.spC (.spT (.spC (.spT (.lf 15697222 15697222) (.lf 17304415 18617988)) (.spT (.lf 15613219 15613219) (.lf 17220085 18516792))) (.lf 26994716 26994716)) (.spT (.spC (.spT (.lf 15530423 15530423) (.lf 17152905 18437189)) (.spT (.lf 15448807 15448807) (.lf 17069314 18361957))) (.lf 26849736 26849736))) (.spC (.spT (.spC (.spT (.lf 15368346 15368346) (.lf 17002210 18270308)) (.spT (.lf 15289016 15289016) (.lf 16927857 18195955))) (.lf 26709302 26709302)) (.spT (.spC (.spT (.lf 15210793 15210793) (.lf 16860390 18120395)) (.spT (.lf 15133654 15133654) (.lf 16778702 18038707))) (.lf 26573221 26573221))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15057577 15057577) (.lf 16722152 17958269)) (.spT (.lf 14982540 14982540) (.lf 16640977 17877094))) (.lf 26441310 26441310)) (.spT (.spC (.spT (.lf 14908521 14908521) (.lf 16567919 17801942)) (.spT (.lf 14835501 14835501) (.lf 16503389 17721280))) (.lf 25351741 27256135))) (.spC (.spT (.spC (.spT (.lf 14763458 14763458) (.lf 16439078 17652369)) (.spT (.lf 14692374 14692374) (.lf 16374894 17580163))) (.lf 25215976 27088025)) (.spT (.spC (.spT (.lf 14622230 14622230) (.lf 16311117 17518546)) (.spT (.lf 14553006 14553006) (.lf 16263284 17454768))) (.lf 25056381 26926371)))) (.spC (.spC (.spT (.spC (.spT (.lf 14484685 14484685) (.lf 16182903 17374787)) (.spT (.lf 14417249 14417249) (.lf 16111891 17295884))) (.lf 25002594 26861302)) (.spT (.spC (.spT (.lf 14350681 14350681) (.lf 16056071 17229133)) (.spT (.lf 14284965 14284965) (.lf 15993474 17166536))) (.lf 24856380 26773072))) (.spC (.spT (.spC (.spT (.lf 14220085 14220085) (.lf 15938433 17097938)) (.spT (.lf 14156023 14156023) (.lf 15876356 17035860))) (.lf 24791325 26665964)) (.spT (.spC (.spT (.lf 14092766 14092766) (.lf 15822151 16970367)) (.spT (.lf 14030298 14030298) (.lf 15768098 16908592))) (.spC (.lf 24670510 26563116) (.lf 24670510 26563116))))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13968604 13968604) (.lf 15710821 16845401)) (.spT (.lf 13907670 13907670) (.lf 15649690 16784270))) (.spC (.lf 24614839 26424400) (.lf 24614839 26424400))) (.spT (.spC (.spT (.lf 13847482 13847482) (.lf 15585958 16718033)) (.spT (.lf 13788027 13788027) (.lf 15540562 16657505))) (.spC (.lf 24573142 26361548) (.lf 24573142 26361548)))) (.spC (.spT (.spC (.spT (.lf 13729291 13729291) (.lf 15494692 16598557)) (.spT (.lf 13671261 13671261) (.lf 15426997 16545906))) (.spC (.lf 24429251 26215691) (.lf 24429251 26215691))) (.spT (.spC (.spT (.lf 13613925 13613925) (.lf 15374345 16485788)) (.spT (.lf 13557270 13557270) (.lf 15329391 16425849))) (.spC (.lf 24334010 26157909) (.lf 24286483 26086618))))) (.spC (.spC (.spT (.spC (.spT (.lf 13501285 13501285) (.lf 15277496 16373018)) (.spT (.lf 13445956 13445956) (.lf 15225303 16320826))) (.spC (.lf 24216123 26038124) (.spT (.lf 22774148 22774148) (.lf 24204299 25990827)))) (.spT (.spC (.spT (.lf 13391274 13391274) (.lf 15180785 16263129)) (.spT (.lf 13337227 13337227) (.lf 18008845 18008845))) (.spC (.lf 24098111 25918232) (.spT (.lf 22680463 22680463) (.lf 24121644 25894699))))) (.spC (.spT (.spC (.spT (.lf 12837134 13735404) (.lf 17959168 17959168)) (.spT (.lf 12799599 13691039) (.lf 17910094 17910094))) (.spC (.spT (.lf 22634532 22634532) (.lf 24080881 25844655)) (.spT (.lf 22589195 22589195) (.lf 24033894 25809415)))) (.spT (.spC (.spT (.lf 12697416 13590820) (.lf 17861613 17861613)) (.spT (.lf 12718540 13546799) (.lf 17813716 17813716))) (.spC (.spT (.lf 22544442 22544442) (.lf 23986999 25753767)) (.spT (.lf 22500262 22500262) (.lf 23951896 25706963))))))) = true) :=
  ⟨c4_B1a_sub_32, c4_B1a_sub_33⟩
