-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:49.189346+00:00
-- url     : https://prove2.me/submissions/589fa2a1-d1e1-4ebc-8c3b-d35efa6b7857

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_37_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9694158 17789403) (.lf 11706154 21493303)) (.spT (.lf 9680006 17692186) (.lf 11689064 21436339))) (.lf 15718775 28861479)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩ ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9656410 17633708) (.lf 11660571 21368734)) (.spT (.lf 9596803 17582318) (.lf 11643515 21311881))) (.lf 15688105 28754132)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p2 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩ ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9578078 17534704) (.lf 11620796 21256990)) (.spT (.lf 9559371 17473884) (.lf 11598099 21188900))) (.lf 15657494 28639326)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p3 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9532660 17422997) (.lf 11565692 21127633)) (.spT (.lf 9568558 17381759) (.lf 11554485 21082805))) (.lf 15626942 28540034)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p4 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9514060 17330448) (.lf 11543125 21027855)) (.spT (.lf 9486403 17274085) (.lf 11509569 20960744))) (.lf 15596450 28425793)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p5 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩ ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9432179 17193103) (.lf 11498275 20921059)) (.spT (.lf 9404706 17136981) (.lf 11464785 20854079))) (.lf 15566018 28326889)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p6 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩ ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9395495 17037582) (.lf 11453556 20795780)) (.spT (.lf 9377216 17000327) (.lf 11431273 20751214))) (.lf 15535645 28220584)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p7 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9358919 16942400) (.lf 11408968 20685968)) (.spT (.lf 9340675 16899658) (.lf 11386728 20635928))) (.lf 15505332 28129644)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p8 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9331730 16851310) (.lf 11375823 20584002)) (.spT (.lf 9308969 16810472) (.lf 11348077 20534059))) (.lf 15475370 28024392)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p9 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩ ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9295349 16767639) (.lf 11331473 20485779)) (.spT (.lf 9277176 16719525) (.lf 11309319 20430395))) (.lf 15445174 27933805)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p10 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩ ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9263569 16675089) (.lf 11292731 20380517)) (.spT (.lf 9240875 16628837) (.lf 11265067 20325187))) (.lf 15430076 27843394)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p11 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9143998 16505575) (.lf 11254152 20286266)) (.spT (.lf 9135025 16454063) (.lf 11243108 20231045))) (.lf 15399998 27745640)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p12 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9117157 16426194) (.lf 11221116 20195787)) (.spT (.lf 9103723 16371123) (.lf 11204582 20135162))) (.lf 15369875 27662616)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p13 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9090368 16332561) (.lf 11188145 20091078)) (.spT (.lf 9072473 16295912) (.lf 11166121 20047030))) (.lf 15354880 27572646)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p14 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9054753 16249991) (.lf 11144312 19993784)) (.spT (.lf 9036894 16213414) (.lf 11122331 19949822))) (.lf 15324890 27482720)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_37_p15 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9033535 16171790) (.lf 11118196 19906809)) (.spT (.lf 9020302 16085035) (.lf 11101910 19857950))) (.lf 15302464 27400489)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_37 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9694158 17789403) (.lf 11706154 21493303)) (.spT (.lf 9680006 17692186) (.lf 11689064 21436339))) (.lf 15718775 28861479)) (.spT (.spC (.spT (.lf 9656410 17633708) (.lf 11660571 21368734)) (.spT (.lf 9596803 17582318) (.lf 11643515 21311881))) (.lf 15688105 28754132))) (.spC (.spT (.spC (.spT (.lf 9578078 17534704) (.lf 11620796 21256990)) (.spT (.lf 9559371 17473884) (.lf 11598099 21188900))) (.lf 15657494 28639326)) (.spT (.spC (.spT (.lf 9532660 17422997) (.lf 11565692 21127633)) (.spT (.lf 9568558 17381759) (.lf 11554485 21082805))) (.lf 15626942 28540034)))) (.spC (.spC (.spT (.spC (.spT (.lf 9514060 17330448) (.lf 11543125 21027855)) (.spT (.lf 9486403 17274085) (.lf 11509569 20960744))) (.lf 15596450 28425793)) (.spT (.spC (.spT (.lf 9432179 17193103) (.lf 11498275 20921059)) (.spT (.lf 9404706 17136981) (.lf 11464785 20854079))) (.lf 15566018 28326889))) (.spC (.spT (.spC (.spT (.lf 9395495 17037582) (.lf 11453556 20795780)) (.spT (.lf 9377216 17000327) (.lf 11431273 20751214))) (.lf 15535645 28220584)) (.spT (.spC (.spT (.lf 9358919 16942400) (.lf 11408968 20685968)) (.spT (.lf 9340675 16899658) (.lf 11386728 20635928))) (.lf 15505332 28129644))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9331730 16851310) (.lf 11375823 20584002)) (.spT (.lf 9308969 16810472) (.lf 11348077 20534059))) (.lf 15475370 28024392)) (.spT (.spC (.spT (.lf 9295349 16767639) (.lf 11331473 20485779)) (.spT (.lf 9277176 16719525) (.lf 11309319 20430395))) (.lf 15445174 27933805))) (.spC (.spT (.spC (.spT (.lf 9263569 16675089) (.lf 11292731 20380517)) (.spT (.lf 9240875 16628837) (.lf 11265067 20325187))) (.lf 15430076 27843394)) (.spT (.spC (.spT (.lf 9143998 16505575) (.lf 11254152 20286266)) (.spT (.lf 9135025 16454063) (.lf 11243108 20231045))) (.lf 15399998 27745640)))) (.spC (.spC (.spT (.spC (.spT (.lf 9117157 16426194) (.lf 11221116 20195787)) (.spT (.lf 9103723 16371123) (.lf 11204582 20135162))) (.lf 15369875 27662616)) (.spT (.spC (.spT (.lf 9090368 16332561) (.lf 11188145 20091078)) (.spT (.lf 9072473 16295912) (.lf 11166121 20047030))) (.lf 15354880 27572646))) (.spC (.spT (.spC (.spT (.lf 9054753 16249991) (.lf 11144312 19993784)) (.spT (.lf 9036894 16213414) (.lf 11122331 19949822))) (.lf 15324890 27482720)) (.spT (.spC (.spT (.lf 9033535 16171790) (.lf 11118196 19906809)) (.spT (.lf 9020302 16085035) (.lf 11101910 19857950))) (.lf 15302464 27400489)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211457607472666921555913080832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211418921846439253422322483200, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p0 c4_B11_sub_37_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211496293098894589689503678464, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p2 c4_B11_sub_37_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211612349977577594090275471360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211573664351349925956684873728, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p4 c4_B11_sub_37_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211651035603805262223866068992, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p6 c4_B11_sub_37_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211767092482488266624637861888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211728406856260598491047264256, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p8 c4_B11_sub_37_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211805778108715934758228459520, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p10 c4_B11_sub_37_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p12 c4_B11_sub_37_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) c4_B11_sub_37_p14 c4_B11_sub_37_p15))))

private theorem c4_B11_sub_38_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9003230 16043979) (.lf 11080899 19809754)) (.spT (.lf 8951178 16004295) (.lf 11070056 19766384))) (.lf 15280975 27320016)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8937232 15971694) (.lf 11052809 19727922)) (.spT (.lf 8928572 15932494) (.lf 11042099 19685082))) (.lf 15258613 27238021)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p2 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8907497 15848608) (.lf 11016035 19635370)) (.spT (.lf 8898756 15809082) (.lf 11005224 19592128))) (.lf 15236250 27156084)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p3 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8889511 15777424) (.lf 10993791 19556539)) (.spT (.lf 8872233 15736691) (.lf 10972423 19508461))) (.lf 15221386 27081760)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p4 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8859194 15705507) (.lf 10956298 19471735)) (.spT (.lf 8807811 15666502) (.lf 10945629 19429062))) (.lf 15199016 27007233)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p5 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8794915 15587540) (.lf 10929604 19387285)) (.spT (.lf 8782057 15550484) (.lf 10913625 19344674))) (.lf 15176763 26933056)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p6 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8769216 15563949) (.lf 10897666 19310022)) (.spT (.lf 8760652 15525038) (.lf 10887024 19267453))) (.lf 15161971 26859080)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p7 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8667133 15494031) (.lf 10876403 19232794)) (.spT (.lf 8650189 15289201) (.lf 10855139 19190266))) (.lf 15147178 26785119)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p8 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8636658 15256956) (.lf 10838159 19151920)) (.spT (.lf 8628240 15218498) (.lf 10827596 19109666))) (.lf 15132023 26724223)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p9 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8619814 15187507) (.lf 10817022 19074875)) (.spT (.lf 8607200 15150983) (.lf 10801192 19032662))) (.lf 15117246 26650337)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p10 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8606134 15124797) (.lf 10799854 19005995)) (.spT (.lf 8589423 15174602) (.lf 10778883 18964054))) (.lf 15102512 26591357)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p11 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8576853 15138579) (.lf 10763109 18922485)) (.spT (.lf 8568509 15110850) (.lf 10752639 18891075))) (.lf 15080411 26517686)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p12 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8551811 14996507) (.lf 10731684 18853206)) (.spT (.lf 8547643 14961778) (.lf 10726454 18816597))) (.lf 15065691 26451454)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p13 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8535136 14931723) (.lf 10710760 18780902)) (.spT (.lf 8526810 14898905) (.lf 10700310 18744329))) (.lf 15050985 26392632)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p14 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8518487 14870120) (.lf 10689866 18711790)) (.spT (.lf 8510168 14842553) (.lf 10679426 18680472))) (.lf 15036294 26326530)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_38_p15 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8497706 14807359) (.lf 10663788 18639658)) (.spT (.lf 8493550 14777945) (.lf 10658573 18608370))) (.lf 15021618 26267823)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_38 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9003230 16043979) (.lf 11080899 19809754)) (.spT (.lf 8951178 16004295) (.lf 11070056 19766384))) (.lf 15280975 27320016)) (.spT (.spC (.spT (.lf 8937232 15971694) (.lf 11052809 19727922)) (.spT (.lf 8928572 15932494) (.lf 11042099 19685082))) (.lf 15258613 27238021))) (.spC (.spT (.spC (.spT (.lf 8907497 15848608) (.lf 11016035 19635370)) (.spT (.lf 8898756 15809082) (.lf 11005224 19592128))) (.lf 15236250 27156084)) (.spT (.spC (.spT (.lf 8889511 15777424) (.lf 10993791 19556539)) (.spT (.lf 8872233 15736691) (.lf 10972423 19508461))) (.lf 15221386 27081760)))) (.spC (.spC (.spT (.spC (.spT (.lf 8859194 15705507) (.lf 10956298 19471735)) (.spT (.lf 8807811 15666502) (.lf 10945629 19429062))) (.lf 15199016 27007233)) (.spT (.spC (.spT (.lf 8794915 15587540) (.lf 10929604 19387285)) (.spT (.lf 8782057 15550484) (.lf 10913625 19344674))) (.lf 15176763 26933056))) (.spC (.spT (.spC (.spT (.lf 8769216 15563949) (.lf 10897666 19310022)) (.spT (.lf 8760652 15525038) (.lf 10887024 19267453))) (.lf 15161971 26859080)) (.spT (.spC (.spT (.lf 8667133 15494031) (.lf 10876403 19232794)) (.spT (.lf 8650189 15289201) (.lf 10855139 19190266))) (.lf 15147178 26785119))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8636658 15256956) (.lf 10838159 19151920)) (.spT (.lf 8628240 15218498) (.lf 10827596 19109666))) (.lf 15132023 26724223)) (.spT (.spC (.spT (.lf 8619814 15187507) (.lf 10817022 19074875)) (.spT (.lf 8607200 15150983) (.lf 10801192 19032662))) (.lf 15117246 26650337))) (.spC (.spT (.spC (.spT (.lf 8606134 15124797) (.lf 10799854 19005995)) (.spT (.lf 8589423 15174602) (.lf 10778883 18964054))) (.lf 15102512 26591357)) (.spT (.spC (.spT (.lf 8576853 15138579) (.lf 10763109 18922485)) (.spT (.lf 8568509 15110850) (.lf 10752639 18891075))) (.lf 15080411 26517686)))) (.spC (.spC (.spT (.spC (.spT (.lf 8551811 14996507) (.lf 10731684 18853206)) (.spT (.lf 8547643 14961778) (.lf 10726454 18816597))) (.lf 15065691 26451454)) (.spT (.spC (.spT (.lf 8535136 14931723) (.lf 10710760 18780902)) (.spT (.lf 8526810 14898905) (.lf 10700310 18744329))) (.lf 15050985 26392632))) (.spC (.spT (.spC (.spT (.lf 8518487 14870120) (.lf 10689866 18711790)) (.spT (.lf 8510168 14842553) (.lf 10679426 18680472))) (.lf 15036294 26326530)) (.spT (.spC (.spT (.lf 8497706 14807359) (.lf 10663788 18639658)) (.spT (.lf 8493550 14777945) (.lf 10658573 18608370))) (.lf 15021618 26267823)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p0 c4_B11_sub_38_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p2 c4_B11_sub_38_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p4 c4_B11_sub_38_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p6 c4_B11_sub_38_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p8 c4_B11_sub_38_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p10 c4_B11_sub_38_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p12 c4_B11_sub_38_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) c4_B11_sub_38_p14 c4_B11_sub_38_p15))))

private theorem c4_B11_sub_39_p0 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32039173 62705360) (.lf 32039173 62705360)) (.spC (.lf 31914264 61893451) (.lf 31914264 61893451))) (.spC (.spC (.lf 31790084 61147764) (.lf 31790084 61147764)) (.spC (.lf 31759039 60526864) (.lf 31759039 60526864)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_39_p1 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 31743849 60003147) (.lf 31743849 60003147)) (.spC (.lf 31728356 59507391) (.lf 31728356 59507391))) (.spC (.spC (.lf 31759341 59104802) (.lf 31759341 59104802)) (.spC (.lf 31790356 58732622) (.lf 31790356 58732622)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_39_p2 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31851327 58238221) (.lf 31851327 58238221)) (.spC (.lf 31975990 57677239) (.lf 31975990 57677239))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_39_p3 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32163595 57301906) (.lf 32163595 57301906)) (.spC (.lf 32368158 56987194) (.spC (.lf 32431377 56923975) (.lf 32431377 56923975)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_39 :
    evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 32039173 62705360) (.lf 32039173 62705360)) (.spC (.lf 31914264 61893451) (.lf 31914264 61893451))) (.spC (.spC (.lf 31790084 61147764) (.lf 31790084 61147764)) (.spC (.lf 31759039 60526864) (.lf 31759039 60526864)))) (.spC (.spC (.spC (.lf 31743849 60003147) (.lf 31743849 60003147)) (.spC (.lf 31728356 59507391) (.lf 31728356 59507391))) (.spC (.spC (.lf 31759341 59104802) (.lf 31759341 59104802)) (.spC (.lf 31790356 58732622) (.lf 31790356 58732622))))) (.spC (.spC (.spC (.lf 31851327 58238221) (.lf 31851327 58238221)) (.spC (.lf 31975990 57677239) (.lf 31975990 57677239))) (.spC (.spC (.lf 32163595 57301906) (.lf 32163595 57301906)) (.spC (.lf 32368158 56987194) (.spC (.lf 32431377 56923975) (.lf 32431377 56923975)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) c4_B11_sub_39_p0 c4_B11_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B11_sub_39_p2 c4_B11_sub_39_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9694158 17789403) (.lf 11706154 21493303)) (.spT (.lf 9680006 17692186) (.lf 11689064 21436339))) (.lf 15718775 28861479)) (.spT (.spC (.spT (.lf 9656410 17633708) (.lf 11660571 21368734)) (.spT (.lf 9596803 17582318) (.lf 11643515 21311881))) (.lf 15688105 28754132))) (.spC (.spT (.spC (.spT (.lf 9578078 17534704) (.lf 11620796 21256990)) (.spT (.lf 9559371 17473884) (.lf 11598099 21188900))) (.lf 15657494 28639326)) (.spT (.spC (.spT (.lf 9532660 17422997) (.lf 11565692 21127633)) (.spT (.lf 9568558 17381759) (.lf 11554485 21082805))) (.lf 15626942 28540034)))) (.spC (.spC (.spT (.spC (.spT (.lf 9514060 17330448) (.lf 11543125 21027855)) (.spT (.lf 9486403 17274085) (.lf 11509569 20960744))) (.lf 15596450 28425793)) (.spT (.spC (.spT (.lf 9432179 17193103) (.lf 11498275 20921059)) (.spT (.lf 9404706 17136981) (.lf 11464785 20854079))) (.lf 15566018 28326889))) (.spC (.spT (.spC (.spT (.lf 9395495 17037582) (.lf 11453556 20795780)) (.spT (.lf 9377216 17000327) (.lf 11431273 20751214))) (.lf 15535645 28220584)) (.spT (.spC (.spT (.lf 9358919 16942400) (.lf 11408968 20685968)) (.spT (.lf 9340675 16899658) (.lf 11386728 20635928))) (.lf 15505332 28129644))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9331730 16851310) (.lf 11375823 20584002)) (.spT (.lf 9308969 16810472) (.lf 11348077 20534059))) (.lf 15475370 28024392)) (.spT (.spC (.spT (.lf 9295349 16767639) (.lf 11331473 20485779)) (.spT (.lf 9277176 16719525) (.lf 11309319 20430395))) (.lf 15445174 27933805))) (.spC (.spT (.spC (.spT (.lf 9263569 16675089) (.lf 11292731 20380517)) (.spT (.lf 9240875 16628837) (.lf 11265067 20325187))) (.lf 15430076 27843394)) (.spT (.spC (.spT (.lf 9143998 16505575) (.lf 11254152 20286266)) (.spT (.lf 9135025 16454063) (.lf 11243108 20231045))) (.lf 15399998 27745640)))) (.spC (.spC (.spT (.spC (.spT (.lf 9117157 16426194) (.lf 11221116 20195787)) (.spT (.lf 9103723 16371123) (.lf 11204582 20135162))) (.lf 15369875 27662616)) (.spT (.spC (.spT (.lf 9090368 16332561) (.lf 11188145 20091078)) (.spT (.lf 9072473 16295912) (.lf 11166121 20047030))) (.lf 15354880 27572646))) (.spC (.spT (.spC (.spT (.lf 9054753 16249991) (.lf 11144312 19993784)) (.spT (.lf 9036894 16213414) (.lf 11122331 19949822))) (.lf 15324890 27482720)) (.spT (.spC (.spT (.lf 9033535 16171790) (.lf 11118196 19906809)) (.spT (.lf 9020302 16085035) (.lf 11101910 19857950))) (.lf 15302464 27400489)))))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9003230 16043979) (.lf 11080899 19809754)) (.spT (.lf 8951178 16004295) (.lf 11070056 19766384))) (.lf 15280975 27320016)) (.spT (.spC (.spT (.lf 8937232 15971694) (.lf 11052809 19727922)) (.spT (.lf 8928572 15932494) (.lf 11042099 19685082))) (.lf 15258613 27238021))) (.spC (.spT (.spC (.spT (.lf 8907497 15848608) (.lf 11016035 19635370)) (.spT (.lf 8898756 15809082) (.lf 11005224 19592128))) (.lf 15236250 27156084)) (.spT (.spC (.spT (.lf 8889511 15777424) (.lf 10993791 19556539)) (.spT (.lf 8872233 15736691) (.lf 10972423 19508461))) (.lf 15221386 27081760)))) (.spC (.spC (.spT (.spC (.spT (.lf 8859194 15705507) (.lf 10956298 19471735)) (.spT (.lf 8807811 15666502) (.lf 10945629 19429062))) (.lf 15199016 27007233)) (.spT (.spC (.spT (.lf 8794915 15587540) (.lf 10929604 19387285)) (.spT (.lf 8782057 15550484) (.lf 10913625 19344674))) (.lf 15176763 26933056))) (.spC (.spT (.spC (.spT (.lf 8769216 15563949) (.lf 10897666 19310022)) (.spT (.lf 8760652 15525038) (.lf 10887024 19267453))) (.lf 15161971 26859080)) (.spT (.spC (.spT (.lf 8667133 15494031) (.lf 10876403 19232794)) (.spT (.lf 8650189 15289201) (.lf 10855139 19190266))) (.lf 15147178 26785119))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8636658 15256956) (.lf 10838159 19151920)) (.spT (.lf 8628240 15218498) (.lf 10827596 19109666))) (.lf 15132023 26724223)) (.spT (.spC (.spT (.lf 8619814 15187507) (.lf 10817022 19074875)) (.spT (.lf 8607200 15150983) (.lf 10801192 19032662))) (.lf 15117246 26650337))) (.spC (.spT (.spC (.spT (.lf 8606134 15124797) (.lf 10799854 19005995)) (.spT (.lf 8589423 15174602) (.lf 10778883 18964054))) (.lf 15102512 26591357)) (.spT (.spC (.spT (.lf 8576853 15138579) (.lf 10763109 18922485)) (.spT (.lf 8568509 15110850) (.lf 10752639 18891075))) (.lf 15080411 26517686)))) (.spC (.spC (.spT (.spC (.spT (.lf 8551811 14996507) (.lf 10731684 18853206)) (.spT (.lf 8547643 14961778) (.lf 10726454 18816597))) (.lf 15065691 26451454)) (.spT (.spC (.spT (.lf 8535136 14931723) (.lf 10710760 18780902)) (.spT (.lf 8526810 14898905) (.lf 10700310 18744329))) (.lf 15050985 26392632))) (.spC (.spT (.spC (.spT (.lf 8518487 14870120) (.lf 10689866 18711790)) (.spT (.lf 8510168 14842553) (.lf 10679426 18680472))) (.lf 15036294 26326530)) (.spT (.spC (.spT (.lf 8497706 14807359) (.lf 10663788 18639658)) (.spT (.lf 8493550 14777945) (.lf 10658573 18608370))) (.lf 15021618 26267823)))))) = true) ∧
    (evalC4Tree fn4_B11_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 32039173 62705360) (.lf 32039173 62705360)) (.spC (.lf 31914264 61893451) (.lf 31914264 61893451))) (.spC (.spC (.lf 31790084 61147764) (.lf 31790084 61147764)) (.spC (.lf 31759039 60526864) (.lf 31759039 60526864)))) (.spC (.spC (.spC (.lf 31743849 60003147) (.lf 31743849 60003147)) (.spC (.lf 31728356 59507391) (.lf 31728356 59507391))) (.spC (.spC (.lf 31759341 59104802) (.lf 31759341 59104802)) (.spC (.lf 31790356 58732622) (.lf 31790356 58732622))))) (.spC (.spC (.spC (.lf 31851327 58238221) (.lf 31851327 58238221)) (.spC (.lf 31975990 57677239) (.lf 31975990 57677239))) (.spC (.spC (.lf 32163595 57301906) (.lf 32163595 57301906)) (.spC (.lf 32368158 56987194) (.spC (.lf 32431377 56923975) (.lf 32431377 56923975)))))) = true) :=
  ⟨c4_B11_sub_37, c4_B11_sub_38, c4_B11_sub_39⟩
