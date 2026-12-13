-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:42.714102+00:00
-- url     : https://prove2.me/submissions/2157ac86-7d59-48ad-b8ab-bda537685d68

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_29_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11603495 13863096) (.lf 13880816 16519971)) (.spT (.lf 11569467 13816612) (.lf 13840110 16465696))) (.lf 22775332 27146948)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11541285 13725151) (.lf 13806396 16421712)) (.spT (.lf 11507373 13678984) (.lf 13765829 16367623))) (.lf 22697600 27039465)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11481862 13653215) (.lf 13735311 16335893)) (.spT (.lf 11453843 13612838) (.lf 13701794 16288969))) (.lf 22762458 27083632)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11422294 13578925) (.lf 13664053 16247685)) (.spT (.lf 11394516 13538893) (.lf 13630823 16201163))) (.lf 22613918 26976447)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11362838 13500668) (.lf 13592928 16155537)) (.spT (.lf 11335097 13467327) (.lf 13559742 16115714))) (.lf 22596036 26910686)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11305671 13428295) (.lf 13524541 16069807)) (.spT (.lf 11278083 13388537) (.lf 13491538 16023603))) (.lf 22529901 26850717)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11145499 13253360) (.lf 13458715 15987162)) (.spT (.lf 11170706 13266439) (.lf 13425825 15941115))) (.lf 22453119 26753257)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11150590 13236625) (.lf 13401648 15906485)) (.spT (.lf 11118018 13192227) (.lf 13362500 15854287))) (.lf 22457396 26667388)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p8 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11035028 13108990) (.lf 13325317 15815695)) (.spT (.lf 11013601 13075434) (.lf 13299443 15776883))) (.lf 22451355 26641000)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p9 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10992080 13044089) (.lf 13273455 15740259)) (.spT (.lf 10965374 13011941) (.lf 13241207 15701561))) (.lf 22385708 26546811)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p10 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10943885 12979087) (.lf 13215257 15663436)) (.spT (.lf 10911947 12896884) (.lf 13176691 15624870))) (.lf 22309237 26458783)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p11 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10885333 12860389) (.lf 13144553 15581722)) (.spT (.lf 10864093 12827227) (.lf 13118905 15543250))) (.lf 22254824 26445501)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p12 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10837544 12803896) (.lf 13086846 15513282)) (.spT (.lf 10765357 12719827) (.lf 13061286 15474942))) (.lf 22178760 26357688)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p13 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10693433 12684639) (.lf 13035804 15434379)) (.spT (.lf 10667287 12653115) (.lf 13003931 15396132))) (.lf 22124666 26284207)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p14 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10642386 12623829) (.lf 12973575 15360442)) (.spT (.lf 10621640 12597552) (.lf 12948285 15328830))) (.lf 22128551 26259767)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_29_p15 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 10696646 12564960) (.lf 10618301 12559737)) (.lf 12916704 15289578)) (.spT (.spC (.lf 10602775 12538747) (.lf 10592350 12528322)) (.lf 12891476 15258043))) (.lf 22074579 26186512)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_29 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11603495 13863096) (.lf 13880816 16519971)) (.spT (.lf 11569467 13816612) (.lf 13840110 16465696))) (.lf 22775332 27146948)) (.spT (.spC (.spT (.lf 11541285 13725151) (.lf 13806396 16421712)) (.spT (.lf 11507373 13678984) (.lf 13765829 16367623))) (.lf 22697600 27039465))) (.spC (.spT (.spC (.spT (.lf 11481862 13653215) (.lf 13735311 16335893)) (.spT (.lf 11453843 13612838) (.lf 13701794 16288969))) (.lf 22762458 27083632)) (.spT (.spC (.spT (.lf 11422294 13578925) (.lf 13664053 16247685)) (.spT (.lf 11394516 13538893) (.lf 13630823 16201163))) (.lf 22613918 26976447)))) (.spC (.spC (.spT (.spC (.spT (.lf 11362838 13500668) (.lf 13592928 16155537)) (.spT (.lf 11335097 13467327) (.lf 13559742 16115714))) (.lf 22596036 26910686)) (.spT (.spC (.spT (.lf 11305671 13428295) (.lf 13524541 16069807)) (.spT (.lf 11278083 13388537) (.lf 13491538 16023603))) (.lf 22529901 26850717))) (.spC (.spT (.spC (.spT (.lf 11145499 13253360) (.lf 13458715 15987162)) (.spT (.lf 11170706 13266439) (.lf 13425825 15941115))) (.lf 22453119 26753257)) (.spT (.spC (.spT (.lf 11150590 13236625) (.lf 13401648 15906485)) (.spT (.lf 11118018 13192227) (.lf 13362500 15854287))) (.lf 22457396 26667388))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11035028 13108990) (.lf 13325317 15815695)) (.spT (.lf 11013601 13075434) (.lf 13299443 15776883))) (.lf 22451355 26641000)) (.spT (.spC (.spT (.lf 10992080 13044089) (.lf 13273455 15740259)) (.spT (.lf 10965374 13011941) (.lf 13241207 15701561))) (.lf 22385708 26546811))) (.spC (.spT (.spC (.spT (.lf 10943885 12979087) (.lf 13215257 15663436)) (.spT (.lf 10911947 12896884) (.lf 13176691 15624870))) (.lf 22309237 26458783)) (.spT (.spC (.spT (.lf 10885333 12860389) (.lf 13144553 15581722)) (.spT (.lf 10864093 12827227) (.lf 13118905 15543250))) (.lf 22254824 26445501)))) (.spC (.spC (.spT (.spC (.spT (.lf 10837544 12803896) (.lf 13086846 15513282)) (.spT (.lf 10765357 12719827) (.lf 13061286 15474942))) (.lf 22178760 26357688)) (.spT (.spC (.spT (.lf 10693433 12684639) (.lf 13035804 15434379)) (.spT (.lf 10667287 12653115) (.lf 13003931 15396132))) (.lf 22124666 26284207))) (.spC (.spT (.spC (.spT (.lf 10642386 12623829) (.lf 12973575 15360442)) (.spT (.lf 10621640 12597552) (.lf 12948285 15328830))) (.lf 22128551 26259767)) (.spT (.spC (.spT (.spC (.lf 10696646 12564960) (.lf 10618301 12559737)) (.lf 12916704 15289578)) (.spT (.spC (.lf 10602775 12538747) (.lf 10592350 12528322)) (.lf 12891476 15258043))) (.lf 22074579 26186512)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p0 c4_B2b_sub_29_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p2 c4_B2b_sub_29_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p4 c4_B2b_sub_29_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p6 c4_B2b_sub_29_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p8 c4_B2b_sub_29_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p10 c4_B2b_sub_29_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p12 c4_B2b_sub_29_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B2b_sub_29_p14 c4_B2b_sub_29_p15))))

private theorem c4_B2b_sub_30_p0 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 10555618 12510806) (.spT (.lf 10313121 10313121) (.lf 10565926 12490189))) (.lf 12867801 15225107)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p1 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10296476 10296476) (.lf 10545259 12469435)) (.spT (.lf 10279903 10279903) (.lf 10529835 12448869))) (.lf 12836370 15187390)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p2 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 22001746 26111233) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p3 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10263403 10263403) (.lf 10515116 12435417)) (.spT (.lf 10246974 10246974) (.lf 10504847 12414879))) (.lf 12818427 15158570)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p4 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10230616 10230616) (.lf 10489519 12399479)) (.spT (.lf 10214329 10214329) (.lf 10479276 12384114))) (.lf 12787223 15121125)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p5 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21958816 26032549) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p6 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10198112 10198112) (.lf 10463922 12366236)) (.spT (.lf 10181964 10181964) (.lf 10448594 12345798))) (.lf 12756020 15081240)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p7 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10165886 10165886) (.lf 10433306 12330222)) (.spT (.lf 10149876 10149876) (.lf 10418008 12309825))) (.lf 12731130 15050128)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p8 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21962331 26025071) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p9 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10133935 10133935) (.lf 10407881 12297016)) (.spT (.lf 10118062 10118062) (.lf 10392613 12276658))) (.lf 12706316 15016710)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p10 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10102256 10102256) (.lf 10377382 12259801)) (.spT (.lf 10086517 10086517) (.lf 10367218 12244555))) (.lf 12687694 14985673)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p11 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21908817 25952496) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p12 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10070844 10070844) (.lf 10353143 12230761)) (.spT (.lf 10055238 10055238) (.lf 10338007 12210580))) (.lf 12656642 14959039)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p13 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10039698 10039698) (.lf 10322812 12188877)) (.spT (.lf 10024223 10024223) (.lf 10312740 12173770))) (.lf 12631874 14921886)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p14 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21855196 25879786) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p15 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10008812 10008812) (.lf 10297658 12158431)) (.spT (.lf 9993467 9993467) (.lf 10282589 12143362))) (.lf 12601094 14884781)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p16 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9978185 9978185) (.lf 10272454 12124029)) (.spT (.lf 9962967 9962967) (.lf 10257413 12108989))) (.lf 12576386 14860073)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p17 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21801943 25883271) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p18 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9947813 9947813) (.lf 10247883 12094586)) (.spT (.lf 9932721 9932721) (.lf 10232864 12074560))) (.lf 12558563 14826752)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p19 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9917692 9917692) (.lf 10222988 12059416)) (.spT (.lf 9902725 9902725) (.lf 10203002 12044426))) (.lf 12534178 14796270)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p20 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21748773 25811005) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p21 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9887820 9887820) (.lf 10193508 12026475)) (.spT (.lf 9872976 9872976) (.lf 10183553 12011543))) (.lf 12515770 14769277)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p22 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9858193 9858193) (.lf 10168728 11995317)) (.spT (.lf 9843471 9843471) (.lf 10158792 11980414))) (.lf 12491443 14732788)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_30_p23 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 21829651 25738902) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_30 :
    evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10555618 12510806) (.spT (.lf 10313121 10313121) (.lf 10565926 12490189))) (.lf 12867801 15225107)) (.spT (.spC (.spT (.lf 10296476 10296476) (.lf 10545259 12469435)) (.spT (.lf 10279903 10279903) (.lf 10529835 12448869))) (.lf 12836370 15187390))) (.lf 22001746 26111233)) (.spT (.spC (.spT (.spC (.spT (.lf 10263403 10263403) (.lf 10515116 12435417)) (.spT (.lf 10246974 10246974) (.lf 10504847 12414879))) (.lf 12818427 15158570)) (.spT (.spC (.spT (.lf 10230616 10230616) (.lf 10489519 12399479)) (.spT (.lf 10214329 10214329) (.lf 10479276 12384114))) (.lf 12787223 15121125))) (.lf 21958816 26032549))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10198112 10198112) (.lf 10463922 12366236)) (.spT (.lf 10181964 10181964) (.lf 10448594 12345798))) (.lf 12756020 15081240)) (.spT (.spC (.spT (.lf 10165886 10165886) (.lf 10433306 12330222)) (.spT (.lf 10149876 10149876) (.lf 10418008 12309825))) (.lf 12731130 15050128))) (.lf 21962331 26025071)) (.spT (.spC (.spT (.spC (.spT (.lf 10133935 10133935) (.lf 10407881 12297016)) (.spT (.lf 10118062 10118062) (.lf 10392613 12276658))) (.lf 12706316 15016710)) (.spT (.spC (.spT (.lf 10102256 10102256) (.lf 10377382 12259801)) (.spT (.lf 10086517 10086517) (.lf 10367218 12244555))) (.lf 12687694 14985673))) (.lf 21908817 25952496)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10070844 10070844) (.lf 10353143 12230761)) (.spT (.lf 10055238 10055238) (.lf 10338007 12210580))) (.lf 12656642 14959039)) (.spT (.spC (.spT (.lf 10039698 10039698) (.lf 10322812 12188877)) (.spT (.lf 10024223 10024223) (.lf 10312740 12173770))) (.lf 12631874 14921886))) (.lf 21855196 25879786)) (.spT (.spC (.spT (.spC (.spT (.lf 10008812 10008812) (.lf 10297658 12158431)) (.spT (.lf 9993467 9993467) (.lf 10282589 12143362))) (.lf 12601094 14884781)) (.spT (.spC (.spT (.lf 9978185 9978185) (.lf 10272454 12124029)) (.spT (.lf 9962967 9962967) (.lf 10257413 12108989))) (.lf 12576386 14860073))) (.lf 21801943 25883271))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9947813 9947813) (.lf 10247883 12094586)) (.spT (.lf 9932721 9932721) (.lf 10232864 12074560))) (.lf 12558563 14826752)) (.spT (.spC (.spT (.lf 9917692 9917692) (.lf 10222988 12059416)) (.spT (.lf 9902725 9902725) (.lf 10203002 12044426))) (.lf 12534178 14796270))) (.lf 21748773 25811005)) (.spT (.spC (.spT (.spC (.spT (.lf 9887820 9887820) (.lf 10193508 12026475)) (.spT (.lf 9872976 9872976) (.lf 10183553 12011543))) (.lf 12515770 14769277)) (.spT (.spC (.spT (.lf 9858193 9858193) (.lf 10168728 11995317)) (.spT (.lf 9843471 9843471) (.lf 10158792 11980414))) (.lf 12491443 14732788))) (.lf 21829651 25738902))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p0 c4_B2b_sub_30_p1) c4_B2b_sub_30_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p3 c4_B2b_sub_30_p4) c4_B2b_sub_30_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p6 c4_B2b_sub_30_p7) c4_B2b_sub_30_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p9 c4_B2b_sub_30_p10) c4_B2b_sub_30_p11))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p12 c4_B2b_sub_30_p13) c4_B2b_sub_30_p14) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p15 c4_B2b_sub_30_p16) c4_B2b_sub_30_p17)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p18 c4_B2b_sub_30_p19) c4_B2b_sub_30_p20) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B2b_sub_30_p21 c4_B2b_sub_30_p22) c4_B2b_sub_30_p23))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11603495 13863096) (.lf 13880816 16519971)) (.spT (.lf 11569467 13816612) (.lf 13840110 16465696))) (.lf 22775332 27146948)) (.spT (.spC (.spT (.lf 11541285 13725151) (.lf 13806396 16421712)) (.spT (.lf 11507373 13678984) (.lf 13765829 16367623))) (.lf 22697600 27039465))) (.spC (.spT (.spC (.spT (.lf 11481862 13653215) (.lf 13735311 16335893)) (.spT (.lf 11453843 13612838) (.lf 13701794 16288969))) (.lf 22762458 27083632)) (.spT (.spC (.spT (.lf 11422294 13578925) (.lf 13664053 16247685)) (.spT (.lf 11394516 13538893) (.lf 13630823 16201163))) (.lf 22613918 26976447)))) (.spC (.spC (.spT (.spC (.spT (.lf 11362838 13500668) (.lf 13592928 16155537)) (.spT (.lf 11335097 13467327) (.lf 13559742 16115714))) (.lf 22596036 26910686)) (.spT (.spC (.spT (.lf 11305671 13428295) (.lf 13524541 16069807)) (.spT (.lf 11278083 13388537) (.lf 13491538 16023603))) (.lf 22529901 26850717))) (.spC (.spT (.spC (.spT (.lf 11145499 13253360) (.lf 13458715 15987162)) (.spT (.lf 11170706 13266439) (.lf 13425825 15941115))) (.lf 22453119 26753257)) (.spT (.spC (.spT (.lf 11150590 13236625) (.lf 13401648 15906485)) (.spT (.lf 11118018 13192227) (.lf 13362500 15854287))) (.lf 22457396 26667388))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11035028 13108990) (.lf 13325317 15815695)) (.spT (.lf 11013601 13075434) (.lf 13299443 15776883))) (.lf 22451355 26641000)) (.spT (.spC (.spT (.lf 10992080 13044089) (.lf 13273455 15740259)) (.spT (.lf 10965374 13011941) (.lf 13241207 15701561))) (.lf 22385708 26546811))) (.spC (.spT (.spC (.spT (.lf 10943885 12979087) (.lf 13215257 15663436)) (.spT (.lf 10911947 12896884) (.lf 13176691 15624870))) (.lf 22309237 26458783)) (.spT (.spC (.spT (.lf 10885333 12860389) (.lf 13144553 15581722)) (.spT (.lf 10864093 12827227) (.lf 13118905 15543250))) (.lf 22254824 26445501)))) (.spC (.spC (.spT (.spC (.spT (.lf 10837544 12803896) (.lf 13086846 15513282)) (.spT (.lf 10765357 12719827) (.lf 13061286 15474942))) (.lf 22178760 26357688)) (.spT (.spC (.spT (.lf 10693433 12684639) (.lf 13035804 15434379)) (.spT (.lf 10667287 12653115) (.lf 13003931 15396132))) (.lf 22124666 26284207))) (.spC (.spT (.spC (.spT (.lf 10642386 12623829) (.lf 12973575 15360442)) (.spT (.lf 10621640 12597552) (.lf 12948285 15328830))) (.lf 22128551 26259767)) (.spT (.spC (.spT (.spC (.lf 10696646 12564960) (.lf 10618301 12559737)) (.lf 12916704 15289578)) (.spT (.spC (.lf 10602775 12538747) (.lf 10592350 12528322)) (.lf 12891476 15258043))) (.lf 22074579 26186512)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 10555618 12510806) (.spT (.lf 10313121 10313121) (.lf 10565926 12490189))) (.lf 12867801 15225107)) (.spT (.spC (.spT (.lf 10296476 10296476) (.lf 10545259 12469435)) (.spT (.lf 10279903 10279903) (.lf 10529835 12448869))) (.lf 12836370 15187390))) (.lf 22001746 26111233)) (.spT (.spC (.spT (.spC (.spT (.lf 10263403 10263403) (.lf 10515116 12435417)) (.spT (.lf 10246974 10246974) (.lf 10504847 12414879))) (.lf 12818427 15158570)) (.spT (.spC (.spT (.lf 10230616 10230616) (.lf 10489519 12399479)) (.spT (.lf 10214329 10214329) (.lf 10479276 12384114))) (.lf 12787223 15121125))) (.lf 21958816 26032549))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10198112 10198112) (.lf 10463922 12366236)) (.spT (.lf 10181964 10181964) (.lf 10448594 12345798))) (.lf 12756020 15081240)) (.spT (.spC (.spT (.lf 10165886 10165886) (.lf 10433306 12330222)) (.spT (.lf 10149876 10149876) (.lf 10418008 12309825))) (.lf 12731130 15050128))) (.lf 21962331 26025071)) (.spT (.spC (.spT (.spC (.spT (.lf 10133935 10133935) (.lf 10407881 12297016)) (.spT (.lf 10118062 10118062) (.lf 10392613 12276658))) (.lf 12706316 15016710)) (.spT (.spC (.spT (.lf 10102256 10102256) (.lf 10377382 12259801)) (.spT (.lf 10086517 10086517) (.lf 10367218 12244555))) (.lf 12687694 14985673))) (.lf 21908817 25952496)))) (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10070844 10070844) (.lf 10353143 12230761)) (.spT (.lf 10055238 10055238) (.lf 10338007 12210580))) (.lf 12656642 14959039)) (.spT (.spC (.spT (.lf 10039698 10039698) (.lf 10322812 12188877)) (.spT (.lf 10024223 10024223) (.lf 10312740 12173770))) (.lf 12631874 14921886))) (.lf 21855196 25879786)) (.spT (.spC (.spT (.spC (.spT (.lf 10008812 10008812) (.lf 10297658 12158431)) (.spT (.lf 9993467 9993467) (.lf 10282589 12143362))) (.lf 12601094 14884781)) (.spT (.spC (.spT (.lf 9978185 9978185) (.lf 10272454 12124029)) (.spT (.lf 9962967 9962967) (.lf 10257413 12108989))) (.lf 12576386 14860073))) (.lf 21801943 25883271))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9947813 9947813) (.lf 10247883 12094586)) (.spT (.lf 9932721 9932721) (.lf 10232864 12074560))) (.lf 12558563 14826752)) (.spT (.spC (.spT (.lf 9917692 9917692) (.lf 10222988 12059416)) (.spT (.lf 9902725 9902725) (.lf 10203002 12044426))) (.lf 12534178 14796270))) (.lf 21748773 25811005)) (.spT (.spC (.spT (.spC (.spT (.lf 9887820 9887820) (.lf 10193508 12026475)) (.spT (.lf 9872976 9872976) (.lf 10183553 12011543))) (.lf 12515770 14769277)) (.spT (.spC (.spT (.lf 9858193 9858193) (.lf 10168728 11995317)) (.spT (.lf 9843471 9843471) (.lf 10158792 11980414))) (.lf 12491443 14732788))) (.lf 21829651 25738902))))) = true) :=
  ⟨c4_B2b_sub_29, c4_B2b_sub_30⟩
