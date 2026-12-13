-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:03.138566+00:00
-- url     : https://prove2.me/submissions/b1f12ea6-cc55-4b0d-8bcb-b9c08b739adf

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_14_p0 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16109359 24428323) (.lf 19826904 30082089)) (.spT (.lf 15983995 24144746) (.lf 19672609 29831359))) (.spC (.spT (.lf 15783354 23901941) (.lf 19519510 29544299)) (.spT (.lf 15584871 23566686) (.lf 19367607 29316445)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p1 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15478598 23360904) (.lf 19235539 29071454)) (.spT (.lf 15343216 23149142) (.lf 19067298 28809746))) (.spC (.spT (.lf 15253778 22959774) (.lf 18956152 28587382)) (.spT (.lf 15002824 22629730) (.lf 18827073 28366103)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p2 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14904163 22456287) (.lf 18703264 28154938)) (.spT (.lf 14802676 22276765) (.lf 18575907 27936612))) (.spC (.spT (.lf 14702200 22099113) (.lf 18449819 27720542)) (.spT (.lf 14544574 21880516) (.lf 18341926 27540720)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p3 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14388221 21646018) (.lf 18234577 27344323)) (.spT (.lf 14304243 21484160) (.lf 18128149 27149206))) (.spC (.spT (.lf 14206758 21205761) (.lf 18004604 26972861)) (.spT (.lf 14123758 21064141) (.lf 17899416 26797548)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p4 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14047288 20917720) (.lf 17802503 26620084)) (.spT (.lf 13965220 20777690) (.lf 17698496 26446739))) (.spC (.spT (.lf 13759553 20581322) (.lf 17612228 26291537)) (.spT (.lf 13679244 20374929) (.lf 17509433 26120212)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p5 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 13599032 20254841) (.lf 17406761 25966434)) (.spT (.spC (.lf 13465096 20062320) (.lf 13465096 20062320)) (.lf 17321933 25813743))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p6 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 13399667 19938597) (.lf 13399667 19938597)) (.lf 17237763 25662073)) (.spT (.spC (.lf 13267360 19748274) (.lf 13267360 19748274)) (.lf 17153758 25510865))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p7 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 13201115 19639946) (.spT (.lf 14178701 14178701) (.lf 13201115 19601270))) (.lf 17068108 25373763)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p8 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14120168 14120168) (.lf 13162490 19535636)) (.spT (.lf 14062295 14062295) (.lf 13123965 19465008))) (.lf 17001565 25240678)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p9 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14005070 14005070) (.lf 13079051 19398849)) (.spT (.lf 13948482 13948482) (.lf 13034325 19328566))) (.lf 16918549 25107982)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p10 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13892520 13892520) (.lf 12996300 19263176)) (.spT (.lf 13837175 13837175) (.lf 12945434 19193235))) (.lf 16836181 24967955)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p11 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13782435 13782435) (.lf 12915851 19130972)) (.spT (.lf 13728292 13728292) (.lf 12878232 19068273))) (.lf 16771413 24845986)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p12 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13674735 13674735) (.lf 12840491 19003194)) (.spT (.lf 13621755 13621755) (.lf 12790577 18928323))) (.lf 16689761 24715342)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p13 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13569343 13569343) (.lf 12759270 18868065)) (.spT (.lf 13517489 13517489) (.lf 12715765 18799701))) (.lf 16624582 24601410)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_14_p14 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13466185 13466185) (.lf 12684800 18739568)) (.spT (.lf 13415422 13415422) (.lf 12647673 18683878))) (.lf 16551738 24471910)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_14 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 16109359 24428323) (.lf 19826904 30082089)) (.spT (.lf 15983995 24144746) (.lf 19672609 29831359))) (.spC (.spT (.lf 15783354 23901941) (.lf 19519510 29544299)) (.spT (.lf 15584871 23566686) (.lf 19367607 29316445)))) (.spC (.spC (.spT (.lf 15478598 23360904) (.lf 19235539 29071454)) (.spT (.lf 15343216 23149142) (.lf 19067298 28809746))) (.spC (.spT (.lf 15253778 22959774) (.lf 18956152 28587382)) (.spT (.lf 15002824 22629730) (.lf 18827073 28366103))))) (.spC (.spC (.spC (.spT (.lf 14904163 22456287) (.lf 18703264 28154938)) (.spT (.lf 14802676 22276765) (.lf 18575907 27936612))) (.spC (.spT (.lf 14702200 22099113) (.lf 18449819 27720542)) (.spT (.lf 14544574 21880516) (.lf 18341926 27540720)))) (.spC (.spC (.spT (.lf 14388221 21646018) (.lf 18234577 27344323)) (.spT (.lf 14304243 21484160) (.lf 18128149 27149206))) (.spC (.spT (.lf 14206758 21205761) (.lf 18004604 26972861)) (.spT (.lf 14123758 21064141) (.lf 17899416 26797548)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14047288 20917720) (.lf 17802503 26620084)) (.spT (.lf 13965220 20777690) (.lf 17698496 26446739))) (.spC (.spT (.lf 13759553 20581322) (.lf 17612228 26291537)) (.spT (.lf 13679244 20374929) (.lf 17509433 26120212)))) (.spC (.spC (.spT (.lf 13599032 20254841) (.lf 17406761 25966434)) (.spT (.spC (.lf 13465096 20062320) (.lf 13465096 20062320)) (.lf 17321933 25813743))) (.spC (.spT (.spC (.lf 13399667 19938597) (.lf 13399667 19938597)) (.lf 17237763 25662073)) (.spT (.spC (.lf 13267360 19748274) (.lf 13267360 19748274)) (.lf 17153758 25510865))))) (.spC (.spC (.spC (.spT (.spC (.lf 13201115 19639946) (.spT (.lf 14178701 14178701) (.lf 13201115 19601270))) (.lf 17068108 25373763)) (.spT (.spC (.spT (.lf 14120168 14120168) (.lf 13162490 19535636)) (.spT (.lf 14062295 14062295) (.lf 13123965 19465008))) (.lf 17001565 25240678))) (.spC (.spT (.spC (.spT (.lf 14005070 14005070) (.lf 13079051 19398849)) (.spT (.lf 13948482 13948482) (.lf 13034325 19328566))) (.lf 16918549 25107982)) (.spT (.spC (.spT (.lf 13892520 13892520) (.lf 12996300 19263176)) (.spT (.lf 13837175 13837175) (.lf 12945434 19193235))) (.lf 16836181 24967955)))) (.spC (.spC (.spT (.spC (.spT (.lf 13782435 13782435) (.lf 12915851 19130972)) (.spT (.lf 13728292 13728292) (.lf 12878232 19068273))) (.lf 16771413 24845986)) (.spT (.spC (.spT (.lf 13674735 13674735) (.lf 12840491 19003194)) (.spT (.lf 13621755 13621755) (.lf 12790577 18928323))) (.lf 16689761 24715342))) (.spC (.spT (.spC (.spT (.lf 13569343 13569343) (.lf 12759270 18868065)) (.spT (.lf 13517489 13517489) (.lf 12715765 18799701))) (.lf 16624582 24601410)) (.spT (.spC (.spT (.lf 13466185 13466185) (.lf 12684800 18739568)) (.spT (.lf 13415422 13415422) (.lf 12647673 18683878))) (.lf 16551738 24471910))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p0 c4_B5_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p2 c4_B5_sub_14_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p5 c4_B5_sub_14_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p7 c4_B5_sub_14_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p9 c4_B5_sub_14_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p11 c4_B5_sub_14_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B5_sub_14_p13 c4_B5_sub_14_p14)))))

private theorem c4_B5_sub_15_p0 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13365191 13365191) (.lf 12606323 18622458)) (.spT (.lf 13315485 13315485) (.lf 12569355 18560843))) (.lf 16481497 24355120)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p1 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13266294 13266294) (.lf 12532626 18495536)) (.spT (.lf 13217612 13217612) (.lf 12495802 18446437))) (.lf 16417242 24242673)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p2 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13169429 13169429) (.lf 12465301 18381416)) (.spT (.lf 13121740 13121740) (.lf 12428994 18320905))) (.lf 16353237 24130601)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p3 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13074535 13074535) (.lf 12392593 18261437)) (.spT (.lf 10401602 15317179) (.lf 12356428 18213217))) (.lf 16289481 24019029)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p4 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10347093 15264693) (.lf 12320259 18152254)) (.spT (.lf 10326923 15216285) (.lf 12296243 18098217))) (.lf 16225970 23908071)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p5 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10296708 15175199) (.lf 12260266 18048699)) (.spT (.lf 10266571 15076052) (.lf 12224382 17988893))) (.lf 16162711 23797367)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p6 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10193919 15076783) (.lf 12194595 17934891)) (.spT (.lf 10169020 14935110) (.lf 12164809 17881275))) (.lf 16099698 23702848)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p7 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10141340 14893004) (.lf 12131696 17831149)) (.spT (.lf 10111715 14895680) (.lf 12096258 17777991))) (.lf 16044777 23600852)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p8 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10087350 14803989) (.lf 12067110 17726492)) (.spT (.lf 10067667 14762600) (.lf 12043565 17679401))) (.lf 15990499 23500223)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p9 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10038220 14717904) (.lf 12008338 17626173)) (.spT (.lf 10008811 14673653) (.lf 11973157 17573402))) (.lf 15928158 23406711)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p10 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9986132 14627485) (.lf 11946027 17520663)) (.spT (.lf 9961823 14593815) (.lf 11916947 17479951))) (.lf 15881509 23305627)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p11 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9891077 14505486) (.lf 11887868 17431016)) (.spT (.lf 9913300 14466268) (.lf 11858901 17384670))) (.lf 15819592 23205013)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p12 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9843080 14422917) (.lf 11830181 17334250)) (.spT (.lf 9814243 14379458) (.lf 11795522 17282262))) (.lf 15773574 23128035)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p13 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9795158 14336903) (.lf 11772585 17234063)) (.spT (.lf 9766405 14299331) (.lf 11738027 17187986))) (.lf 15727497 23035881)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p14 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9744067 14221121) (.lf 11711180 17148916)) (.spT (.lf 9702244 14181170) (.lf 11688351 17103258))) (.lf 15666062 22943788)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_15_p15 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9678599 14140629) (.lf 11659865 17055595)) (.spT (.lf 9654981 14102218) (.lf 11631412 17010071))) (.lf 15620255 22852174)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_15 :
    evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13365191 13365191) (.lf 12606323 18622458)) (.spT (.lf 13315485 13315485) (.lf 12569355 18560843))) (.lf 16481497 24355120)) (.spT (.spC (.spT (.lf 13266294 13266294) (.lf 12532626 18495536)) (.spT (.lf 13217612 13217612) (.lf 12495802 18446437))) (.lf 16417242 24242673))) (.spC (.spT (.spC (.spT (.lf 13169429 13169429) (.lf 12465301 18381416)) (.spT (.lf 13121740 13121740) (.lf 12428994 18320905))) (.lf 16353237 24130601)) (.spT (.spC (.spT (.lf 13074535 13074535) (.lf 12392593 18261437)) (.spT (.lf 10401602 15317179) (.lf 12356428 18213217))) (.lf 16289481 24019029)))) (.spC (.spC (.spT (.spC (.spT (.lf 10347093 15264693) (.lf 12320259 18152254)) (.spT (.lf 10326923 15216285) (.lf 12296243 18098217))) (.lf 16225970 23908071)) (.spT (.spC (.spT (.lf 10296708 15175199) (.lf 12260266 18048699)) (.spT (.lf 10266571 15076052) (.lf 12224382 17988893))) (.lf 16162711 23797367))) (.spC (.spT (.spC (.spT (.lf 10193919 15076783) (.lf 12194595 17934891)) (.spT (.lf 10169020 14935110) (.lf 12164809 17881275))) (.lf 16099698 23702848)) (.spT (.spC (.spT (.lf 10141340 14893004) (.lf 12131696 17831149)) (.spT (.lf 10111715 14895680) (.lf 12096258 17777991))) (.lf 16044777 23600852))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10087350 14803989) (.lf 12067110 17726492)) (.spT (.lf 10067667 14762600) (.lf 12043565 17679401))) (.lf 15990499 23500223)) (.spT (.spC (.spT (.lf 10038220 14717904) (.lf 12008338 17626173)) (.spT (.lf 10008811 14673653) (.lf 11973157 17573402))) (.lf 15928158 23406711))) (.spC (.spT (.spC (.spT (.lf 9986132 14627485) (.lf 11946027 17520663)) (.spT (.lf 9961823 14593815) (.lf 11916947 17479951))) (.lf 15881509 23305627)) (.spT (.spC (.spT (.lf 9891077 14505486) (.lf 11887868 17431016)) (.spT (.lf 9913300 14466268) (.lf 11858901 17384670))) (.lf 15819592 23205013)))) (.spC (.spC (.spT (.spC (.spT (.lf 9843080 14422917) (.lf 11830181 17334250)) (.spT (.lf 9814243 14379458) (.lf 11795522 17282262))) (.lf 15773574 23128035)) (.spT (.spC (.spT (.lf 9795158 14336903) (.lf 11772585 17234063)) (.spT (.lf 9766405 14299331) (.lf 11738027 17187986))) (.lf 15727497 23035881))) (.spC (.spT (.spC (.spT (.lf 9744067 14221121) (.lf 11711180 17148916)) (.spT (.lf 9702244 14181170) (.lf 11688351 17103258))) (.lf 15666062 22943788)) (.spT (.spC (.spT (.lf 9678599 14140629) (.lf 11659865 17055595)) (.spT (.lf 9654981 14102218) (.lf 11631412 17010071))) (.lf 15620255 22852174)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p0 c4_B5_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p2 c4_B5_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p4 c4_B5_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p6 c4_B5_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p8 c4_B5_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p10 c4_B5_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p12 c4_B5_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B5_sub_15_p14 c4_B5_sub_15_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 16109359 24428323) (.lf 19826904 30082089)) (.spT (.lf 15983995 24144746) (.lf 19672609 29831359))) (.spC (.spT (.lf 15783354 23901941) (.lf 19519510 29544299)) (.spT (.lf 15584871 23566686) (.lf 19367607 29316445)))) (.spC (.spC (.spT (.lf 15478598 23360904) (.lf 19235539 29071454)) (.spT (.lf 15343216 23149142) (.lf 19067298 28809746))) (.spC (.spT (.lf 15253778 22959774) (.lf 18956152 28587382)) (.spT (.lf 15002824 22629730) (.lf 18827073 28366103))))) (.spC (.spC (.spC (.spT (.lf 14904163 22456287) (.lf 18703264 28154938)) (.spT (.lf 14802676 22276765) (.lf 18575907 27936612))) (.spC (.spT (.lf 14702200 22099113) (.lf 18449819 27720542)) (.spT (.lf 14544574 21880516) (.lf 18341926 27540720)))) (.spC (.spC (.spT (.lf 14388221 21646018) (.lf 18234577 27344323)) (.spT (.lf 14304243 21484160) (.lf 18128149 27149206))) (.spC (.spT (.lf 14206758 21205761) (.lf 18004604 26972861)) (.spT (.lf 14123758 21064141) (.lf 17899416 26797548)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14047288 20917720) (.lf 17802503 26620084)) (.spT (.lf 13965220 20777690) (.lf 17698496 26446739))) (.spC (.spT (.lf 13759553 20581322) (.lf 17612228 26291537)) (.spT (.lf 13679244 20374929) (.lf 17509433 26120212)))) (.spC (.spC (.spT (.lf 13599032 20254841) (.lf 17406761 25966434)) (.spT (.spC (.lf 13465096 20062320) (.lf 13465096 20062320)) (.lf 17321933 25813743))) (.spC (.spT (.spC (.lf 13399667 19938597) (.lf 13399667 19938597)) (.lf 17237763 25662073)) (.spT (.spC (.lf 13267360 19748274) (.lf 13267360 19748274)) (.lf 17153758 25510865))))) (.spC (.spC (.spC (.spT (.spC (.lf 13201115 19639946) (.spT (.lf 14178701 14178701) (.lf 13201115 19601270))) (.lf 17068108 25373763)) (.spT (.spC (.spT (.lf 14120168 14120168) (.lf 13162490 19535636)) (.spT (.lf 14062295 14062295) (.lf 13123965 19465008))) (.lf 17001565 25240678))) (.spC (.spT (.spC (.spT (.lf 14005070 14005070) (.lf 13079051 19398849)) (.spT (.lf 13948482 13948482) (.lf 13034325 19328566))) (.lf 16918549 25107982)) (.spT (.spC (.spT (.lf 13892520 13892520) (.lf 12996300 19263176)) (.spT (.lf 13837175 13837175) (.lf 12945434 19193235))) (.lf 16836181 24967955)))) (.spC (.spC (.spT (.spC (.spT (.lf 13782435 13782435) (.lf 12915851 19130972)) (.spT (.lf 13728292 13728292) (.lf 12878232 19068273))) (.lf 16771413 24845986)) (.spT (.spC (.spT (.lf 13674735 13674735) (.lf 12840491 19003194)) (.spT (.lf 13621755 13621755) (.lf 12790577 18928323))) (.lf 16689761 24715342))) (.spC (.spT (.spC (.spT (.lf 13569343 13569343) (.lf 12759270 18868065)) (.spT (.lf 13517489 13517489) (.lf 12715765 18799701))) (.lf 16624582 24601410)) (.spT (.spC (.spT (.lf 13466185 13466185) (.lf 12684800 18739568)) (.spT (.lf 13415422 13415422) (.lf 12647673 18683878))) (.lf 16551738 24471910))))))) = true) ∧
    (evalC4Tree fn4_B5_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13365191 13365191) (.lf 12606323 18622458)) (.spT (.lf 13315485 13315485) (.lf 12569355 18560843))) (.lf 16481497 24355120)) (.spT (.spC (.spT (.lf 13266294 13266294) (.lf 12532626 18495536)) (.spT (.lf 13217612 13217612) (.lf 12495802 18446437))) (.lf 16417242 24242673))) (.spC (.spT (.spC (.spT (.lf 13169429 13169429) (.lf 12465301 18381416)) (.spT (.lf 13121740 13121740) (.lf 12428994 18320905))) (.lf 16353237 24130601)) (.spT (.spC (.spT (.lf 13074535 13074535) (.lf 12392593 18261437)) (.spT (.lf 10401602 15317179) (.lf 12356428 18213217))) (.lf 16289481 24019029)))) (.spC (.spC (.spT (.spC (.spT (.lf 10347093 15264693) (.lf 12320259 18152254)) (.spT (.lf 10326923 15216285) (.lf 12296243 18098217))) (.lf 16225970 23908071)) (.spT (.spC (.spT (.lf 10296708 15175199) (.lf 12260266 18048699)) (.spT (.lf 10266571 15076052) (.lf 12224382 17988893))) (.lf 16162711 23797367))) (.spC (.spT (.spC (.spT (.lf 10193919 15076783) (.lf 12194595 17934891)) (.spT (.lf 10169020 14935110) (.lf 12164809 17881275))) (.lf 16099698 23702848)) (.spT (.spC (.spT (.lf 10141340 14893004) (.lf 12131696 17831149)) (.spT (.lf 10111715 14895680) (.lf 12096258 17777991))) (.lf 16044777 23600852))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10087350 14803989) (.lf 12067110 17726492)) (.spT (.lf 10067667 14762600) (.lf 12043565 17679401))) (.lf 15990499 23500223)) (.spT (.spC (.spT (.lf 10038220 14717904) (.lf 12008338 17626173)) (.spT (.lf 10008811 14673653) (.lf 11973157 17573402))) (.lf 15928158 23406711))) (.spC (.spT (.spC (.spT (.lf 9986132 14627485) (.lf 11946027 17520663)) (.spT (.lf 9961823 14593815) (.lf 11916947 17479951))) (.lf 15881509 23305627)) (.spT (.spC (.spT (.lf 9891077 14505486) (.lf 11887868 17431016)) (.spT (.lf 9913300 14466268) (.lf 11858901 17384670))) (.lf 15819592 23205013)))) (.spC (.spC (.spT (.spC (.spT (.lf 9843080 14422917) (.lf 11830181 17334250)) (.spT (.lf 9814243 14379458) (.lf 11795522 17282262))) (.lf 15773574 23128035)) (.spT (.spC (.spT (.lf 9795158 14336903) (.lf 11772585 17234063)) (.spT (.lf 9766405 14299331) (.lf 11738027 17187986))) (.lf 15727497 23035881))) (.spC (.spT (.spC (.spT (.lf 9744067 14221121) (.lf 11711180 17148916)) (.spT (.lf 9702244 14181170) (.lf 11688351 17103258))) (.lf 15666062 22943788)) (.spT (.spC (.spT (.lf 9678599 14140629) (.lf 11659865 17055595)) (.spT (.lf 9654981 14102218) (.lf 11631412 17010071))) (.lf 15620255 22852174)))))) = true) :=
  ⟨c4_B5_sub_14, c4_B5_sub_15⟩
