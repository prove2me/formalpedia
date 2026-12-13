-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P02_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:33:46.072354+00:00
-- url     : https://prove2.me/submissions/5a64b341-2661-4979-9cc7-03ade3300c83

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

private theorem c4_B12_sub_80_p0 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15039988 19560057) (.lf 17421887 22690552)) (.spT (.lf 15025272 19511979) (.lf 17404840 22639411))) (.lf 27009004 35196329)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p1 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14956614 19480950) (.lf 17404059 22608241)) (.spT (.lf 15009926 19441513) (.lf 17387063 22565751))) (.lf 27039225 35117324)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p2 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14942008 19408051) (.lf 17387063 22532289)) (.spT (.lf 14927401 19368614) (.lf 17370067 22489798))) (.lf 27039225 35084773)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p3 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14919315 19330654) (.lf 17360658 22450148)) (.spT (.lf 14919315 19296747) (.lf 17360658 22416240))) (.lf 27082626 35019671)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p4 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14904746 19257748) (.lf 17343704 22374195)) (.spT (.lf 14904746 19223840) (.lf 17343704 22340287))) (.lf 27082626 34943718)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p5 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14888209 19186355) (.lf 17324462 22299344)) (.spT (.lf 14888209 19152617) (.lf 17324462 22265606))) (.lf 27082626 34878615)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p6 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14873712 19056676) (.lf 17307593 22234241)) (.spT (.lf 14873712 19014503) (.lf 17307593 22192069))) (.lf 27169430 34856915)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p7 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14859216 18977801) (.lf 17290724 22152270)) (.spT (.lf 14859216 18944063) (.lf 17290724 22118532))) (.lf 27169430 34791812)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p8 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14851967 18915262) (.lf 17282289 22088183)) (.spT (.lf 14844719 18874638) (.lf 17273855 22046010))) (.lf 27169430 34727725)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p9 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14770027 18844822) (.lf 17265420 22014646)) (.spT (.lf 14762812 18812633) (.lf 17256986 21980908))) (.lf 27169430 34662622)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p10 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14760415 18773276) (.lf 17254184 21941036)) (.spT (.lf 14753236 18749640) (.lf 17245792 21915860))) (.lf 27256226 34597529)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p11 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14753261 18717445) (.lf 17245821 21883670)) (.spT (.lf 14738895 18686943) (.lf 17229028 21850085))) (.lf 27269542 34546346)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p12 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14738888 18655520) (.lf 17229020 21818661)) (.spT (.lf 14671587 18621936) (.lf 17229020 21785076))) (.lf 27269529 34481331)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p13 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14724530 18592808) (.lf 17212236 21752867)) (.spT (.lf 14657295 18559206) (.lf 17212236 21719265))) (.lf 27282850 34430123)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p14 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14657295 18524119) (.lf 17212236 21684178)) (.spT (.lf 14650138 18433246) (.lf 17203831 21658964))) (.lf 27296172 34378915)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_80_p15 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14635806 18404211) (.lf 17187002 21626774)) (.spT (.lf 14635806 18370577) (.lf 17187002 21593140))) (.lf 27309494 34327707)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_80 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15039988 19560057) (.lf 17421887 22690552)) (.spT (.lf 15025272 19511979) (.lf 17404840 22639411))) (.lf 27009004 35196329)) (.spT (.spC (.spT (.lf 14956614 19480950) (.lf 17404059 22608241)) (.spT (.lf 15009926 19441513) (.lf 17387063 22565751))) (.lf 27039225 35117324))) (.spC (.spT (.spC (.spT (.lf 14942008 19408051) (.lf 17387063 22532289)) (.spT (.lf 14927401 19368614) (.lf 17370067 22489798))) (.lf 27039225 35084773)) (.spT (.spC (.spT (.lf 14919315 19330654) (.lf 17360658 22450148)) (.spT (.lf 14919315 19296747) (.lf 17360658 22416240))) (.lf 27082626 35019671)))) (.spC (.spC (.spT (.spC (.spT (.lf 14904746 19257748) (.lf 17343704 22374195)) (.spT (.lf 14904746 19223840) (.lf 17343704 22340287))) (.lf 27082626 34943718)) (.spT (.spC (.spT (.lf 14888209 19186355) (.lf 17324462 22299344)) (.spT (.lf 14888209 19152617) (.lf 17324462 22265606))) (.lf 27082626 34878615))) (.spC (.spT (.spC (.spT (.lf 14873712 19056676) (.lf 17307593 22234241)) (.spT (.lf 14873712 19014503) (.lf 17307593 22192069))) (.lf 27169430 34856915)) (.spT (.spC (.spT (.lf 14859216 18977801) (.lf 17290724 22152270)) (.spT (.lf 14859216 18944063) (.lf 17290724 22118532))) (.lf 27169430 34791812))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14851967 18915262) (.lf 17282289 22088183)) (.spT (.lf 14844719 18874638) (.lf 17273855 22046010))) (.lf 27169430 34727725)) (.spT (.spC (.spT (.lf 14770027 18844822) (.lf 17265420 22014646)) (.spT (.lf 14762812 18812633) (.lf 17256986 21980908))) (.lf 27169430 34662622))) (.spC (.spT (.spC (.spT (.lf 14760415 18773276) (.lf 17254184 21941036)) (.spT (.lf 14753236 18749640) (.lf 17245792 21915860))) (.lf 27256226 34597529)) (.spT (.spC (.spT (.lf 14753261 18717445) (.lf 17245821 21883670)) (.spT (.lf 14738895 18686943) (.lf 17229028 21850085))) (.lf 27269542 34546346)))) (.spC (.spC (.spT (.spC (.spT (.lf 14738888 18655520) (.lf 17229020 21818661)) (.spT (.lf 14671587 18621936) (.lf 17229020 21785076))) (.lf 27269529 34481331)) (.spT (.spC (.spT (.lf 14724530 18592808) (.lf 17212236 21752867)) (.spT (.lf 14657295 18559206) (.lf 17212236 21719265))) (.lf 27282850 34430123))) (.spC (.spT (.spC (.spT (.lf 14657295 18524119) (.lf 17212236 21684178)) (.spT (.lf 14650138 18433246) (.lf 17203831 21658964))) (.lf 27296172 34378915)) (.spT (.spC (.spT (.lf 14635806 18404211) (.lf 17187002 21626774)) (.spT (.lf 14635806 18370577) (.lf 17187002 21593140))) (.lf 27309494 34327707)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p0 c4_B12_sub_80_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p2 c4_B12_sub_80_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p4 c4_B12_sub_80_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p6 c4_B12_sub_80_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p8 c4_B12_sub_80_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p10 c4_B12_sub_80_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p12 c4_B12_sub_80_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B12_sub_80_p14 c4_B12_sub_80_p15))))

private theorem c4_B12_sub_81_p0 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14635793 18399923) (.lf 17186986 21555346)) (.spT (.lf 14635793 18349538) (.lf 17186986 21538529))) (.lf 27309468 34360057)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p1 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14628584 18318220) (.lf 17178520 21505640)) (.spT (.lf 14621416 18286114) (.lf 17170103 21471974))) (.lf 27336138 34322856)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p2 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14587881 18257028) (.lf 17170103 21442887)) (.spT (.lf 14621416 18231778) (.lf 17170103 21417637))) (.lf 27336138 34268519)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p3 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14580695 18170012) (.lf 17161646 21387820)) (.spT (.lf 14547176 18136328) (.lf 17161646 21354137))) (.lf 27349486 34228136)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p4 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14573534 18130755) (.lf 17153216 21346983)) (.spT (.lf 14540031 18088630) (.lf 17153216 21304858))) (.lf 27362905 34176749)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p5 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14525637 18050403) (.lf 17136235 21263447)) (.spT (.lf 14539933 18030374) (.lf 17153101 21246581))) (.lf 27389627 34139475)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p6 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14534590 18004500) (.lf 17146798 21219524)) (.spT (.lf 14534590 17987804) (.lf 17146798 21202828))) (.lf 27564083 34095892)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p7 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14520458 17957716) (.lf 17130126 21169615)) (.spT (.lf 14520458 17932648) (.lf 17130126 21144546))) (.lf 27591014 34058564)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p8 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14520465 17902568) (.lf 17130134 21114468)) (.spT (.lf 14520465 17877487) (.lf 17130134 21089387))) (.lf 27604493 34018074)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p9 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14520459 17852603) (.lf 17130126 21064502)) (.spT (.lf 14520459 17827498) (.lf 17130126 21039396))) (.lf 27631450 33980709)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p10 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14486987 17775477) (.lf 17130110 21020830)) (.spT (.lf 14486987 17750372) (.lf 17130110 20995725))) (.lf 27631424 33937025)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p11 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14479896 17718625) (.lf 17121725 20962389)) (.spT (.lf 14479896 17701872) (.lf 17121725 20945636))) (.lf 27658434 33899586)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p12 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14453458 17681200) (.lf 17130024 20926537)) (.spT (.lf 14472740 17650853) (.lf 17113263 20893014))) (.lf 27671841 33870005)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p13 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14453430 17631061) (.lf 17129991 20876391)) (.spT (.lf 14446352 17607484) (.lf 17121603 20851225))) (.lf 27698890 33832512)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p14 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14439205 17578230) (.lf 17113132 20820366)) (.spT (.lf 14439205 17561436) (.lf 17113132 20803572))) (.lf 27725940 33805933)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_81_p15 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14446228 17537371) (.lf 17121455 20781084)) (.spT (.lf 14446228 17520732) (.lf 17121455 20764445))) (.lf 27753043 33779345)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_81 :
    evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14635793 18399923) (.lf 17186986 21555346)) (.spT (.lf 14635793 18349538) (.lf 17186986 21538529))) (.lf 27309468 34360057)) (.spT (.spC (.spT (.lf 14628584 18318220) (.lf 17178520 21505640)) (.spT (.lf 14621416 18286114) (.lf 17170103 21471974))) (.lf 27336138 34322856))) (.spC (.spT (.spC (.spT (.lf 14587881 18257028) (.lf 17170103 21442887)) (.spT (.lf 14621416 18231778) (.lf 17170103 21417637))) (.lf 27336138 34268519)) (.spT (.spC (.spT (.lf 14580695 18170012) (.lf 17161646 21387820)) (.spT (.lf 14547176 18136328) (.lf 17161646 21354137))) (.lf 27349486 34228136)))) (.spC (.spC (.spT (.spC (.spT (.lf 14573534 18130755) (.lf 17153216 21346983)) (.spT (.lf 14540031 18088630) (.lf 17153216 21304858))) (.lf 27362905 34176749)) (.spT (.spC (.spT (.lf 14525637 18050403) (.lf 17136235 21263447)) (.spT (.lf 14539933 18030374) (.lf 17153101 21246581))) (.lf 27389627 34139475))) (.spC (.spT (.spC (.spT (.lf 14534590 18004500) (.lf 17146798 21219524)) (.spT (.lf 14534590 17987804) (.lf 17146798 21202828))) (.lf 27564083 34095892)) (.spT (.spC (.spT (.lf 14520458 17957716) (.lf 17130126 21169615)) (.spT (.lf 14520458 17932648) (.lf 17130126 21144546))) (.lf 27591014 34058564))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14520465 17902568) (.lf 17130134 21114468)) (.spT (.lf 14520465 17877487) (.lf 17130134 21089387))) (.lf 27604493 34018074)) (.spT (.spC (.spT (.lf 14520459 17852603) (.lf 17130126 21064502)) (.spT (.lf 14520459 17827498) (.lf 17130126 21039396))) (.lf 27631450 33980709))) (.spC (.spT (.spC (.spT (.lf 14486987 17775477) (.lf 17130110 21020830)) (.spT (.lf 14486987 17750372) (.lf 17130110 20995725))) (.lf 27631424 33937025)) (.spT (.spC (.spT (.lf 14479896 17718625) (.lf 17121725 20962389)) (.spT (.lf 14479896 17701872) (.lf 17121725 20945636))) (.lf 27658434 33899586)))) (.spC (.spC (.spT (.spC (.spT (.lf 14453458 17681200) (.lf 17130024 20926537)) (.spT (.lf 14472740 17650853) (.lf 17113263 20893014))) (.lf 27671841 33870005)) (.spT (.spC (.spT (.lf 14453430 17631061) (.lf 17129991 20876391)) (.spT (.lf 14446352 17607484) (.lf 17121603 20851225))) (.lf 27698890 33832512))) (.spC (.spT (.spC (.spT (.lf 14439205 17578230) (.lf 17113132 20820366)) (.spT (.lf 14439205 17561436) (.lf 17113132 20803572))) (.lf 27725940 33805933)) (.spT (.spC (.spT (.lf 14446228 17537371) (.lf 17121455 20781084)) (.spT (.lf 14446228 17520732) (.lf 17121455 20764445))) (.lf 27753043 33779345)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p0 c4_B12_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p2 c4_B12_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p4 c4_B12_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p6 c4_B12_sub_81_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p8 c4_B12_sub_81_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p10 c4_B12_sub_81_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p12 c4_B12_sub_81_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) c4_B12_sub_81_p14 c4_B12_sub_81_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15039988 19560057) (.lf 17421887 22690552)) (.spT (.lf 15025272 19511979) (.lf 17404840 22639411))) (.lf 27009004 35196329)) (.spT (.spC (.spT (.lf 14956614 19480950) (.lf 17404059 22608241)) (.spT (.lf 15009926 19441513) (.lf 17387063 22565751))) (.lf 27039225 35117324))) (.spC (.spT (.spC (.spT (.lf 14942008 19408051) (.lf 17387063 22532289)) (.spT (.lf 14927401 19368614) (.lf 17370067 22489798))) (.lf 27039225 35084773)) (.spT (.spC (.spT (.lf 14919315 19330654) (.lf 17360658 22450148)) (.spT (.lf 14919315 19296747) (.lf 17360658 22416240))) (.lf 27082626 35019671)))) (.spC (.spC (.spT (.spC (.spT (.lf 14904746 19257748) (.lf 17343704 22374195)) (.spT (.lf 14904746 19223840) (.lf 17343704 22340287))) (.lf 27082626 34943718)) (.spT (.spC (.spT (.lf 14888209 19186355) (.lf 17324462 22299344)) (.spT (.lf 14888209 19152617) (.lf 17324462 22265606))) (.lf 27082626 34878615))) (.spC (.spT (.spC (.spT (.lf 14873712 19056676) (.lf 17307593 22234241)) (.spT (.lf 14873712 19014503) (.lf 17307593 22192069))) (.lf 27169430 34856915)) (.spT (.spC (.spT (.lf 14859216 18977801) (.lf 17290724 22152270)) (.spT (.lf 14859216 18944063) (.lf 17290724 22118532))) (.lf 27169430 34791812))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14851967 18915262) (.lf 17282289 22088183)) (.spT (.lf 14844719 18874638) (.lf 17273855 22046010))) (.lf 27169430 34727725)) (.spT (.spC (.spT (.lf 14770027 18844822) (.lf 17265420 22014646)) (.spT (.lf 14762812 18812633) (.lf 17256986 21980908))) (.lf 27169430 34662622))) (.spC (.spT (.spC (.spT (.lf 14760415 18773276) (.lf 17254184 21941036)) (.spT (.lf 14753236 18749640) (.lf 17245792 21915860))) (.lf 27256226 34597529)) (.spT (.spC (.spT (.lf 14753261 18717445) (.lf 17245821 21883670)) (.spT (.lf 14738895 18686943) (.lf 17229028 21850085))) (.lf 27269542 34546346)))) (.spC (.spC (.spT (.spC (.spT (.lf 14738888 18655520) (.lf 17229020 21818661)) (.spT (.lf 14671587 18621936) (.lf 17229020 21785076))) (.lf 27269529 34481331)) (.spT (.spC (.spT (.lf 14724530 18592808) (.lf 17212236 21752867)) (.spT (.lf 14657295 18559206) (.lf 17212236 21719265))) (.lf 27282850 34430123))) (.spC (.spT (.spC (.spT (.lf 14657295 18524119) (.lf 17212236 21684178)) (.spT (.lf 14650138 18433246) (.lf 17203831 21658964))) (.lf 27296172 34378915)) (.spT (.spC (.spT (.lf 14635806 18404211) (.lf 17187002 21626774)) (.spT (.lf 14635806 18370577) (.lf 17187002 21593140))) (.lf 27309494 34327707)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14635793 18399923) (.lf 17186986 21555346)) (.spT (.lf 14635793 18349538) (.lf 17186986 21538529))) (.lf 27309468 34360057)) (.spT (.spC (.spT (.lf 14628584 18318220) (.lf 17178520 21505640)) (.spT (.lf 14621416 18286114) (.lf 17170103 21471974))) (.lf 27336138 34322856))) (.spC (.spT (.spC (.spT (.lf 14587881 18257028) (.lf 17170103 21442887)) (.spT (.lf 14621416 18231778) (.lf 17170103 21417637))) (.lf 27336138 34268519)) (.spT (.spC (.spT (.lf 14580695 18170012) (.lf 17161646 21387820)) (.spT (.lf 14547176 18136328) (.lf 17161646 21354137))) (.lf 27349486 34228136)))) (.spC (.spC (.spT (.spC (.spT (.lf 14573534 18130755) (.lf 17153216 21346983)) (.spT (.lf 14540031 18088630) (.lf 17153216 21304858))) (.lf 27362905 34176749)) (.spT (.spC (.spT (.lf 14525637 18050403) (.lf 17136235 21263447)) (.spT (.lf 14539933 18030374) (.lf 17153101 21246581))) (.lf 27389627 34139475))) (.spC (.spT (.spC (.spT (.lf 14534590 18004500) (.lf 17146798 21219524)) (.spT (.lf 14534590 17987804) (.lf 17146798 21202828))) (.lf 27564083 34095892)) (.spT (.spC (.spT (.lf 14520458 17957716) (.lf 17130126 21169615)) (.spT (.lf 14520458 17932648) (.lf 17130126 21144546))) (.lf 27591014 34058564))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14520465 17902568) (.lf 17130134 21114468)) (.spT (.lf 14520465 17877487) (.lf 17130134 21089387))) (.lf 27604493 34018074)) (.spT (.spC (.spT (.lf 14520459 17852603) (.lf 17130126 21064502)) (.spT (.lf 14520459 17827498) (.lf 17130126 21039396))) (.lf 27631450 33980709))) (.spC (.spT (.spC (.spT (.lf 14486987 17775477) (.lf 17130110 21020830)) (.spT (.lf 14486987 17750372) (.lf 17130110 20995725))) (.lf 27631424 33937025)) (.spT (.spC (.spT (.lf 14479896 17718625) (.lf 17121725 20962389)) (.spT (.lf 14479896 17701872) (.lf 17121725 20945636))) (.lf 27658434 33899586)))) (.spC (.spC (.spT (.spC (.spT (.lf 14453458 17681200) (.lf 17130024 20926537)) (.spT (.lf 14472740 17650853) (.lf 17113263 20893014))) (.lf 27671841 33870005)) (.spT (.spC (.spT (.lf 14453430 17631061) (.lf 17129991 20876391)) (.spT (.lf 14446352 17607484) (.lf 17121603 20851225))) (.lf 27698890 33832512))) (.spC (.spT (.spC (.spT (.lf 14439205 17578230) (.lf 17113132 20820366)) (.spT (.lf 14439205 17561436) (.lf 17113132 20803572))) (.lf 27725940 33805933)) (.spT (.spC (.spT (.lf 14446228 17537371) (.lf 17121455 20781084)) (.spT (.lf 14446228 17520732) (.lf 17121455 20764445))) (.lf 27753043 33779345)))))) = true) :=
  ⟨c4_B12_sub_80, c4_B12_sub_81⟩
