-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P02_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:36.415689+00:00
-- url     : https://prove2.me/submissions/dd59b260-d8f3-4c72-a5ec-a522b01ab4e3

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
import Definitions.hex_f0.hex_c6.Def_YuHalf_Cert_Data_C4_B9_Base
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

private theorem c4_B9_sub_81_p0 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15641281 19719890) (.lf 18118408 22833991)) (.spT (.lf 15625977 19616774) (.lf 18100679 22798534))) (.lf 28088815 35443017)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p1 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15546085 19571633) (.lf 18089990 22751514)) (.spT (.lf 15538509 19537920) (.lf 18081174 22716251))) (.lf 28165373 35372191)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p2 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15530940 19498273) (.lf 18072367 22675056)) (.spT (.lf 15523364 19464560) (.lf 18063551 22639793))) (.lf 28165387 35304555)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p3 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15515788 19427969) (.lf 18054735 22601652)) (.spT (.lf 15500643 19395820) (.lf 18037112 22566407))) (.lf 28151641 35233799)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p4 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15493041 19364652) (.lf 18028266 22533684)) (.spT (.lf 15493041 19329407) (.lf 18028266 22498438))) (.lf 28151587 35165806)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p5 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15477908 19294353) (.lf 18010656 22460288)) (.spT (.lf 15470339 19251865) (.lf 18001849 22416253))) (.lf 28137841 35095050)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p6 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15455209 19216293) (.lf 17984243 22377586)) (.spT (.lf 15384958 19189872) (.lf 17984243 22351164))) (.lf 28137855 35038775)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p7 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15440072 19160558) (.lf 17966629 22318754)) (.spT (.lf 15369890 19125329) (.lf 17966629 22283525))) (.lf 28137855 34971136)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p8 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15354865 19028714) (.lf 17949066 22253936)) (.spT (.lf 15339796 18996650) (.lf 17931452 22218708))) (.lf 28137935 34915162)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p9 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15338064 18956000) (.lf 17929426 22177694)) (.spT (.lf 15268027 18929710) (.lf 17929426 22151404))) (.lf 28137935 34858823)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p10 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15258127 18901442) (.lf 17917800 22121047)) (.spT (.lf 15250702 18868132) (.lf 17909081 22086170))) (.lf 28228121 34892538)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p11 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15250702 18843676) (.lf 17909081 22061714)) (.spT (.lf 15235852 18794494) (.lf 17891643 22009399))) (.lf 28318306 34926385)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p12 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15235859 18773149) (.lf 17891652 21988055)) (.spT (.lf 15221010 18741406) (.lf 17874213 21953178))) (.lf 28318320 34870171)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p13 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15213585 18718363) (.lf 17865494 21928569)) (.spT (.lf 15213585 18692193) (.lf 17865494 21902399))) (.lf 28332147 34816975)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p14 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15213588 18655783) (.lf 17865498 21865989)) (.spT (.lf 15198731 18632748) (.lf 17848052 21839819))) (.lf 28332154 34771845)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_81_p15 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15198731 18602524) (.lf 17848052 21809596)) (.spT (.lf 15198731 18567631) (.lf 17848052 21774702))) (.lf 28332154 34715452)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_81 :
    evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15641281 19719890) (.lf 18118408 22833991)) (.spT (.lf 15625977 19616774) (.lf 18100679 22798534))) (.lf 28088815 35443017)) (.spT (.spC (.spT (.lf 15546085 19571633) (.lf 18089990 22751514)) (.spT (.lf 15538509 19537920) (.lf 18081174 22716251))) (.lf 28165373 35372191))) (.spC (.spT (.spC (.spT (.lf 15530940 19498273) (.lf 18072367 22675056)) (.spT (.lf 15523364 19464560) (.lf 18063551 22639793))) (.lf 28165387 35304555)) (.spT (.spC (.spT (.lf 15515788 19427969) (.lf 18054735 22601652)) (.spT (.lf 15500643 19395820) (.lf 18037112 22566407))) (.lf 28151641 35233799)))) (.spC (.spC (.spT (.spC (.spT (.lf 15493041 19364652) (.lf 18028266 22533684)) (.spT (.lf 15493041 19329407) (.lf 18028266 22498438))) (.lf 28151587 35165806)) (.spT (.spC (.spT (.lf 15477908 19294353) (.lf 18010656 22460288)) (.spT (.lf 15470339 19251865) (.lf 18001849 22416253))) (.lf 28137841 35095050))) (.spC (.spT (.spC (.spT (.lf 15455209 19216293) (.lf 17984243 22377586)) (.spT (.lf 15384958 19189872) (.lf 17984243 22351164))) (.lf 28137855 35038775)) (.spT (.spC (.spT (.lf 15440072 19160558) (.lf 17966629 22318754)) (.spT (.lf 15369890 19125329) (.lf 17966629 22283525))) (.lf 28137855 34971136))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15354865 19028714) (.lf 17949066 22253936)) (.spT (.lf 15339796 18996650) (.lf 17931452 22218708))) (.lf 28137935 34915162)) (.spT (.spC (.spT (.lf 15338064 18956000) (.lf 17929426 22177694)) (.spT (.lf 15268027 18929710) (.lf 17929426 22151404))) (.lf 28137935 34858823))) (.spC (.spT (.spC (.spT (.lf 15258127 18901442) (.lf 17917800 22121047)) (.spT (.lf 15250702 18868132) (.lf 17909081 22086170))) (.lf 28228121 34892538)) (.spT (.spC (.spT (.lf 15250702 18843676) (.lf 17909081 22061714)) (.spT (.lf 15235852 18794494) (.lf 17891643 22009399))) (.lf 28318306 34926385)))) (.spC (.spC (.spT (.spC (.spT (.lf 15235859 18773149) (.lf 17891652 21988055)) (.spT (.lf 15221010 18741406) (.lf 17874213 21953178))) (.lf 28318320 34870171)) (.spT (.spC (.spT (.lf 15213585 18718363) (.lf 17865494 21928569)) (.spT (.lf 15213585 18692193) (.lf 17865494 21902399))) (.lf 28332147 34816975))) (.spC (.spT (.spC (.spT (.lf 15213588 18655783) (.lf 17865498 21865989)) (.spT (.lf 15198731 18632748) (.lf 17848052 21839819))) (.lf 28332154 34771845)) (.spT (.spC (.spT (.lf 15198731 18602524) (.lf 17848052 21809596)) (.spT (.lf 15198731 18567631) (.lf 17848052 21774702))) (.lf 28332154 34715452)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p0 c4_B9_sub_81_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p2 c4_B9_sub_81_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p4 c4_B9_sub_81_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p6 c4_B9_sub_81_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p8 c4_B9_sub_81_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p10 c4_B9_sub_81_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p12 c4_B9_sub_81_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) c4_B9_sub_81_p14 c4_B9_sub_81_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15641281 19719890) (.lf 18118408 22833991)) (.spT (.lf 15625977 19616774) (.lf 18100679 22798534))) (.lf 28088815 35443017)) (.spT (.spC (.spT (.lf 15546085 19571633) (.lf 18089990 22751514)) (.spT (.lf 15538509 19537920) (.lf 18081174 22716251))) (.lf 28165373 35372191))) (.spC (.spT (.spC (.spT (.lf 15530940 19498273) (.lf 18072367 22675056)) (.spT (.lf 15523364 19464560) (.lf 18063551 22639793))) (.lf 28165387 35304555)) (.spT (.spC (.spT (.lf 15515788 19427969) (.lf 18054735 22601652)) (.spT (.lf 15500643 19395820) (.lf 18037112 22566407))) (.lf 28151641 35233799)))) (.spC (.spC (.spT (.spC (.spT (.lf 15493041 19364652) (.lf 18028266 22533684)) (.spT (.lf 15493041 19329407) (.lf 18028266 22498438))) (.lf 28151587 35165806)) (.spT (.spC (.spT (.lf 15477908 19294353) (.lf 18010656 22460288)) (.spT (.lf 15470339 19251865) (.lf 18001849 22416253))) (.lf 28137841 35095050))) (.spC (.spT (.spC (.spT (.lf 15455209 19216293) (.lf 17984243 22377586)) (.spT (.lf 15384958 19189872) (.lf 17984243 22351164))) (.lf 28137855 35038775)) (.spT (.spC (.spT (.lf 15440072 19160558) (.lf 17966629 22318754)) (.spT (.lf 15369890 19125329) (.lf 17966629 22283525))) (.lf 28137855 34971136))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15354865 19028714) (.lf 17949066 22253936)) (.spT (.lf 15339796 18996650) (.lf 17931452 22218708))) (.lf 28137935 34915162)) (.spT (.spC (.spT (.lf 15338064 18956000) (.lf 17929426 22177694)) (.spT (.lf 15268027 18929710) (.lf 17929426 22151404))) (.lf 28137935 34858823))) (.spC (.spT (.spC (.spT (.lf 15258127 18901442) (.lf 17917800 22121047)) (.spT (.lf 15250702 18868132) (.lf 17909081 22086170))) (.lf 28228121 34892538)) (.spT (.spC (.spT (.lf 15250702 18843676) (.lf 17909081 22061714)) (.spT (.lf 15235852 18794494) (.lf 17891643 22009399))) (.lf 28318306 34926385)))) (.spC (.spC (.spT (.spC (.spT (.lf 15235859 18773149) (.lf 17891652 21988055)) (.spT (.lf 15221010 18741406) (.lf 17874213 21953178))) (.lf 28318320 34870171)) (.spT (.spC (.spT (.lf 15213585 18718363) (.lf 17865494 21928569)) (.spT (.lf 15213585 18692193) (.lf 17865494 21902399))) (.lf 28332147 34816975))) (.spC (.spT (.spC (.spT (.lf 15213588 18655783) (.lf 17865498 21865989)) (.spT (.lf 15198731 18632748) (.lf 17848052 21839819))) (.lf 28332154 34771845)) (.spT (.spC (.spT (.lf 15198731 18602524) (.lf 17848052 21809596)) (.spT (.lf 15198731 18567631) (.lf 17848052 21774702))) (.lf 28332154 34715452)))))) = true) :=
  c4_B9_sub_81
