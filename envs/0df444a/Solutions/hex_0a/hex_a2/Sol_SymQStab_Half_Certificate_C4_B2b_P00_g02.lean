-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:53.962862+00:00
-- url     : https://prove2.me/submissions/411c7f68-7342-47d5-82ed-12e534f72a88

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

private theorem c4_B2b_sub_8_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 50260799 64172551) (.lf 50260799 64172551)) (.lf 57698496 73864095)) (.lf 57586023 73639150)) (.spC (.lf 56915118 72632792) (.lf 56915118 72632792))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_8_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 56362519 71858721) (.lf 56362519 71858721)) (.spC (.lf 55923900 71145965) (.lf 55923900 71145965))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_8_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 55600372 70550355) (.spT (.lf 54319807 54319807) (.lf 55437480 70387463))) (.spC (.spT (.lf 54095981 54095981) (.lf 55275698 70117192)) (.spT (.lf 53885973 53885973) (.lf 55140879 69847554)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_8_p3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53688761 53688761) (.lf 54979564 69605739)) (.spT (.lf 53503419 53503419) (.lf 54845532 69391289))) (.spC (.spT (.lf 53329106 53329106) (.lf 54712023 69177701)) (.spT (.lf 53165058 53165058) (.lf 54631918 68990788)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_8_p4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 53010578 53010578) (.lf 54488025 68797307)) (.spT (.lf 52865029 52865029) (.lf 54381707 68611251))) (.spC (.spT (.lf 52727829 52727829) (.lf 54275700 68425660)) (.spT (.lf 52598442 52598442) (.lf 54222696 68266649)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_8_p5 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52476378 52476378) (.lf 54116585 68107431)) (.spT (.lf 52361185 52361185) (.lf 54063789 68001838))) (.spC (.spT (.lf 52252446 52252446) (.lf 53958298 67843602)) (.spT (.lf 52149777 52149777) (.lf 53905605 67738215)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_8_p6 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 52052823 52052823) (.lf 53853883 67633900)) (.spT (.lf 51961254 51961254) (.lf 53801343 67502549))) (.spC (.spT (.lf 51874766 51874766) (.lf 53748803 67397545)) (.spT (.lf 51793075 51793075) (.lf 53696365 67292669)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_8_p7 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 51715918 51715918) (.lf 53643888 67187627)) (.spT (.lf 51643050 51643050) (.lf 53617708 67109085))) (.spC (.spT (.lf 51574242 51574242) (.lf 53565372 67030582)) (.spT (.lf 51509282 51509282) (.lf 53539218 66952117)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_8 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 50260799 64172551) (.lf 50260799 64172551)) (.lf 57698496 73864095)) (.lf 57586023 73639150)) (.spC (.lf 56915118 72632792) (.lf 56915118 72632792))) (.spC (.spC (.lf 56362519 71858721) (.lf 56362519 71858721)) (.spC (.lf 55923900 71145965) (.lf 55923900 71145965)))) (.spC (.spC (.spC (.lf 55600372 70550355) (.spT (.lf 54319807 54319807) (.lf 55437480 70387463))) (.spC (.spT (.lf 54095981 54095981) (.lf 55275698 70117192)) (.spT (.lf 53885973 53885973) (.lf 55140879 69847554)))) (.spC (.spC (.spT (.lf 53688761 53688761) (.lf 54979564 69605739)) (.spT (.lf 53503419 53503419) (.lf 54845532 69391289))) (.spC (.spT (.lf 53329106 53329106) (.lf 54712023 69177701)) (.spT (.lf 53165058 53165058) (.lf 54631918 68990788)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53010578 53010578) (.lf 54488025 68797307)) (.spT (.lf 52865029 52865029) (.lf 54381707 68611251))) (.spC (.spT (.lf 52727829 52727829) (.lf 54275700 68425660)) (.spT (.lf 52598442 52598442) (.lf 54222696 68266649)))) (.spC (.spC (.spT (.lf 52476378 52476378) (.lf 54116585 68107431)) (.spT (.lf 52361185 52361185) (.lf 54063789 68001838))) (.spC (.spT (.lf 52252446 52252446) (.lf 53958298 67843602)) (.spT (.lf 52149777 52149777) (.lf 53905605 67738215))))) (.spC (.spC (.spC (.spT (.lf 52052823 52052823) (.lf 53853883 67633900)) (.spT (.lf 51961254 51961254) (.lf 53801343 67502549))) (.spC (.spT (.lf 51874766 51874766) (.lf 53748803 67397545)) (.spT (.lf 51793075 51793075) (.lf 53696365 67292669)))) (.spC (.spC (.spT (.lf 51715918 51715918) (.lf 53643888 67187627)) (.spT (.lf 51643050 51643050) (.lf 53617708 67109085))) (.spC (.spT (.lf 51574242 51574242) (.lf 53565372 67030582)) (.spT (.lf 51509282 51509282) (.lf 53539218 66952117))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B2b_sub_8_p0 c4_B2b_sub_8_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) c4_B2b_sub_8_p2 c4_B2b_sub_8_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B2b_sub_8_p4 c4_B2b_sub_8_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) c4_B2b_sub_8_p6 c4_B2b_sub_8_p7)))

private theorem c4_B2b_sub_9_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 87144784 112656037) (.lf 87144784 112656037)) (.lf 101867876 132154186)) (.spT (.lf 98911542 98911542) (.lf 101272157 131161321))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_9_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 98287811 98287811) (.lf 100977768 130374259)) (.spT (.lf 97762216 97762216) (.lf 100584093 129685327))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_9_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 97318595 97318595) (.lf 100291319 129099300)) (.spT (.lf 96944054 96944054) (.lf 100095629 128610074))) (.spC (.spT (.lf 96628184 96628184) (.lf 99900225 128170105)) (.spT (.lf 96362494 96362494) (.lf 99802666 127828649)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_9_p3 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 96139996 96139996) (.lf 99660354 127496313)) (.spT (.lf 95954891 95954891) (.lf 99660354 127253001))) (.spC (.spT (.lf 95802324 95802324) (.lf 99611715 127009856)) (.spT (.lf 95678208 95678208) (.lf 99563076 126815302)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_9_p4 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 95579077 95579077) (.lf 99563076 126670051)) (.spT (.lf 95501975 95501975) (.lf 99611715 126524135))) (.spC (.spT (.lf 95444367 95444367) (.lf 99660354 126475544)) (.spT (.lf 95404068 95404068) (.lf 99709016 126378220)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_9 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 87144784 112656037) (.lf 87144784 112656037)) (.lf 101867876 132154186)) (.spT (.lf 98911542 98911542) (.lf 101272157 131161321))) (.spC (.spT (.lf 98287811 98287811) (.lf 100977768 130374259)) (.spT (.lf 97762216 97762216) (.lf 100584093 129685327)))) (.spC (.spC (.spT (.lf 97318595 97318595) (.lf 100291319 129099300)) (.spT (.lf 96944054 96944054) (.lf 100095629 128610074))) (.spC (.spT (.lf 96628184 96628184) (.lf 99900225 128170105)) (.spT (.lf 96362494 96362494) (.lf 99802666 127828649))))) (.spC (.spC (.spC (.spT (.lf 96139996 96139996) (.lf 99660354 127496313)) (.spT (.lf 95954891 95954891) (.lf 99660354 127253001))) (.spC (.spT (.lf 95802324 95802324) (.lf 99611715 127009856)) (.spT (.lf 95678208 95678208) (.lf 99563076 126815302)))) (.spC (.spC (.spT (.lf 95579077 95579077) (.lf 99563076 126670051)) (.spT (.lf 95501975 95501975) (.lf 99611715 126524135))) (.spC (.spT (.lf 95444367 95444367) (.lf 99660354 126475544)) (.spT (.lf 95404068 95404068) (.lf 99709016 126378220)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B2b_sub_9_p0 c4_B2b_sub_9_p1) c4_B2b_sub_9_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) c4_B2b_sub_9_p3 c4_B2b_sub_9_p4))

private theorem c4_B2b_sub_10_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 160161687 211027680) (.lf 160161687 211027680)) (.lf 188946506 251621656)) (.spT (.lf 183582510 183582510) (.lf 188394031 249964230))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_10_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 182957975 182957975) (.lf 188302131 248860717)) (.spT (.lf 182638736 182638736) (.lf 188394031 248125521))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_10_p2 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 182538438 182538438) (.lf 188760730 247756305)) (.spT (.lf 182598750 182598750) (.lf 189129764 247571788))) (.spC (.spT (.lf 182779032 182779032) (.lf 189683811 247663866)) (.spT (.lf 183050232 183050232) (.lf 190240341 247756621)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_10 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 160161687 211027680) (.lf 160161687 211027680)) (.lf 188946506 251621656)) (.spT (.lf 183582510 183582510) (.lf 188394031 249964230))) (.spC (.spT (.lf 182957975 182957975) (.lf 188302131 248860717)) (.spT (.lf 182638736 182638736) (.lf 188394031 248125521)))) (.spC (.spC (.spT (.lf 182538438 182538438) (.lf 188760730 247756305)) (.spT (.lf 182598750 182598750) (.lf 189129764 247571788))) (.spC (.spT (.lf 182779032 182779032) (.lf 189683811 247663866)) (.spT (.lf 183050232 183050232) (.lf 190240341 247756621))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) c4_B2b_sub_10_p0 c4_B2b_sub_10_p1) c4_B2b_sub_10_p2)

private theorem c4_B2b_sub_11_p0 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 301760834 417317045) (.lf 301760834 417317045)) (.lf 357642470 502536540)) (.spT (.lf 302941894 414533899) (.lf 359042245 500086934))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_11_p1 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 305164213 414071474) (.lf 361676104 500252108)) (.spT (.lf 307707248 415129341) (.lf 364690072 501315862))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_11 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 301760834 417317045) (.lf 301760834 417317045)) (.lf 357642470 502536540)) (.spT (.lf 302941894 414533899) (.lf 359042245 500086934))) (.spC (.spT (.lf 305164213 414071474) (.lf 361676104 500252108)) (.spT (.lf 307707248 415129341) (.lf 364690072 501315862)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B2b_sub_11_p0 c4_B2b_sub_11_p1)

theorem c4_B2b_sub_12 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 574542932 862890176) (.lf 574542932 862890176)) (.lf 677801800 1056169595)) (.spT (.lf 583949310 863972718) (.lf 690489716 1058172950))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_13 :
    evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1073840833 1913211269) (.lf 1073840833 1913211269)) (.lf 1261024097 2386095306)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2b_sub_15_p0 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 16984096 21035116) (.lf 20853375 25841167)) (.spT (.lf 16827994 20763799) (.lf 20711377 25618028))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p1 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 16600484 20514831) (.lf 20530067 25406761)) (.spT (.spC (.lf 16471297 20343206) (.lf 16471297 20343206)) (.lf 20370300 25197067))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p2 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 16279950 20099062) (.lf 16279950 20099062)) (.lf 20231394 24998853)) (.spT (.spC (.lf 16153381 19920882) (.lf 16153381 19920882)) (.lf 20074104 24782580))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p3 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15965610 19700572) (.lf 15965610 19700572)) (.lf 19937543 24607076)) (.spT (.spC (.lf 15841364 19544810) (.spT (.lf 15476245 15476245) (.lf 15810424 19482929))) (.lf 19782387 24413131))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p4 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15392717 15392717) (.lf 15734985 19387495)) (.spT (.lf 15310354 15310354) (.lf 15673520 19295298))) (.lf 19649542 24223125)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p5 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩ ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15229132 15229132) (.lf 15597168 19202534)) (.spT (.lf 15149029 15149029) (.lf 15536420 19126599))) (.lf 19515742 24051096)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p6 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩ ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15070020 15070020) (.lf 15460645 19034032)) (.spT (.lf 14992083 14992083) (.lf 15400311 18943531))) (.lf 19382665 23879995)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p7 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14915197 14915197) (.lf 15325304 18852262)) (.spT (.lf 14839341 14839341) (.lf 15250401 18762378))) (.lf 19250554 23710137)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p8 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14764493 14764493) (.lf 15204298 18699959)) (.spT (.lf 14690634 14690634) (.lf 15130562 18611476))) (.lf 19137987 23560236)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p9 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14617743 14617743) (.lf 15078761 18533699)) (.spT (.lf 14545804 14545804) (.lf 15005492 18445776))) (.lf 19016861 23392522)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p10 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14474795 14474795) (.lf 14954397 18372818)) (.spT (.lf 14404700 14404700) (.lf 14881591 18285451))) (.lf 18896746 23244635)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_15_p11 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14335501 14335501) (.lf 14838162 18210768)) (.spT (.lf 14267181 14267181) (.lf 14780257 18138386))) (.lf 18786453 23097579)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_15 :
    evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16984096 21035116) (.lf 20853375 25841167)) (.spT (.lf 16827994 20763799) (.lf 20711377 25618028))) (.spC (.spT (.lf 16600484 20514831) (.lf 20530067 25406761)) (.spT (.spC (.lf 16471297 20343206) (.lf 16471297 20343206)) (.lf 20370300 25197067)))) (.spC (.spC (.spT (.spC (.lf 16279950 20099062) (.lf 16279950 20099062)) (.lf 20231394 24998853)) (.spT (.spC (.lf 16153381 19920882) (.lf 16153381 19920882)) (.lf 20074104 24782580))) (.spC (.spT (.spC (.lf 15965610 19700572) (.lf 15965610 19700572)) (.lf 19937543 24607076)) (.spT (.spC (.lf 15841364 19544810) (.spT (.lf 15476245 15476245) (.lf 15810424 19482929))) (.lf 19782387 24413131))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15392717 15392717) (.lf 15734985 19387495)) (.spT (.lf 15310354 15310354) (.lf 15673520 19295298))) (.lf 19649542 24223125)) (.spT (.spC (.spT (.lf 15229132 15229132) (.lf 15597168 19202534)) (.spT (.lf 15149029 15149029) (.lf 15536420 19126599))) (.lf 19515742 24051096))) (.spC (.spT (.spC (.spT (.lf 15070020 15070020) (.lf 15460645 19034032)) (.spT (.lf 14992083 14992083) (.lf 15400311 18943531))) (.lf 19382665 23879995)) (.spT (.spC (.spT (.lf 14915197 14915197) (.lf 15325304 18852262)) (.spT (.lf 14839341 14839341) (.lf 15250401 18762378))) (.lf 19250554 23710137)))) (.spC (.spC (.spT (.spC (.spT (.lf 14764493 14764493) (.lf 15204298 18699959)) (.spT (.lf 14690634 14690634) (.lf 15130562 18611476))) (.lf 19137987 23560236)) (.spT (.spC (.spT (.lf 14617743 14617743) (.lf 15078761 18533699)) (.spT (.lf 14545804 14545804) (.lf 15005492 18445776))) (.lf 19016861 23392522))) (.spC (.spT (.spC (.spT (.lf 14474795 14474795) (.lf 14954397 18372818)) (.spT (.lf 14404700 14404700) (.lf 14881591 18285451))) (.lf 18896746 23244635)) (.spT (.spC (.spT (.lf 14335501 14335501) (.lf 14838162 18210768)) (.spT (.lf 14267181 14267181) (.lf 14780257 18138386))) (.lf 18786453 23097579)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208304728935111968668279373824, 0, true⟩) (by decide +kernel) c4_B2b_sub_15_p0 c4_B2b_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208343414561339636801869971456, 0, true⟩) (by decide +kernel) c4_B2b_sub_15_p2 c4_B2b_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208382100187567304935460569088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208372428781010387902062919680, 0, true⟩) (by decide +kernel) c4_B2b_sub_15_p4 c4_B2b_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208391771594124221968858218496, 0, true⟩) (by decide +kernel) c4_B2b_sub_15_p6 c4_B2b_sub_15_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208411114407238056035653517312, 0, true⟩) (by decide +kernel) c4_B2b_sub_15_p8 c4_B2b_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208430457220351890102448816128, 0, true⟩) (by decide +kernel) c4_B2b_sub_15_p10 c4_B2b_sub_15_p11))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.lf 50260799 64172551) (.lf 50260799 64172551)) (.lf 57698496 73864095)) (.lf 57586023 73639150)) (.spC (.lf 56915118 72632792) (.lf 56915118 72632792))) (.spC (.spC (.lf 56362519 71858721) (.lf 56362519 71858721)) (.spC (.lf 55923900 71145965) (.lf 55923900 71145965)))) (.spC (.spC (.spC (.lf 55600372 70550355) (.spT (.lf 54319807 54319807) (.lf 55437480 70387463))) (.spC (.spT (.lf 54095981 54095981) (.lf 55275698 70117192)) (.spT (.lf 53885973 53885973) (.lf 55140879 69847554)))) (.spC (.spC (.spT (.lf 53688761 53688761) (.lf 54979564 69605739)) (.spT (.lf 53503419 53503419) (.lf 54845532 69391289))) (.spC (.spT (.lf 53329106 53329106) (.lf 54712023 69177701)) (.spT (.lf 53165058 53165058) (.lf 54631918 68990788)))))) (.spC (.spC (.spC (.spC (.spT (.lf 53010578 53010578) (.lf 54488025 68797307)) (.spT (.lf 52865029 52865029) (.lf 54381707 68611251))) (.spC (.spT (.lf 52727829 52727829) (.lf 54275700 68425660)) (.spT (.lf 52598442 52598442) (.lf 54222696 68266649)))) (.spC (.spC (.spT (.lf 52476378 52476378) (.lf 54116585 68107431)) (.spT (.lf 52361185 52361185) (.lf 54063789 68001838))) (.spC (.spT (.lf 52252446 52252446) (.lf 53958298 67843602)) (.spT (.lf 52149777 52149777) (.lf 53905605 67738215))))) (.spC (.spC (.spC (.spT (.lf 52052823 52052823) (.lf 53853883 67633900)) (.spT (.lf 51961254 51961254) (.lf 53801343 67502549))) (.spC (.spT (.lf 51874766 51874766) (.lf 53748803 67397545)) (.spT (.lf 51793075 51793075) (.lf 53696365 67292669)))) (.spC (.spC (.spT (.lf 51715918 51715918) (.lf 53643888 67187627)) (.spT (.lf 51643050 51643050) (.lf 53617708 67109085))) (.spC (.spT (.lf 51574242 51574242) (.lf 53565372 67030582)) (.spT (.lf 51509282 51509282) (.lf 53539218 66952117))))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 87144784 112656037) (.lf 87144784 112656037)) (.lf 101867876 132154186)) (.spT (.lf 98911542 98911542) (.lf 101272157 131161321))) (.spC (.spT (.lf 98287811 98287811) (.lf 100977768 130374259)) (.spT (.lf 97762216 97762216) (.lf 100584093 129685327)))) (.spC (.spC (.spT (.lf 97318595 97318595) (.lf 100291319 129099300)) (.spT (.lf 96944054 96944054) (.lf 100095629 128610074))) (.spC (.spT (.lf 96628184 96628184) (.lf 99900225 128170105)) (.spT (.lf 96362494 96362494) (.lf 99802666 127828649))))) (.spC (.spC (.spC (.spT (.lf 96139996 96139996) (.lf 99660354 127496313)) (.spT (.lf 95954891 95954891) (.lf 99660354 127253001))) (.spC (.spT (.lf 95802324 95802324) (.lf 99611715 127009856)) (.spT (.lf 95678208 95678208) (.lf 99563076 126815302)))) (.spC (.spC (.spT (.lf 95579077 95579077) (.lf 99563076 126670051)) (.spT (.lf 95501975 95501975) (.lf 99611715 126524135))) (.spC (.spT (.lf 95444367 95444367) (.lf 99660354 126475544)) (.spT (.lf 95404068 95404068) (.lf 99709016 126378220)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 160161687 211027680) (.lf 160161687 211027680)) (.lf 188946506 251621656)) (.spT (.lf 183582510 183582510) (.lf 188394031 249964230))) (.spC (.spT (.lf 182957975 182957975) (.lf 188302131 248860717)) (.spT (.lf 182638736 182638736) (.lf 188394031 248125521)))) (.spC (.spC (.spT (.lf 182538438 182538438) (.lf 188760730 247756305)) (.spT (.lf 182598750 182598750) (.lf 189129764 247571788))) (.spC (.spT (.lf 182779032 182779032) (.lf 189683811 247663866)) (.spT (.lf 183050232 183050232) (.lf 190240341 247756621))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 301760834 417317045) (.lf 301760834 417317045)) (.lf 357642470 502536540)) (.spT (.lf 302941894 414533899) (.lf 359042245 500086934))) (.spC (.spT (.lf 305164213 414071474) (.lf 361676104 500252108)) (.spT (.lf 307707248 415129341) (.lf 364690072 501315862)))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 574542932 862890176) (.lf 574542932 862890176)) (.lf 677801800 1056169595)) (.spT (.lf 583949310 863972718) (.lf 690489716 1058172950))) = true) ∧
    (evalC4Tree fn4_B2b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1073840833 1913211269) (.lf 1073840833 1913211269)) (.lf 1261024097 2386095306)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16984096 21035116) (.lf 20853375 25841167)) (.spT (.lf 16827994 20763799) (.lf 20711377 25618028))) (.spC (.spT (.lf 16600484 20514831) (.lf 20530067 25406761)) (.spT (.spC (.lf 16471297 20343206) (.lf 16471297 20343206)) (.lf 20370300 25197067)))) (.spC (.spC (.spT (.spC (.lf 16279950 20099062) (.lf 16279950 20099062)) (.lf 20231394 24998853)) (.spT (.spC (.lf 16153381 19920882) (.lf 16153381 19920882)) (.lf 20074104 24782580))) (.spC (.spT (.spC (.lf 15965610 19700572) (.lf 15965610 19700572)) (.lf 19937543 24607076)) (.spT (.spC (.lf 15841364 19544810) (.spT (.lf 15476245 15476245) (.lf 15810424 19482929))) (.lf 19782387 24413131))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15392717 15392717) (.lf 15734985 19387495)) (.spT (.lf 15310354 15310354) (.lf 15673520 19295298))) (.lf 19649542 24223125)) (.spT (.spC (.spT (.lf 15229132 15229132) (.lf 15597168 19202534)) (.spT (.lf 15149029 15149029) (.lf 15536420 19126599))) (.lf 19515742 24051096))) (.spC (.spT (.spC (.spT (.lf 15070020 15070020) (.lf 15460645 19034032)) (.spT (.lf 14992083 14992083) (.lf 15400311 18943531))) (.lf 19382665 23879995)) (.spT (.spC (.spT (.lf 14915197 14915197) (.lf 15325304 18852262)) (.spT (.lf 14839341 14839341) (.lf 15250401 18762378))) (.lf 19250554 23710137)))) (.spC (.spC (.spT (.spC (.spT (.lf 14764493 14764493) (.lf 15204298 18699959)) (.spT (.lf 14690634 14690634) (.lf 15130562 18611476))) (.lf 19137987 23560236)) (.spT (.spC (.spT (.lf 14617743 14617743) (.lf 15078761 18533699)) (.spT (.lf 14545804 14545804) (.lf 15005492 18445776))) (.lf 19016861 23392522))) (.spC (.spT (.spC (.spT (.lf 14474795 14474795) (.lf 14954397 18372818)) (.spT (.lf 14404700 14404700) (.lf 14881591 18285451))) (.lf 18896746 23244635)) (.spT (.spC (.spT (.lf 14335501 14335501) (.lf 14838162 18210768)) (.spT (.lf 14267181 14267181) (.lf 14780257 18138386))) (.lf 18786453 23097579)))))) = true) :=
  ⟨c4_B2b_sub_8, c4_B2b_sub_9, c4_B2b_sub_10, c4_B2b_sub_11, c4_B2b_sub_12, c4_B2b_sub_13, c4_B2b_bot_s0_2, c4_B2b_sub_15⟩
