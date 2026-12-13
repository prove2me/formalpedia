-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:23:27.502463+00:00
-- url     : https://prove2.me/submissions/318c6a75-5007-4d35-bdb1-75adb22e9142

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

private theorem c4_B11_sub_25_p0 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 10507751 21556863) (.lf 13937743 28525734)) (.spT (.lf 10477027 21400693) (.lf 13896989 28403473))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p1 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 10441331 21296094) (.lf 13849641 28275015)) (.spT (.spC (.lf 10351780 21124192) (.lf 10351780 21124192)) (.lf 13802373 28133209))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p2 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 10326447 21033274) (.lf 10326447 20997978)) (.lf 13768596 28025139)) (.spT (.spC (.spT (.lf 8615425 17472239) (.lf 10306303 20934513)) (.spT (.lf 8594401 17415299) (.lf 10281153 20869124))) (.lf 13735030 27904303))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p3 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8497459 17285299) (.lf 10261082 20812547)) (.spT (.lf 8472540 17235461) (.lf 10230991 20752364))) (.lf 13694817 27797037)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p4 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8451875 17184333) (.lf 10206038 20692658)) (.spT (.lf 8443589 17127737) (.lf 10196032 20632623))) (.lf 13661415 27676790)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p5 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8425466 17072715) (.lf 10174148 20570078)) (.spT (.lf 8409106 17030117) (.lf 10154392 20520689))) (.lf 13628471 27557747)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p6 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8384518 16980974) (.lf 10124701 20461340)) (.spT (.lf 8368206 16859555) (.lf 10105003 20412095))) (.lf 13588622 27458124)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p7 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8353428 16806260) (.lf 10087159 20352527)) (.spT (.lf 8336984 16763599) (.lf 10067302 20302885))) (.lf 13555447 27351982)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p8 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8316660 16696864) (.lf 10042760 20227522)) (.spT (.lf 8300257 16664212) (.lf 10022951 20187905))) (.lf 13522401 27239626)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p9 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8283781 16612463) (.lf 10003057 20129162)) (.spT (.lf 8267758 16561220) (.lf 9983708 20071117))) (.lf 13489451 27140647)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p10 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8247603 16526958) (.lf 9959370 20028299)) (.spT (.lf 8239611 16472447) (.lf 9949719 19970395))) (.lf 13456566 27041991)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p11 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8215558 16429982) (.lf 9920673 19917719)) (.spT (.lf 8122250 16301610) (.lf 9901410 19859929))) (.lf 13430309 26936990)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_25_p12 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8122173 16262185) (.lf 9901316 19820470)) (.spT (.lf 8098516 16219678) (.lf 9872477 19767599))) (.lf 13404103 26845271)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_25 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10507751 21556863) (.lf 13937743 28525734)) (.spT (.lf 10477027 21400693) (.lf 13896989 28403473))) (.spC (.spT (.lf 10441331 21296094) (.lf 13849641 28275015)) (.spT (.spC (.lf 10351780 21124192) (.lf 10351780 21124192)) (.lf 13802373 28133209)))) (.spC (.spC (.spT (.spC (.lf 10326447 21033274) (.lf 10326447 20997978)) (.lf 13768596 28025139)) (.spT (.spC (.spT (.lf 8615425 17472239) (.lf 10306303 20934513)) (.spT (.lf 8594401 17415299) (.lf 10281153 20869124))) (.lf 13735030 27904303))) (.spC (.spT (.spC (.spT (.lf 8497459 17285299) (.lf 10261082 20812547)) (.spT (.lf 8472540 17235461) (.lf 10230991 20752364))) (.lf 13694817 27797037)) (.spT (.spC (.spT (.lf 8451875 17184333) (.lf 10206038 20692658)) (.spT (.lf 8443589 17127737) (.lf 10196032 20632623))) (.lf 13661415 27676790))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8425466 17072715) (.lf 10174148 20570078)) (.spT (.lf 8409106 17030117) (.lf 10154392 20520689))) (.lf 13628471 27557747)) (.spT (.spC (.spT (.lf 8384518 16980974) (.lf 10124701 20461340)) (.spT (.lf 8368206 16859555) (.lf 10105003 20412095))) (.lf 13588622 27458124))) (.spC (.spT (.spC (.spT (.lf 8353428 16806260) (.lf 10087159 20352527)) (.spT (.lf 8336984 16763599) (.lf 10067302 20302885))) (.lf 13555447 27351982)) (.spT (.spC (.spT (.lf 8316660 16696864) (.lf 10042760 20227522)) (.spT (.lf 8300257 16664212) (.lf 10022951 20187905))) (.lf 13522401 27239626)))) (.spC (.spC (.spT (.spC (.spT (.lf 8283781 16612463) (.lf 10003057 20129162)) (.spT (.lf 8267758 16561220) (.lf 9983708 20071117))) (.lf 13489451 27140647)) (.spT (.spC (.spT (.lf 8247603 16526958) (.lf 9959370 20028299)) (.spT (.lf 8239611 16472447) (.lf 9949719 19970395))) (.lf 13456566 27041991))) (.spC (.spT (.spC (.spT (.lf 8215558 16429982) (.lf 9920673 19917719)) (.spT (.lf 8122250 16301610) (.lf 9901410 19859929))) (.lf 13430309 26936990)) (.spT (.spC (.spT (.lf 8122173 16262185) (.lf 9901316 19820470)) (.spT (.lf 8098516 16219678) (.lf 9872477 19767599))) (.lf 13404103 26845271)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) c4_B11_sub_25_p0 c4_B11_sub_25_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) c4_B11_sub_25_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) c4_B11_sub_25_p3 c4_B11_sub_25_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) c4_B11_sub_25_p5 c4_B11_sub_25_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) c4_B11_sub_25_p7 c4_B11_sub_25_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) c4_B11_sub_25_p9 c4_B11_sub_25_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) c4_B11_sub_25_p11 c4_B11_sub_25_p12))))

private theorem c4_B11_sub_26_p0 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8083942 16171557) (.lf 9854710 19713093)) (.spT (.lf 8068215 16130515) (.lf 9835538 19665162))) (.lf 13366965 26747190)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p1 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8060320 16085209) (.lf 9825914 19616397)) (.spT (.lf 8040699 16045967) (.lf 9801995 19568559))) (.lf 13340884 26655903)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p2 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8028926 16002517) (.lf 9787644 19519951)) (.spT (.lf 8013260 15961635) (.lf 9768546 19472207))) (.lf 13314852 26564820)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p3 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7997625 15919985) (.lf 9749485 19423706)) (.spT (.lf 7981989 15879183) (.lf 9730425 19376055))) (.lf 13288872 26473889)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p4 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7966414 15837611) (.lf 9711438 19327659)) (.spT (.lf 7882815 15727186) (.lf 9701926 19289612))) (.lf 13262942 26383109)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p5 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7867434 15684581) (.lf 9682996 19240056)) (.spT (.lf 7889758 15648834) (.lf 9664010 19197337))) (.lf 13237063 26305472)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p6 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7874363 15598177) (.lf 9645153 19139756)) (.spT (.lf 7858893 15567236) (.lf 9626204 19101858))) (.lf 13211235 26215073)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p7 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7851279 15530847) (.lf 9616877 19062044)) (.spT (.lf 7806030 15454237) (.lf 9607421 19019491))) (.lf 13185457 26137739)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p8 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7790796 15413341) (.lf 9588672 18971637)) (.spT (.lf 7775460 15373157) (.lf 9569797 18924449))) (.lf 13159726 26047680)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p9 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7759963 15335940) (.lf 9550723 18880154)) (.spT (.lf 7759963 15299065) (.lf 9550723 18843278))) (.lf 13134048 25970648)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p10 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7729870 15268210) (.lf 9513686 18798680)) (.spT (.lf 7692707 15194244) (.lf 9513686 18761876))) (.lf 13108421 25893740)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p11 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7677697 15162332) (.lf 9495123 18723003)) (.spT (.lf 7662846 15123304) (.lf 9476757 18677088))) (.lf 13082843 25804219)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p12 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7655392 15088385) (.lf 9467538 18638711)) (.spT (.lf 7640556 15058569) (.lf 9449190 18602016))) (.lf 13070117 25740562)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p13 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7625648 14993533) (.lf 9430753 18566905)) (.spT (.lf 7618244 14951222) (.lf 9421597 18521124))) (.lf 13044614 25664054)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p14 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7603379 14914043) (.lf 9403213 18476979)) (.spT (.lf 7559295 14880953) (.lf 9394075 18440426))) (.lf 13019161 25587695)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_26_p15 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7548214 14851268) (.lf 9380305 18405524)) (.spT (.lf 7537206 14783381) (.lf 9366624 18369042))) (.lf 12993758 25511485)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_26 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8083942 16171557) (.lf 9854710 19713093)) (.spT (.lf 8068215 16130515) (.lf 9835538 19665162))) (.lf 13366965 26747190)) (.spT (.spC (.spT (.lf 8060320 16085209) (.lf 9825914 19616397)) (.spT (.lf 8040699 16045967) (.lf 9801995 19568559))) (.lf 13340884 26655903))) (.spC (.spT (.spC (.spT (.lf 8028926 16002517) (.lf 9787644 19519951)) (.spT (.lf 8013260 15961635) (.lf 9768546 19472207))) (.lf 13314852 26564820)) (.spT (.spC (.spT (.lf 7997625 15919985) (.lf 9749485 19423706)) (.spT (.lf 7981989 15879183) (.lf 9730425 19376055))) (.lf 13288872 26473889)))) (.spC (.spC (.spT (.spC (.spT (.lf 7966414 15837611) (.lf 9711438 19327659)) (.spT (.lf 7882815 15727186) (.lf 9701926 19289612))) (.lf 13262942 26383109)) (.spT (.spC (.spT (.lf 7867434 15684581) (.lf 9682996 19240056)) (.spT (.lf 7889758 15648834) (.lf 9664010 19197337))) (.lf 13237063 26305472))) (.spC (.spT (.spC (.spT (.lf 7874363 15598177) (.lf 9645153 19139756)) (.spT (.lf 7858893 15567236) (.lf 9626204 19101858))) (.lf 13211235 26215073)) (.spT (.spC (.spT (.lf 7851279 15530847) (.lf 9616877 19062044)) (.spT (.lf 7806030 15454237) (.lf 9607421 19019491))) (.lf 13185457 26137739))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7790796 15413341) (.lf 9588672 18971637)) (.spT (.lf 7775460 15373157) (.lf 9569797 18924449))) (.lf 13159726 26047680)) (.spT (.spC (.spT (.lf 7759963 15335940) (.lf 9550723 18880154)) (.spT (.lf 7759963 15299065) (.lf 9550723 18843278))) (.lf 13134048 25970648))) (.spC (.spT (.spC (.spT (.lf 7729870 15268210) (.lf 9513686 18798680)) (.spT (.lf 7692707 15194244) (.lf 9513686 18761876))) (.lf 13108421 25893740)) (.spT (.spC (.spT (.lf 7677697 15162332) (.lf 9495123 18723003)) (.spT (.lf 7662846 15123304) (.lf 9476757 18677088))) (.lf 13082843 25804219)))) (.spC (.spC (.spT (.spC (.spT (.lf 7655392 15088385) (.lf 9467538 18638711)) (.spT (.lf 7640556 15058569) (.lf 9449190 18602016))) (.lf 13070117 25740562)) (.spT (.spC (.spT (.lf 7625648 14993533) (.lf 9430753 18566905)) (.spT (.lf 7618244 14951222) (.lf 9421597 18521124))) (.lf 13044614 25664054))) (.spC (.spT (.spC (.spT (.lf 7603379 14914043) (.lf 9403213 18476979)) (.spT (.lf 7559295 14880953) (.lf 9394075 18440426))) (.lf 13019161 25587695)) (.spT (.spC (.spT (.lf 7548214 14851268) (.lf 9380305 18405524)) (.spT (.lf 7537206 14783381) (.lf 9366624 18369042))) (.lf 12993758 25511485)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p0 c4_B11_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p2 c4_B11_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p4 c4_B11_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p6 c4_B11_sub_26_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p8 c4_B11_sub_26_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p10 c4_B11_sub_26_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p12 c4_B11_sub_26_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) c4_B11_sub_26_p14 c4_B11_sub_26_p15))))

private theorem c4_B11_sub_27_p0 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 28409581 61308244) (.lf 28409581 61308244)) (.spC (.lf 28024180 59491352) (.lf 28024180 59491352))) (.spC (.spC (.lf 27753145 58135751) (.lf 27753145 58135751)) (.spC (.lf 27591161 57001868) (.lf 27591161 57001868)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_27_p1 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 27499520 56113951) (.lf 27499520 56113951)) (.spC (.lf 27432415 55375799) (.lf 27432415 55375799))) (.spC (.spC (.lf 27432520 54760320) (.lf 27432520 54760320)) (.spC (.lf 27486099 54251318) (.lf 27486099 54251318)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_27 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 28409581 61308244) (.lf 28409581 61308244)) (.spC (.lf 28024180 59491352) (.lf 28024180 59491352))) (.spC (.spC (.lf 27753145 58135751) (.lf 27753145 58135751)) (.spC (.lf 27591161 57001868) (.lf 27591161 57001868)))) (.spC (.spC (.spC (.lf 27499520 56113951) (.lf 27499520 56113951)) (.spC (.lf 27432415 55375799) (.lf 27432415 55375799))) (.spC (.spC (.lf 27432520 54760320) (.lf 27432520 54760320)) (.spC (.lf 27486099 54251318) (.lf 27486099 54251318))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B11_sub_27_p0 c4_B11_sub_27_p1)

private theorem c4_B11_sub_28_p0 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 47344248 102458725) (.lf 47344248 102458725)) (.spC (.lf 47390482 100932983) (.lf 47390482 100932983))) (.spC (.spC (.lf 47482634 99773495) (.lf 47482634 99773495)) (.spC (.lf 47715392 98889014) (.lf 47715392 98889014)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_28_p1 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 48038537 98279766) (.lf 48038537 98279766)) (.spC (.lf 48320563 97762717) (.lf 48320563 97762717))) (.spC (.spC (.lf 48652833 97382703) (.lf 48652833 97382703)) (.spC (.lf 48986398 97096790) (.lf 48986398 97096790)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_28 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 47344248 102458725) (.lf 47344248 102458725)) (.spC (.lf 47390482 100932983) (.lf 47390482 100932983))) (.spC (.spC (.lf 47482634 99773495) (.lf 47482634 99773495)) (.spC (.lf 47715392 98889014) (.lf 47715392 98889014)))) (.spC (.spC (.spC (.lf 48038537 98279766) (.lf 48038537 98279766)) (.spC (.lf 48320563 97762717) (.lf 48320563 97762717))) (.spC (.spC (.lf 48652833 97382703) (.lf 48652833 97382703)) (.spC (.lf 48986398 97096790) (.lf 48986398 97096790))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B11_sub_28_p0 c4_B11_sub_28_p1)

private theorem c4_B11_sub_29_p0 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 85053737 185186763) (.lf 85053737 185186763)) (.spC (.lf 85889235 184184164) (.lf 85889235 184184164))) (.spC (.spC (.lf 86816523 183505878) (.lf 86816523 183505878)) (.spC (.lf 87838896 183165087) (.lf 87838896 183165087)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_29_p1 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 88782939 182893236) (.lf 88782939 182893236)) (.spC (.lf 89829496 182893236) (.lf 89829496 182893236))) (.spC (.spC (.lf 90888463 182980449) (.lf 90888463 182980449)) (.spC (.lf 91870559 183159012) (.lf 91870559 183159012)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_29 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 85053737 185186763) (.lf 85053737 185186763)) (.spC (.lf 85889235 184184164) (.lf 85889235 184184164))) (.spC (.spC (.lf 86816523 183505878) (.lf 86816523 183505878)) (.spC (.lf 87838896 183165087) (.lf 87838896 183165087)))) (.spC (.spC (.spC (.lf 88782939 182893236) (.lf 88782939 182893236)) (.spC (.lf 89829496 182893236) (.lf 89829496 182893236))) (.spC (.spC (.lf 90888463 182980449) (.lf 90888463 182980449)) (.spC (.lf 91870559 183159012) (.lf 91870559 183159012))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩) (by decide +kernel) c4_B11_sub_29_p0 c4_B11_sub_29_p1)

theorem c4_B11_sub_30 :
    evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 161032532 352168371) (.lf 161032532 352168371)) (.spC (.lf 165984921 352727512) (.lf 165984921 352727512))) (.spC (.spC (.lf 170766949 354031584) (.lf 170766949 354031584)) (.spC (.lf 175501082 356060499) (.lf 175501082 356060499)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_3 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 10507751 21556863) (.lf 13937743 28525734)) (.spT (.lf 10477027 21400693) (.lf 13896989 28403473))) (.spC (.spT (.lf 10441331 21296094) (.lf 13849641 28275015)) (.spT (.spC (.lf 10351780 21124192) (.lf 10351780 21124192)) (.lf 13802373 28133209)))) (.spC (.spC (.spT (.spC (.lf 10326447 21033274) (.lf 10326447 20997978)) (.lf 13768596 28025139)) (.spT (.spC (.spT (.lf 8615425 17472239) (.lf 10306303 20934513)) (.spT (.lf 8594401 17415299) (.lf 10281153 20869124))) (.lf 13735030 27904303))) (.spC (.spT (.spC (.spT (.lf 8497459 17285299) (.lf 10261082 20812547)) (.spT (.lf 8472540 17235461) (.lf 10230991 20752364))) (.lf 13694817 27797037)) (.spT (.spC (.spT (.lf 8451875 17184333) (.lf 10206038 20692658)) (.spT (.lf 8443589 17127737) (.lf 10196032 20632623))) (.lf 13661415 27676790))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8425466 17072715) (.lf 10174148 20570078)) (.spT (.lf 8409106 17030117) (.lf 10154392 20520689))) (.lf 13628471 27557747)) (.spT (.spC (.spT (.lf 8384518 16980974) (.lf 10124701 20461340)) (.spT (.lf 8368206 16859555) (.lf 10105003 20412095))) (.lf 13588622 27458124))) (.spC (.spT (.spC (.spT (.lf 8353428 16806260) (.lf 10087159 20352527)) (.spT (.lf 8336984 16763599) (.lf 10067302 20302885))) (.lf 13555447 27351982)) (.spT (.spC (.spT (.lf 8316660 16696864) (.lf 10042760 20227522)) (.spT (.lf 8300257 16664212) (.lf 10022951 20187905))) (.lf 13522401 27239626)))) (.spC (.spC (.spT (.spC (.spT (.lf 8283781 16612463) (.lf 10003057 20129162)) (.spT (.lf 8267758 16561220) (.lf 9983708 20071117))) (.lf 13489451 27140647)) (.spT (.spC (.spT (.lf 8247603 16526958) (.lf 9959370 20028299)) (.spT (.lf 8239611 16472447) (.lf 9949719 19970395))) (.lf 13456566 27041991))) (.spC (.spT (.spC (.spT (.lf 8215558 16429982) (.lf 9920673 19917719)) (.spT (.lf 8122250 16301610) (.lf 9901410 19859929))) (.lf 13430309 26936990)) (.spT (.spC (.spT (.lf 8122173 16262185) (.lf 9901316 19820470)) (.spT (.lf 8098516 16219678) (.lf 9872477 19767599))) (.lf 13404103 26845271)))))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 8083942 16171557) (.lf 9854710 19713093)) (.spT (.lf 8068215 16130515) (.lf 9835538 19665162))) (.lf 13366965 26747190)) (.spT (.spC (.spT (.lf 8060320 16085209) (.lf 9825914 19616397)) (.spT (.lf 8040699 16045967) (.lf 9801995 19568559))) (.lf 13340884 26655903))) (.spC (.spT (.spC (.spT (.lf 8028926 16002517) (.lf 9787644 19519951)) (.spT (.lf 8013260 15961635) (.lf 9768546 19472207))) (.lf 13314852 26564820)) (.spT (.spC (.spT (.lf 7997625 15919985) (.lf 9749485 19423706)) (.spT (.lf 7981989 15879183) (.lf 9730425 19376055))) (.lf 13288872 26473889)))) (.spC (.spC (.spT (.spC (.spT (.lf 7966414 15837611) (.lf 9711438 19327659)) (.spT (.lf 7882815 15727186) (.lf 9701926 19289612))) (.lf 13262942 26383109)) (.spT (.spC (.spT (.lf 7867434 15684581) (.lf 9682996 19240056)) (.spT (.lf 7889758 15648834) (.lf 9664010 19197337))) (.lf 13237063 26305472))) (.spC (.spT (.spC (.spT (.lf 7874363 15598177) (.lf 9645153 19139756)) (.spT (.lf 7858893 15567236) (.lf 9626204 19101858))) (.lf 13211235 26215073)) (.spT (.spC (.spT (.lf 7851279 15530847) (.lf 9616877 19062044)) (.spT (.lf 7806030 15454237) (.lf 9607421 19019491))) (.lf 13185457 26137739))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7790796 15413341) (.lf 9588672 18971637)) (.spT (.lf 7775460 15373157) (.lf 9569797 18924449))) (.lf 13159726 26047680)) (.spT (.spC (.spT (.lf 7759963 15335940) (.lf 9550723 18880154)) (.spT (.lf 7759963 15299065) (.lf 9550723 18843278))) (.lf 13134048 25970648))) (.spC (.spT (.spC (.spT (.lf 7729870 15268210) (.lf 9513686 18798680)) (.spT (.lf 7692707 15194244) (.lf 9513686 18761876))) (.lf 13108421 25893740)) (.spT (.spC (.spT (.lf 7677697 15162332) (.lf 9495123 18723003)) (.spT (.lf 7662846 15123304) (.lf 9476757 18677088))) (.lf 13082843 25804219)))) (.spC (.spC (.spT (.spC (.spT (.lf 7655392 15088385) (.lf 9467538 18638711)) (.spT (.lf 7640556 15058569) (.lf 9449190 18602016))) (.lf 13070117 25740562)) (.spT (.spC (.spT (.lf 7625648 14993533) (.lf 9430753 18566905)) (.spT (.lf 7618244 14951222) (.lf 9421597 18521124))) (.lf 13044614 25664054))) (.spC (.spT (.spC (.spT (.lf 7603379 14914043) (.lf 9403213 18476979)) (.spT (.lf 7559295 14880953) (.lf 9394075 18440426))) (.lf 13019161 25587695)) (.spT (.spC (.spT (.lf 7548214 14851268) (.lf 9380305 18405524)) (.spT (.lf 7537206 14783381) (.lf 9366624 18369042))) (.lf 12993758 25511485)))))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 28409581 61308244) (.lf 28409581 61308244)) (.spC (.lf 28024180 59491352) (.lf 28024180 59491352))) (.spC (.spC (.lf 27753145 58135751) (.lf 27753145 58135751)) (.spC (.lf 27591161 57001868) (.lf 27591161 57001868)))) (.spC (.spC (.spC (.lf 27499520 56113951) (.lf 27499520 56113951)) (.spC (.lf 27432415 55375799) (.lf 27432415 55375799))) (.spC (.spC (.lf 27432520 54760320) (.lf 27432520 54760320)) (.spC (.lf 27486099 54251318) (.lf 27486099 54251318))))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 47344248 102458725) (.lf 47344248 102458725)) (.spC (.lf 47390482 100932983) (.lf 47390482 100932983))) (.spC (.spC (.lf 47482634 99773495) (.lf 47482634 99773495)) (.spC (.lf 47715392 98889014) (.lf 47715392 98889014)))) (.spC (.spC (.spC (.lf 48038537 98279766) (.lf 48038537 98279766)) (.spC (.lf 48320563 97762717) (.lf 48320563 97762717))) (.spC (.spC (.lf 48652833 97382703) (.lf 48652833 97382703)) (.spC (.lf 48986398 97096790) (.lf 48986398 97096790))))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 85053737 185186763) (.lf 85053737 185186763)) (.spC (.lf 85889235 184184164) (.lf 85889235 184184164))) (.spC (.spC (.lf 86816523 183505878) (.lf 86816523 183505878)) (.spC (.lf 87838896 183165087) (.lf 87838896 183165087)))) (.spC (.spC (.spC (.lf 88782939 182893236) (.lf 88782939 182893236)) (.spC (.lf 89829496 182893236) (.lf 89829496 182893236))) (.spC (.spC (.lf 90888463 182980449) (.lf 90888463 182980449)) (.spC (.lf 91870559 183159012) (.lf 91870559 183159012))))) = true) ∧
    (evalC4Tree fn4_B11_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 161032532 352168371) (.lf 161032532 352168371)) (.spC (.lf 165984921 352727512) (.lf 165984921 352727512))) (.spC (.spC (.lf 170766949 354031584) (.lf 170766949 354031584)) (.spC (.lf 175501082 356060499) (.lf 175501082 356060499)))) = true) :=
  ⟨c4_B11_sub_25, c4_B11_sub_26, c4_B11_sub_27, c4_B11_sub_28, c4_B11_sub_29, c4_B11_sub_30⟩
