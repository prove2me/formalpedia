-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:47:28.982191+00:00
-- url     : https://prove2.me/submissions/9ce9134f-1de2-45d6-ae59-ea27b3605d81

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_26_p0 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 323124731 394876616) (.lf 323124731 394876616)) (.lf 441304609 557934929)) (.spT (.spC (.lf 327731721 397867041) (.lf 327731721 397867041)) (.lf 388422780 479799971))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_26_p1 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 332732007 401585038) (.lf 332732007 401585038)) (.lf 394349046 484768040)) (.spT (.spC (.lf 337312389 405480786) (.lf 337312389 405480786)) (.lf 399777646 489808883))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_26 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 323124731 394876616) (.lf 323124731 394876616)) (.lf 441304609 557934929)) (.spT (.spC (.lf 327731721 397867041) (.lf 327731721 397867041)) (.lf 388422780 479799971))) (.spC (.spT (.spC (.lf 332732007 401585038) (.lf 332732007 401585038)) (.lf 394349046 484768040)) (.spT (.spC (.lf 337312389 405480786) (.lf 337312389 405480786)) (.lf 399777646 489808883)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B1b_sub_26_p0 c4_B1b_sub_26_p1)

theorem c4_B1b_sub_27 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 557003492 729446619) (.lf 611986669 815507244)) (.lf 617413152 819727842)) (.spC (.lf 836495238 1189606688) (.lf 836495238 1189606688))) (.spT (.spC (.lf 632649576 833233971) (.lf 638259276 838220371)) (.lf 864738374 1217646393))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_28 :
    evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1044708755 1599549545) (.lf 1147834512 1819252245)) (.spT (.lf 1080947414 1629602524) (.lf 1187650377 1849967341))) (.lf 1367954148 2306550425)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1b_sub_30_p0 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 16594478 16594478) (.lf 17887985 19810348)) (.spT (.lf 16546321 16546321) (.lf 17844377 19758018))) (.spT (.lf 16474779 16474779) (.lf 17783594 19697264))) (.lf 27884047 27884047)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p1 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16380663 16380663) (.lf 17688363 19582229)) (.spT (.lf 16287971 16287971) (.lf 17610707 19495945))) (.lf 27717151 27717151)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p2 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16196670 16196670) (.lf 17525123 19401023)) (.spT (.lf 16106730 16106730) (.lf 17448408 19307261))) (.lf 27555751 27555751)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p3 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16018119 16018119) (.lf 17363401 19210643)) (.spT (.lf 15930810 15930810) (.lf 17287209 19117519))) (.lf 27399598 27399598)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p4 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15844773 15844773) (.lf 17203393 19026391)) (.spT (.lf 15759980 15759980) (.lf 17128087 18942717))) (.lf 27248461 27248461)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p5 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15676406 15676406) (.lf 17053008 18858404)) (.spT (.lf 15594022 15594022) (.lf 16986524 18775300))) (.lf 27102118 27102118)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p6 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15512805 15512805) (.lf 16893319 18688973)) (.spT (.lf 15432729 15432729) (.lf 16844258 18607205))) (.lf 26960364 26960364)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p7 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15353771 15353771) (.lf 16755720 18515304)) (.spT (.lf 15275907 15275907) (.lf 16690076 18433248))) (.lf 26823004 26823004)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p8 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15199115 15199115) (.lf 16624668 18361512)) (.spT (.lf 15123373 15123373) (.lf 16543966 18280810))) (.lf 26689852 26689852)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p9 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15048659 15048659) (.lf 16479309 18204448)) (.spT (.lf 14974952 14974952) (.lf 16415125 18124217))) (.lf 26560736 26560736)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p10 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14902232 14902232) (.lf 16351079 18048473)) (.spT (.lf 14830480 14830480) (.lf 16287270 17984664))) (.lf 26435489 26435489)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p11 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14759676 14759676) (.lf 16223834 17900180)) (.spT (.lf 14689801 14689801) (.lf 16144539 17828814))) (.lf 26313957 26313957)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p12 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14620838 14620838) (.lf 16096393 17762948)) (.spT (.lf 14552768 14552768) (.lf 16033639 17684506))) (.lf 26195991 26195991)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p13 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14485575 14485575) (.lf 15971068 17620486)) (.spT (.lf 14419241 14419241) (.lf 15908681 17542502))) (.lf 24790912 27393826)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p14 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14353751 14353751) (.lf 15845142 17476822)) (.spT (.lf 14289087 14289087) (.lf 15798811 17415047))) (.lf 24670237 27250772)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_30_p15 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14225235 14225235) (.lf 15737217 17351959)) (.spT (.lf 14162180 14162180) (.lf 15675804 17290545))) (.lf 24526107 27123465)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_30 :
    evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16594478 16594478) (.lf 17887985 19810348)) (.spT (.lf 16546321 16546321) (.lf 17844377 19758018))) (.spT (.lf 16474779 16474779) (.lf 17783594 19697264))) (.lf 27884047 27884047)) (.spT (.spC (.spT (.lf 16380663 16380663) (.lf 17688363 19582229)) (.spT (.lf 16287971 16287971) (.lf 17610707 19495945))) (.lf 27717151 27717151))) (.spC (.spT (.spC (.spT (.lf 16196670 16196670) (.lf 17525123 19401023)) (.spT (.lf 16106730 16106730) (.lf 17448408 19307261))) (.lf 27555751 27555751)) (.spT (.spC (.spT (.lf 16018119 16018119) (.lf 17363401 19210643)) (.spT (.lf 15930810 15930810) (.lf 17287209 19117519))) (.lf 27399598 27399598)))) (.spC (.spC (.spT (.spC (.spT (.lf 15844773 15844773) (.lf 17203393 19026391)) (.spT (.lf 15759980 15759980) (.lf 17128087 18942717))) (.lf 27248461 27248461)) (.spT (.spC (.spT (.lf 15676406 15676406) (.lf 17053008 18858404)) (.spT (.lf 15594022 15594022) (.lf 16986524 18775300))) (.lf 27102118 27102118))) (.spC (.spT (.spC (.spT (.lf 15512805 15512805) (.lf 16893319 18688973)) (.spT (.lf 15432729 15432729) (.lf 16844258 18607205))) (.lf 26960364 26960364)) (.spT (.spC (.spT (.lf 15353771 15353771) (.lf 16755720 18515304)) (.spT (.lf 15275907 15275907) (.lf 16690076 18433248))) (.lf 26823004 26823004))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15199115 15199115) (.lf 16624668 18361512)) (.spT (.lf 15123373 15123373) (.lf 16543966 18280810))) (.lf 26689852 26689852)) (.spT (.spC (.spT (.lf 15048659 15048659) (.lf 16479309 18204448)) (.spT (.lf 14974952 14974952) (.lf 16415125 18124217))) (.lf 26560736 26560736))) (.spC (.spT (.spC (.spT (.lf 14902232 14902232) (.lf 16351079 18048473)) (.spT (.lf 14830480 14830480) (.lf 16287270 17984664))) (.lf 26435489 26435489)) (.spT (.spC (.spT (.lf 14759676 14759676) (.lf 16223834 17900180)) (.spT (.lf 14689801 14689801) (.lf 16144539 17828814))) (.lf 26313957 26313957)))) (.spC (.spC (.spT (.spC (.spT (.lf 14620838 14620838) (.lf 16096393 17762948)) (.spT (.lf 14552768 14552768) (.lf 16033639 17684506))) (.lf 26195991 26195991)) (.spT (.spC (.spT (.lf 14485575 14485575) (.lf 15971068 17620486)) (.spT (.lf 14419241 14419241) (.lf 15908681 17542502))) (.lf 24790912 27393826))) (.spC (.spT (.spC (.spT (.lf 14353751 14353751) (.lf 15845142 17476822)) (.spT (.lf 14289087 14289087) (.lf 15798811 17415047))) (.lf 24670237 27250772)) (.spT (.spC (.spT (.lf 14225235 14225235) (.lf 15737217 17351959)) (.spT (.lf 14162180 14162180) (.lf 15675804 17290545))) (.lf 24526107 27123465)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p0 c4_B1b_sub_30_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p2 c4_B1b_sub_30_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p4 c4_B1b_sub_30_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p6 c4_B1b_sub_30_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p8 c4_B1b_sub_30_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p10 c4_B1b_sub_30_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p12 c4_B1b_sub_30_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B1b_sub_30_p14 c4_B1b_sub_30_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 323124731 394876616) (.lf 323124731 394876616)) (.lf 441304609 557934929)) (.spT (.spC (.lf 327731721 397867041) (.lf 327731721 397867041)) (.lf 388422780 479799971))) (.spC (.spT (.spC (.lf 332732007 401585038) (.lf 332732007 401585038)) (.lf 394349046 484768040)) (.spT (.spC (.lf 337312389 405480786) (.lf 337312389 405480786)) (.lf 399777646 489808883)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 557003492 729446619) (.lf 611986669 815507244)) (.lf 617413152 819727842)) (.spC (.lf 836495238 1189606688) (.lf 836495238 1189606688))) (.spT (.spC (.lf 632649576 833233971) (.lf 638259276 838220371)) (.lf 864738374 1217646393))) = true) ∧
    (evalC4Tree fn4_B1b_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1044708755 1599549545) (.lf 1147834512 1819252245)) (.spT (.lf 1080947414 1629602524) (.lf 1187650377 1849967341))) (.lf 1367954148 2306550425)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 16594478 16594478) (.lf 17887985 19810348)) (.spT (.lf 16546321 16546321) (.lf 17844377 19758018))) (.spT (.lf 16474779 16474779) (.lf 17783594 19697264))) (.lf 27884047 27884047)) (.spT (.spC (.spT (.lf 16380663 16380663) (.lf 17688363 19582229)) (.spT (.lf 16287971 16287971) (.lf 17610707 19495945))) (.lf 27717151 27717151))) (.spC (.spT (.spC (.spT (.lf 16196670 16196670) (.lf 17525123 19401023)) (.spT (.lf 16106730 16106730) (.lf 17448408 19307261))) (.lf 27555751 27555751)) (.spT (.spC (.spT (.lf 16018119 16018119) (.lf 17363401 19210643)) (.spT (.lf 15930810 15930810) (.lf 17287209 19117519))) (.lf 27399598 27399598)))) (.spC (.spC (.spT (.spC (.spT (.lf 15844773 15844773) (.lf 17203393 19026391)) (.spT (.lf 15759980 15759980) (.lf 17128087 18942717))) (.lf 27248461 27248461)) (.spT (.spC (.spT (.lf 15676406 15676406) (.lf 17053008 18858404)) (.spT (.lf 15594022 15594022) (.lf 16986524 18775300))) (.lf 27102118 27102118))) (.spC (.spT (.spC (.spT (.lf 15512805 15512805) (.lf 16893319 18688973)) (.spT (.lf 15432729 15432729) (.lf 16844258 18607205))) (.lf 26960364 26960364)) (.spT (.spC (.spT (.lf 15353771 15353771) (.lf 16755720 18515304)) (.spT (.lf 15275907 15275907) (.lf 16690076 18433248))) (.lf 26823004 26823004))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15199115 15199115) (.lf 16624668 18361512)) (.spT (.lf 15123373 15123373) (.lf 16543966 18280810))) (.lf 26689852 26689852)) (.spT (.spC (.spT (.lf 15048659 15048659) (.lf 16479309 18204448)) (.spT (.lf 14974952 14974952) (.lf 16415125 18124217))) (.lf 26560736 26560736))) (.spC (.spT (.spC (.spT (.lf 14902232 14902232) (.lf 16351079 18048473)) (.spT (.lf 14830480 14830480) (.lf 16287270 17984664))) (.lf 26435489 26435489)) (.spT (.spC (.spT (.lf 14759676 14759676) (.lf 16223834 17900180)) (.spT (.lf 14689801 14689801) (.lf 16144539 17828814))) (.lf 26313957 26313957)))) (.spC (.spC (.spT (.spC (.spT (.lf 14620838 14620838) (.lf 16096393 17762948)) (.spT (.lf 14552768 14552768) (.lf 16033639 17684506))) (.lf 26195991 26195991)) (.spT (.spC (.spT (.lf 14485575 14485575) (.lf 15971068 17620486)) (.spT (.lf 14419241 14419241) (.lf 15908681 17542502))) (.lf 24790912 27393826))) (.spC (.spT (.spC (.spT (.lf 14353751 14353751) (.lf 15845142 17476822)) (.spT (.lf 14289087 14289087) (.lf 15798811 17415047))) (.lf 24670237 27250772)) (.spT (.spC (.spT (.lf 14225235 14225235) (.lf 15737217 17351959)) (.spT (.lf 14162180 14162180) (.lf 15675804 17290545))) (.lf 24526107 27123465)))))) = true) :=
  ⟨c4_B1b_sub_26, c4_B1b_sub_27, c4_B1b_sub_28, c4_B1b_bot_s0_3, c4_B1b_sub_30⟩
