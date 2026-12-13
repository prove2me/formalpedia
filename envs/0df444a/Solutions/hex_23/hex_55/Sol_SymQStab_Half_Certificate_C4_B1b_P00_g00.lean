-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:43.741351+00:00
-- url     : https://prove2.me/submissions/abc257ee-5b21-4cb9-9782-3a978ec0a807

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

theorem c4_B1b_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1b_sub_1_p0 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 16756880 19009759) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p1 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 16058591 18236297) (.spC (.lf 15744947 17859924) (.spC (.lf 15621939 17721541) (.spC (.spT (.lf 12471723 12471723) (.lf 15591309 17675595)) (.spT (.lf 12397336 12397336) (.lf 15515328 17599614)))))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p2 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12324271 12324271) (.lf 15454994 17524950)) (.spT (.lf 12252493 12252493) (.lf 15379677 17434570))) (.spC (.spT (.lf 12181969 12181969) (.lf 15319819 17374654)) (.spT (.lf 12112666 12112666) (.lf 15260093 17292530)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p3 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12044553 12044553) (.lf 15185430 17225376)) (.spT (.lf 11977600 11977600) (.lf 15126228 17151373))) (.spC (.spT (.lf 11911776 11911776) (.lf 15067371 17077787)) (.spT (.lf 11847054 11847054) (.lf 15008628 17011702)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p4 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11783407 11783407) (.lf 14950993 16946588)) (.spT (.lf 11720807 11720807) (.lf 14892704 16873727))) (.spC (.spT (.lf 11659229 11659229) (.lf 14834643 16815694)) (.spT (.lf 11598648 11598648) (.lf 14776808 16750630)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p5 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11539040 11539040) (.lf 14719194 16685759)) (.spT (.lf 11480383 11480383) (.lf 14661810 16614028))) (.spC (.spT (.lf 11422652 11422652) (.lf 14611807 16564057)) (.spT (.lf 11365828 11365828) (.lf 14554841 16499970)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p6 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 32276926 36777156) (.spC (.lf 31016109 35390257) (.spC (.lf 30531482 34784473) (.spC (.lf 30292955 34486314) (.lf 30292955 34486314))))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p7 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 55435156 63624110) (.spC (.lf 54244166 62216577) (.spC (.lf 53714438 61580903) (.spC (.lf 53452160 61318625) (.lf 53452160 61318625))))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p8 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 101259582 117922551) (.spC (.lf 100072946 116538142) (.spC (.lf 99682036 115951777) (.lf 99682036 115951777)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p9 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 191109864 229004979) (.spC (.lf 189990080 227511933) (.lf 189990080 227511933))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p10 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 364098844 461710870) (.lf 364098844 461710870)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p11 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 685351503 972591511) (.lf 685351503 972591511)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_1_p12 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1248060209 2195676006) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_1 :
    evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16756880 19009759) (.spC (.spC (.lf 16058591 18236297) (.spC (.lf 15744947 17859924) (.spC (.lf 15621939 17721541) (.spC (.spT (.lf 12471723 12471723) (.lf 15591309 17675595)) (.spT (.lf 12397336 12397336) (.lf 15515328 17599614)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12324271 12324271) (.lf 15454994 17524950)) (.spT (.lf 12252493 12252493) (.lf 15379677 17434570))) (.spC (.spT (.lf 12181969 12181969) (.lf 15319819 17374654)) (.spT (.lf 12112666 12112666) (.lf 15260093 17292530)))) (.spC (.spC (.spT (.lf 12044553 12044553) (.lf 15185430 17225376)) (.spT (.lf 11977600 11977600) (.lf 15126228 17151373))) (.spC (.spT (.lf 11911776 11911776) (.lf 15067371 17077787)) (.spT (.lf 11847054 11847054) (.lf 15008628 17011702))))) (.spC (.spC (.spC (.spT (.lf 11783407 11783407) (.lf 14950993 16946588)) (.spT (.lf 11720807 11720807) (.lf 14892704 16873727))) (.spC (.spT (.lf 11659229 11659229) (.lf 14834643 16815694)) (.spT (.lf 11598648 11598648) (.lf 14776808 16750630)))) (.spC (.spC (.spT (.lf 11539040 11539040) (.lf 14719194 16685759)) (.spT (.lf 11480383 11480383) (.lf 14661810 16614028))) (.spC (.spT (.lf 11422652 11422652) (.lf 14611807 16564057)) (.spT (.lf 11365828 11365828) (.lf 14554841 16499970)))))))) (.spC (.lf 32276926 36777156) (.spC (.lf 31016109 35390257) (.spC (.lf 30531482 34784473) (.spC (.lf 30292955 34486314) (.lf 30292955 34486314)))))) (.spC (.lf 55435156 63624110) (.spC (.lf 54244166 62216577) (.spC (.lf 53714438 61580903) (.spC (.lf 53452160 61318625) (.lf 53452160 61318625)))))) (.spC (.lf 101259582 117922551) (.spC (.lf 100072946 116538142) (.spC (.lf 99682036 115951777) (.lf 99682036 115951777))))) (.spC (.lf 191109864 229004979) (.spC (.lf 189990080 227511933) (.lf 189990080 227511933)))) (.spC (.lf 364098844 461710870) (.lf 364098844 461710870))) (.spC (.lf 685351503 972591511) (.lf 685351503 972591511))) (.lf 1248060209 2195676006)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B1b_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B1b_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B1b_sub_1_p2 c4_B1b_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B1b_sub_1_p4 c4_B1b_sub_1_p5)))) c4_B1b_sub_1_p6) c4_B1b_sub_1_p7) c4_B1b_sub_1_p8) c4_B1b_sub_1_p9) c4_B1b_sub_1_p10) c4_B1b_sub_1_p11) c4_B1b_sub_1_p12)

theorem c4_B1b_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1b_sub_3_p0 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 17294794 19605585) (.lf 17294794 19605585)) (.lf 17227499 19521467)) (.spC (.lf 24975752 28423715) (.lf 24975752 28423715))) (.spT (.lf 18170655 18170655) (.lf 20916884 23746795))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_3_p1 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 17961280 17961280) (.lf 20714389 23503722)) (.spT (.lf 17758590 17758590) (.lf 20533213 23282286))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_3_p2 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 17562270 17562270) (.lf 20332955 23081861)) (.spT (.lf 16313154 18460959) (.lf 20174722 22874180))) (.spC (.spT (.lf 16099978 18222987) (.lf 20007739 22677835)) (.spT (.lf 15966920 17997488) (.lf 19842386 22493029)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_3_p3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 15692526 17843324) (.lf 19692581 22304925)) (.spT (.spC (.lf 15555273 17690971) (.lf 15555273 17690971)) (.lf 19520343 22113549))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_3_p4 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15449231 17550217) (.lf 15449231 17550217)) (.lf 19387270 21942646)) (.spT (.spC (.lf 15329120 17414799) (.lf 15299180 17302525)) (.lf 19236543 21773078))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_3_p5 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15216770 17212607) (.spT (.lf 14069881 14069881) (.lf 15157330 17138306))) (.lf 19095555 21613535)) (.spT (.spC (.lf 15031651 17003422) (.spT (.lf 13919805 13919805) (.lf 15024312 16974064))) (.lf 18956171 21446275))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_3_p6 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13846285 13846285) (.lf 14951664 16893850)) (.spT (.lf 13773751 13773751) (.lf 14893087 16820629))) (.lf 18818003 21289675)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_3_p7 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13702181 13702181) (.lf 14819431 16739179)) (.spT (.lf 13631557 13631557) (.lf 14761824 16667170))) (.lf 18689803 21134003)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_3 :
    evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17294794 19605585) (.lf 17294794 19605585)) (.lf 17227499 19521467)) (.spC (.lf 24975752 28423715) (.lf 24975752 28423715))) (.spT (.lf 18170655 18170655) (.lf 20916884 23746795))) (.spC (.spT (.lf 17961280 17961280) (.lf 20714389 23503722)) (.spT (.lf 17758590 17758590) (.lf 20533213 23282286)))) (.spC (.spC (.spT (.lf 17562270 17562270) (.lf 20332955 23081861)) (.spT (.lf 16313154 18460959) (.lf 20174722 22874180))) (.spC (.spT (.lf 16099978 18222987) (.lf 20007739 22677835)) (.spT (.lf 15966920 17997488) (.lf 19842386 22493029))))) (.spC (.spC (.spC (.spT (.lf 15692526 17843324) (.lf 19692581 22304925)) (.spT (.spC (.lf 15555273 17690971) (.lf 15555273 17690971)) (.lf 19520343 22113549))) (.spC (.spT (.spC (.lf 15449231 17550217) (.lf 15449231 17550217)) (.lf 19387270 21942646)) (.spT (.spC (.lf 15329120 17414799) (.lf 15299180 17302525)) (.lf 19236543 21773078)))) (.spC (.spC (.spT (.spC (.lf 15216770 17212607) (.spT (.lf 14069881 14069881) (.lf 15157330 17138306))) (.lf 19095555 21613535)) (.spT (.spC (.lf 15031651 17003422) (.spT (.lf 13919805 13919805) (.lf 15024312 16974064))) (.lf 18956171 21446275))) (.spC (.spT (.spC (.spT (.lf 13846285 13846285) (.lf 14951664 16893850)) (.spT (.lf 13773751 13773751) (.lf 14893087 16820629))) (.lf 18818003 21289675)) (.spT (.spC (.spT (.lf 13702181 13702181) (.lf 14819431 16739179)) (.spT (.lf 13631557 13631557) (.lf 14761824 16667170))) (.lf 18689803 21134003)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B1b_sub_3_p0 c4_B1b_sub_3_p1) c4_B1b_sub_3_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩) (by decide +kernel) c4_B1b_sub_3_p3 c4_B1b_sub_3_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩) (by decide +kernel) c4_B1b_sub_3_p5 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩) (by decide +kernel) c4_B1b_sub_3_p6 c4_B1b_sub_3_p7))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16756880 19009759) (.spC (.spC (.lf 16058591 18236297) (.spC (.lf 15744947 17859924) (.spC (.lf 15621939 17721541) (.spC (.spT (.lf 12471723 12471723) (.lf 15591309 17675595)) (.spT (.lf 12397336 12397336) (.lf 15515328 17599614)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12324271 12324271) (.lf 15454994 17524950)) (.spT (.lf 12252493 12252493) (.lf 15379677 17434570))) (.spC (.spT (.lf 12181969 12181969) (.lf 15319819 17374654)) (.spT (.lf 12112666 12112666) (.lf 15260093 17292530)))) (.spC (.spC (.spT (.lf 12044553 12044553) (.lf 15185430 17225376)) (.spT (.lf 11977600 11977600) (.lf 15126228 17151373))) (.spC (.spT (.lf 11911776 11911776) (.lf 15067371 17077787)) (.spT (.lf 11847054 11847054) (.lf 15008628 17011702))))) (.spC (.spC (.spC (.spT (.lf 11783407 11783407) (.lf 14950993 16946588)) (.spT (.lf 11720807 11720807) (.lf 14892704 16873727))) (.spC (.spT (.lf 11659229 11659229) (.lf 14834643 16815694)) (.spT (.lf 11598648 11598648) (.lf 14776808 16750630)))) (.spC (.spC (.spT (.lf 11539040 11539040) (.lf 14719194 16685759)) (.spT (.lf 11480383 11480383) (.lf 14661810 16614028))) (.spC (.spT (.lf 11422652 11422652) (.lf 14611807 16564057)) (.spT (.lf 11365828 11365828) (.lf 14554841 16499970)))))))) (.spC (.lf 32276926 36777156) (.spC (.lf 31016109 35390257) (.spC (.lf 30531482 34784473) (.spC (.lf 30292955 34486314) (.lf 30292955 34486314)))))) (.spC (.lf 55435156 63624110) (.spC (.lf 54244166 62216577) (.spC (.lf 53714438 61580903) (.spC (.lf 53452160 61318625) (.lf 53452160 61318625)))))) (.spC (.lf 101259582 117922551) (.spC (.lf 100072946 116538142) (.spC (.lf 99682036 115951777) (.lf 99682036 115951777))))) (.spC (.lf 191109864 229004979) (.spC (.lf 189990080 227511933) (.lf 189990080 227511933)))) (.spC (.lf 364098844 461710870) (.lf 364098844 461710870))) (.spC (.lf 685351503 972591511) (.lf 685351503 972591511))) (.lf 1248060209 2195676006)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B1b_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17294794 19605585) (.lf 17294794 19605585)) (.lf 17227499 19521467)) (.spC (.lf 24975752 28423715) (.lf 24975752 28423715))) (.spT (.lf 18170655 18170655) (.lf 20916884 23746795))) (.spC (.spT (.lf 17961280 17961280) (.lf 20714389 23503722)) (.spT (.lf 17758590 17758590) (.lf 20533213 23282286)))) (.spC (.spC (.spT (.lf 17562270 17562270) (.lf 20332955 23081861)) (.spT (.lf 16313154 18460959) (.lf 20174722 22874180))) (.spC (.spT (.lf 16099978 18222987) (.lf 20007739 22677835)) (.spT (.lf 15966920 17997488) (.lf 19842386 22493029))))) (.spC (.spC (.spC (.spT (.lf 15692526 17843324) (.lf 19692581 22304925)) (.spT (.spC (.lf 15555273 17690971) (.lf 15555273 17690971)) (.lf 19520343 22113549))) (.spC (.spT (.spC (.lf 15449231 17550217) (.lf 15449231 17550217)) (.lf 19387270 21942646)) (.spT (.spC (.lf 15329120 17414799) (.lf 15299180 17302525)) (.lf 19236543 21773078)))) (.spC (.spC (.spT (.spC (.lf 15216770 17212607) (.spT (.lf 14069881 14069881) (.lf 15157330 17138306))) (.lf 19095555 21613535)) (.spT (.spC (.lf 15031651 17003422) (.spT (.lf 13919805 13919805) (.lf 15024312 16974064))) (.lf 18956171 21446275))) (.spC (.spT (.spC (.spT (.lf 13846285 13846285) (.lf 14951664 16893850)) (.spT (.lf 13773751 13773751) (.lf 14893087 16820629))) (.lf 18818003 21289675)) (.spT (.spC (.spT (.lf 13702181 13702181) (.lf 14819431 16739179)) (.spT (.lf 13631557 13631557) (.lf 14761824 16667170))) (.lf 18689803 21134003)))))) = true) :=
  ⟨c4_B1b_bot_s0_0, c4_B1b_sub_1, c4_B1b_bot_s0_1, c4_B1b_sub_3⟩
