-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:09:26.087066+00:00
-- url     : https://prove2.me/submissions/c78d1318-2bff-48b5-86ae-41cb640a4f82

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

private theorem c4_B12_sub_48_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10189382 17058746) (.lf 12189167 20391721)) (.spT (.lf 10169519 16910799) (.lf 12165406 20332320))) (.lf 16220542 27139720)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10149657 16939953) (.lf 12141646 20259934)) (.spT (.lf 10119980 16878656) (.lf 12106144 20188930))) (.lf 16157304 26981625)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p2 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10105126 16729727) (.lf 12088376 20129583)) (.spT (.lf 9986258 16667228) (.lf 12058877 20058787))) (.lf 16109968 26823715)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p3 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9966772 16611016) (.lf 12035348 19995957)) (.spT (.lf 9947287 16558809) (.lf 12011818 19937133))) (.lf 16062817 26682261)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p4 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9918398 16497278) (.lf 11976934 19865791)) (.spT (.lf 9903841 16443627) (.lf 11959355 19807195))) (.lf 16000496 26526153)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p5 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9879720 16389534) (.lf 11930228 19744910)) (.spT (.lf 9860367 16325997) (.lf 11906859 19674801))) (.lf 15953711 26385798)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p6 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9843612 16276457) (.lf 11886626 19619570)) (.spT (.lf 9824517 16225296) (.lf 11863567 19561924))) (.lf 15906926 26261129)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p7 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9805310 16169350) (.lf 11840374 19499456)) (.spT (.lf 9786270 16118339) (.lf 11817383 19441978))) (.lf 15860414 26121595)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p8 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9757675 16062152) (.lf 11782852 19376079)) (.spT (.lf 9743437 16015409) (.lf 11765659 19324500))) (.lf 15814069 25990330)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p9 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9729143 15960168) (.lf 11748400 19264406)) (.spT (.lf 9705483 15911062) (.lf 11719829 19207264))) (.lf 15767829 25859317)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p10 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9691222 15857835) (.lf 11702608 19149193)) (.spT (.lf 9672349 15807269) (.lf 11679818 19092218))) (.lf 15721665 25736190)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p11 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9653449 15759567) (.lf 11656995 19038097)) (.spT (.lf 9634631 15714831) (.lf 11634271 18986970))) (.lf 15675650 25605816)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p12 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9612133 15621485) (.lf 11607104 18931324)) (.spT (.lf 9557549 15568610) (.lf 11595889 18875251))) (.lf 15637437 25483509)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p13 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9579435 15534353) (.lf 11567620 18832932)) (.spT (.lf 9515808 15473610) (.lf 11545246 18765809))) (.lf 15599316 25369145)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p14 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9506380 15419218) (.lf 11533808 18708156)) (.spT (.lf 9487993 15380962) (.lf 11511498 18663537))) (.lf 15553719 25247572)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_48_p15 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9469480 15338524) (.lf 11489037 18614695)) (.spT (.lf 9406336 15244417) (.lf 11466771 18559031))) (.lf 15523370 25141351)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_48 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10189382 17058746) (.lf 12189167 20391721)) (.spT (.lf 10169519 16910799) (.lf 12165406 20332320))) (.lf 16220542 27139720)) (.spT (.spC (.spT (.lf 10149657 16939953) (.lf 12141646 20259934)) (.spT (.lf 10119980 16878656) (.lf 12106144 20188930))) (.lf 16157304 26981625))) (.spC (.spT (.spC (.spT (.lf 10105126 16729727) (.lf 12088376 20129583)) (.spT (.lf 9986258 16667228) (.lf 12058877 20058787))) (.lf 16109968 26823715)) (.spT (.spC (.spT (.lf 9966772 16611016) (.lf 12035348 19995957)) (.spT (.lf 9947287 16558809) (.lf 12011818 19937133))) (.lf 16062817 26682261)))) (.spC (.spC (.spT (.spC (.spT (.lf 9918398 16497278) (.lf 11976934 19865791)) (.spT (.lf 9903841 16443627) (.lf 11959355 19807195))) (.lf 16000496 26526153)) (.spT (.spC (.spT (.lf 9879720 16389534) (.lf 11930228 19744910)) (.spT (.lf 9860367 16325997) (.lf 11906859 19674801))) (.lf 15953711 26385798))) (.spC (.spT (.spC (.spT (.lf 9843612 16276457) (.lf 11886626 19619570)) (.spT (.lf 9824517 16225296) (.lf 11863567 19561924))) (.lf 15906926 26261129)) (.spT (.spC (.spT (.lf 9805310 16169350) (.lf 11840374 19499456)) (.spT (.lf 9786270 16118339) (.lf 11817383 19441978))) (.lf 15860414 26121595))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9757675 16062152) (.lf 11782852 19376079)) (.spT (.lf 9743437 16015409) (.lf 11765659 19324500))) (.lf 15814069 25990330)) (.spT (.spC (.spT (.lf 9729143 15960168) (.lf 11748400 19264406)) (.spT (.lf 9705483 15911062) (.lf 11719829 19207264))) (.lf 15767829 25859317))) (.spC (.spT (.spC (.spT (.lf 9691222 15857835) (.lf 11702608 19149193)) (.spT (.lf 9672349 15807269) (.lf 11679818 19092218))) (.lf 15721665 25736190)) (.spT (.spC (.spT (.lf 9653449 15759567) (.lf 11656995 19038097)) (.spT (.lf 9634631 15714831) (.lf 11634271 18986970))) (.lf 15675650 25605816)))) (.spC (.spC (.spT (.spC (.spT (.lf 9612133 15621485) (.lf 11607104 18931324)) (.spT (.lf 9557549 15568610) (.lf 11595889 18875251))) (.lf 15637437 25483509)) (.spT (.spC (.spT (.lf 9579435 15534353) (.lf 11567620 18832932)) (.spT (.lf 9515808 15473610) (.lf 11545246 18765809))) (.lf 15599316 25369145))) (.spC (.spT (.spC (.spT (.lf 9506380 15419218) (.lf 11533808 18708156)) (.spT (.lf 9487993 15380962) (.lf 11511498 18663537))) (.lf 15553719 25247572)) (.spT (.spC (.spT (.lf 9469480 15338524) (.lf 11489037 18614695)) (.spT (.lf 9406336 15244417) (.lf 11466771 18559031))) (.lf 15523370 25141351)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p0 c4_B12_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p2 c4_B12_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p4 c4_B12_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p6 c4_B12_sub_48_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p8 c4_B12_sub_48_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p10 c4_B12_sub_48_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p12 c4_B12_sub_48_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B12_sub_48_p14 c4_B12_sub_48_p15))))

private theorem c4_B12_sub_49_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9389278 15208522) (.lf 11445976 18517125)) (.spT (.lf 9380171 15167324) (.lf 11434875 18472717))) (.lf 15480189 25025626)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9357314 15118954) (.lf 11407012 18416293)) (.spT (.lf 9348230 15066782) (.lf 11395937 18360920))) (.lf 15442469 24920010)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p2 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9325431 15025582) (.lf 11368145 18311687)) (.spT (.lf 9316369 14984585) (.lf 11357097 18267496))) (.lf 15404808 24799542)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p3 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9298190 14942637) (.lf 11334937 18219142)) (.spT (.lf 9280101 14893881) (.lf 11312884 18164011))) (.lf 15374750 24694339)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p4 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9270878 14860564) (.lf 11301642 18127445)) (.spT (.lf 9252842 14817448) (.lf 11279654 18077973))) (.lf 15329589 24589119)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p5 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9243788 14776526) (.lf 11268618 18033861)) (.spT (.lf 9225786 14738980) (.lf 11246673 17989971))) (.lf 15299677 24499384)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p6 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9207820 14697495) (.lf 11224771 17942155)) (.spT (.lf 9198837 14656856) (.lf 11213820 17898351))) (.lf 15269883 24395088)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p7 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9180888 14615294) (.lf 11191939 17850464)) (.spT (.lf 9162956 14566965) (.lf 11170080 17795816))) (.lf 15240088 24290806)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p8 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9154348 14538992) (.lf 11159586 17764809)) (.spT (.lf 9140932 14505557) (.lf 11143231 17726648))) (.lf 15203455 24195122)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p9 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9127570 14462300) (.lf 11126942 17678682)) (.spT (.lf 9118647 14421937) (.lf 11116065 17635175))) (.lf 15166392 24098757)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p10 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9100855 14384606) (.lf 11094376 17591574)) (.spT (.lf 9091950 14344322) (.lf 11083520 17548152))) (.lf 15136799 24009978)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p11 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9078645 14316676) (.lf 11067300 17515817)) (.spT (.lf 8983374 14276450) (.lf 11056461 17472459))) (.lf 15114647 23913988)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p12 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9047564 14234104) (.lf 11029412 17422293)) (.spT (.lf 8952603 14204761) (.lf 11018588 17389822))) (.lf 15092467 23832722)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p13 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8944285 14175386) (.lf 11008350 17357487)) (.spT (.lf 8926917 14133470) (.lf 10986975 17309393))) (.lf 15063018 23744376)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p14 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8909499 14090716) (.lf 10965537 17260442)) (.spT (.lf 8900832 14061799) (.lf 10954870 17228441))) (.lf 15033627 23656202)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_49_p15 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8892114 14021379) (.lf 10944141 17184920)) (.spT (.lf 8874815 13952928) (.lf 10922849 17152982))) (.lf 15004293 23568201)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_49 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9389278 15208522) (.lf 11445976 18517125)) (.spT (.lf 9380171 15167324) (.lf 11434875 18472717))) (.lf 15480189 25025626)) (.spT (.spC (.spT (.lf 9357314 15118954) (.lf 11407012 18416293)) (.spT (.lf 9348230 15066782) (.lf 11395937 18360920))) (.lf 15442469 24920010))) (.spC (.spT (.spC (.spT (.lf 9325431 15025582) (.lf 11368145 18311687)) (.spT (.lf 9316369 14984585) (.lf 11357097 18267496))) (.lf 15404808 24799542)) (.spT (.spC (.spT (.lf 9298190 14942637) (.lf 11334937 18219142)) (.spT (.lf 9280101 14893881) (.lf 11312884 18164011))) (.lf 15374750 24694339)))) (.spC (.spC (.spT (.spC (.spT (.lf 9270878 14860564) (.lf 11301642 18127445)) (.spT (.lf 9252842 14817448) (.lf 11279654 18077973))) (.lf 15329589 24589119)) (.spT (.spC (.spT (.lf 9243788 14776526) (.lf 11268618 18033861)) (.spT (.lf 9225786 14738980) (.lf 11246673 17989971))) (.lf 15299677 24499384))) (.spC (.spT (.spC (.spT (.lf 9207820 14697495) (.lf 11224771 17942155)) (.spT (.lf 9198837 14656856) (.lf 11213820 17898351))) (.lf 15269883 24395088)) (.spT (.spC (.spT (.lf 9180888 14615294) (.lf 11191939 17850464)) (.spT (.lf 9162956 14566965) (.lf 11170080 17795816))) (.lf 15240088 24290806))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9154348 14538992) (.lf 11159586 17764809)) (.spT (.lf 9140932 14505557) (.lf 11143231 17726648))) (.lf 15203455 24195122)) (.spT (.spC (.spT (.lf 9127570 14462300) (.lf 11126942 17678682)) (.spT (.lf 9118647 14421937) (.lf 11116065 17635175))) (.lf 15166392 24098757))) (.spC (.spT (.spC (.spT (.lf 9100855 14384606) (.lf 11094376 17591574)) (.spT (.lf 9091950 14344322) (.lf 11083520 17548152))) (.lf 15136799 24009978)) (.spT (.spC (.spT (.lf 9078645 14316676) (.lf 11067300 17515817)) (.spT (.lf 8983374 14276450) (.lf 11056461 17472459))) (.lf 15114647 23913988)))) (.spC (.spC (.spT (.spC (.spT (.lf 9047564 14234104) (.lf 11029412 17422293)) (.spT (.lf 8952603 14204761) (.lf 11018588 17389822))) (.lf 15092467 23832722)) (.spT (.spC (.spT (.lf 8944285 14175386) (.lf 11008350 17357487)) (.spT (.lf 8926917 14133470) (.lf 10986975 17309393))) (.lf 15063018 23744376))) (.spC (.spT (.spC (.spT (.lf 8909499 14090716) (.lf 10965537 17260442)) (.spT (.lf 8900832 14061799) (.lf 10954870 17228441))) (.lf 15033627 23656202)) (.spT (.spC (.spT (.lf 8892114 14021379) (.lf 10944141 17184920)) (.spT (.lf 8874815 13952928) (.lf 10922849 17152982))) (.lf 15004293 23568201)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p0 c4_B12_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p2 c4_B12_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p4 c4_B12_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p6 c4_B12_sub_49_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p8 c4_B12_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p10 c4_B12_sub_49_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p12 c4_B12_sub_49_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B12_sub_49_p14 c4_B12_sub_49_p15))))

private theorem c4_B12_sub_50_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 36205214 64507938) (.lf 36205214 64507938)) (.spC (.lf 35436378 62620794) (.lf 35436378 62620794))) (.spC (.spC (.lf 34813221 61042148) (.lf 34813221 61042148)) (.spC (.lf 33875942 59435384) (.lf 33875942 59435384)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_50_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33438952 58078821) (.lf 33438952 58078821)) (.spC (.lf 33113670 56842751) (.lf 33113670 56842751))) (.spC (.spC (.lf 32793004 55751865) (.lf 32793004 55751865)) (.spC (.lf 32506185 54763932) (.lf 32506185 54763932)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_50_p2 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 32251059 53858166) (.lf 32251059 53858166)) (.spC (.lf 32062823 53042477) (.lf 32062823 53042477))) (.spC (.spC (.lf 31843581 52259993) (.lf 31843581 52259993)) (.spC (.lf 31688549 51546845) (.lf 31688549 51546845)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_50_p3 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31566917 50932892) (.lf 31566917 50932892)) (.spC (.lf 31443849 50348319) (.lf 31443849 50348319))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_50_p4 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31352087 49827914) (.lf 31321470 49705445)) (.spC (.lf 31290912 49338516) (.spC (.lf 31260355 49216286) (.lf 31260355 49216286)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_50 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36205214 64507938) (.lf 36205214 64507938)) (.spC (.lf 35436378 62620794) (.lf 35436378 62620794))) (.spC (.spC (.lf 34813221 61042148) (.lf 34813221 61042148)) (.spC (.lf 33875942 59435384) (.lf 33875942 59435384)))) (.spC (.spC (.spC (.lf 33438952 58078821) (.lf 33438952 58078821)) (.spC (.lf 33113670 56842751) (.lf 33113670 56842751))) (.spC (.spC (.lf 32793004 55751865) (.lf 32793004 55751865)) (.spC (.lf 32506185 54763932) (.lf 32506185 54763932))))) (.spC (.spC (.spC (.spC (.lf 32251059 53858166) (.lf 32251059 53858166)) (.spC (.lf 32062823 53042477) (.lf 32062823 53042477))) (.spC (.spC (.lf 31843581 52259993) (.lf 31843581 52259993)) (.spC (.lf 31688549 51546845) (.lf 31688549 51546845)))) (.spC (.spC (.spC (.lf 31566917 50932892) (.lf 31566917 50932892)) (.spC (.lf 31443849 50348319) (.lf 31443849 50348319))) (.spC (.spC (.lf 31352087 49827914) (.lf 31321470 49705445)) (.spC (.lf 31290912 49338516) (.spC (.lf 31260355 49216286) (.lf 31260355 49216286))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B12_sub_50_p0 c4_B12_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) c4_B12_sub_50_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B12_sub_50_p3 c4_B12_sub_50_p4)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10189382 17058746) (.lf 12189167 20391721)) (.spT (.lf 10169519 16910799) (.lf 12165406 20332320))) (.lf 16220542 27139720)) (.spT (.spC (.spT (.lf 10149657 16939953) (.lf 12141646 20259934)) (.spT (.lf 10119980 16878656) (.lf 12106144 20188930))) (.lf 16157304 26981625))) (.spC (.spT (.spC (.spT (.lf 10105126 16729727) (.lf 12088376 20129583)) (.spT (.lf 9986258 16667228) (.lf 12058877 20058787))) (.lf 16109968 26823715)) (.spT (.spC (.spT (.lf 9966772 16611016) (.lf 12035348 19995957)) (.spT (.lf 9947287 16558809) (.lf 12011818 19937133))) (.lf 16062817 26682261)))) (.spC (.spC (.spT (.spC (.spT (.lf 9918398 16497278) (.lf 11976934 19865791)) (.spT (.lf 9903841 16443627) (.lf 11959355 19807195))) (.lf 16000496 26526153)) (.spT (.spC (.spT (.lf 9879720 16389534) (.lf 11930228 19744910)) (.spT (.lf 9860367 16325997) (.lf 11906859 19674801))) (.lf 15953711 26385798))) (.spC (.spT (.spC (.spT (.lf 9843612 16276457) (.lf 11886626 19619570)) (.spT (.lf 9824517 16225296) (.lf 11863567 19561924))) (.lf 15906926 26261129)) (.spT (.spC (.spT (.lf 9805310 16169350) (.lf 11840374 19499456)) (.spT (.lf 9786270 16118339) (.lf 11817383 19441978))) (.lf 15860414 26121595))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9757675 16062152) (.lf 11782852 19376079)) (.spT (.lf 9743437 16015409) (.lf 11765659 19324500))) (.lf 15814069 25990330)) (.spT (.spC (.spT (.lf 9729143 15960168) (.lf 11748400 19264406)) (.spT (.lf 9705483 15911062) (.lf 11719829 19207264))) (.lf 15767829 25859317))) (.spC (.spT (.spC (.spT (.lf 9691222 15857835) (.lf 11702608 19149193)) (.spT (.lf 9672349 15807269) (.lf 11679818 19092218))) (.lf 15721665 25736190)) (.spT (.spC (.spT (.lf 9653449 15759567) (.lf 11656995 19038097)) (.spT (.lf 9634631 15714831) (.lf 11634271 18986970))) (.lf 15675650 25605816)))) (.spC (.spC (.spT (.spC (.spT (.lf 9612133 15621485) (.lf 11607104 18931324)) (.spT (.lf 9557549 15568610) (.lf 11595889 18875251))) (.lf 15637437 25483509)) (.spT (.spC (.spT (.lf 9579435 15534353) (.lf 11567620 18832932)) (.spT (.lf 9515808 15473610) (.lf 11545246 18765809))) (.lf 15599316 25369145))) (.spC (.spT (.spC (.spT (.lf 9506380 15419218) (.lf 11533808 18708156)) (.spT (.lf 9487993 15380962) (.lf 11511498 18663537))) (.lf 15553719 25247572)) (.spT (.spC (.spT (.lf 9469480 15338524) (.lf 11489037 18614695)) (.spT (.lf 9406336 15244417) (.lf 11466771 18559031))) (.lf 15523370 25141351)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9389278 15208522) (.lf 11445976 18517125)) (.spT (.lf 9380171 15167324) (.lf 11434875 18472717))) (.lf 15480189 25025626)) (.spT (.spC (.spT (.lf 9357314 15118954) (.lf 11407012 18416293)) (.spT (.lf 9348230 15066782) (.lf 11395937 18360920))) (.lf 15442469 24920010))) (.spC (.spT (.spC (.spT (.lf 9325431 15025582) (.lf 11368145 18311687)) (.spT (.lf 9316369 14984585) (.lf 11357097 18267496))) (.lf 15404808 24799542)) (.spT (.spC (.spT (.lf 9298190 14942637) (.lf 11334937 18219142)) (.spT (.lf 9280101 14893881) (.lf 11312884 18164011))) (.lf 15374750 24694339)))) (.spC (.spC (.spT (.spC (.spT (.lf 9270878 14860564) (.lf 11301642 18127445)) (.spT (.lf 9252842 14817448) (.lf 11279654 18077973))) (.lf 15329589 24589119)) (.spT (.spC (.spT (.lf 9243788 14776526) (.lf 11268618 18033861)) (.spT (.lf 9225786 14738980) (.lf 11246673 17989971))) (.lf 15299677 24499384))) (.spC (.spT (.spC (.spT (.lf 9207820 14697495) (.lf 11224771 17942155)) (.spT (.lf 9198837 14656856) (.lf 11213820 17898351))) (.lf 15269883 24395088)) (.spT (.spC (.spT (.lf 9180888 14615294) (.lf 11191939 17850464)) (.spT (.lf 9162956 14566965) (.lf 11170080 17795816))) (.lf 15240088 24290806))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9154348 14538992) (.lf 11159586 17764809)) (.spT (.lf 9140932 14505557) (.lf 11143231 17726648))) (.lf 15203455 24195122)) (.spT (.spC (.spT (.lf 9127570 14462300) (.lf 11126942 17678682)) (.spT (.lf 9118647 14421937) (.lf 11116065 17635175))) (.lf 15166392 24098757))) (.spC (.spT (.spC (.spT (.lf 9100855 14384606) (.lf 11094376 17591574)) (.spT (.lf 9091950 14344322) (.lf 11083520 17548152))) (.lf 15136799 24009978)) (.spT (.spC (.spT (.lf 9078645 14316676) (.lf 11067300 17515817)) (.spT (.lf 8983374 14276450) (.lf 11056461 17472459))) (.lf 15114647 23913988)))) (.spC (.spC (.spT (.spC (.spT (.lf 9047564 14234104) (.lf 11029412 17422293)) (.spT (.lf 8952603 14204761) (.lf 11018588 17389822))) (.lf 15092467 23832722)) (.spT (.spC (.spT (.lf 8944285 14175386) (.lf 11008350 17357487)) (.spT (.lf 8926917 14133470) (.lf 10986975 17309393))) (.lf 15063018 23744376))) (.spC (.spT (.spC (.spT (.lf 8909499 14090716) (.lf 10965537 17260442)) (.spT (.lf 8900832 14061799) (.lf 10954870 17228441))) (.lf 15033627 23656202)) (.spT (.spC (.spT (.lf 8892114 14021379) (.lf 10944141 17184920)) (.spT (.lf 8874815 13952928) (.lf 10922849 17152982))) (.lf 15004293 23568201)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 36205214 64507938) (.lf 36205214 64507938)) (.spC (.lf 35436378 62620794) (.lf 35436378 62620794))) (.spC (.spC (.lf 34813221 61042148) (.lf 34813221 61042148)) (.spC (.lf 33875942 59435384) (.lf 33875942 59435384)))) (.spC (.spC (.spC (.lf 33438952 58078821) (.lf 33438952 58078821)) (.spC (.lf 33113670 56842751) (.lf 33113670 56842751))) (.spC (.spC (.lf 32793004 55751865) (.lf 32793004 55751865)) (.spC (.lf 32506185 54763932) (.lf 32506185 54763932))))) (.spC (.spC (.spC (.spC (.lf 32251059 53858166) (.lf 32251059 53858166)) (.spC (.lf 32062823 53042477) (.lf 32062823 53042477))) (.spC (.spC (.lf 31843581 52259993) (.lf 31843581 52259993)) (.spC (.lf 31688549 51546845) (.lf 31688549 51546845)))) (.spC (.spC (.spC (.lf 31566917 50932892) (.lf 31566917 50932892)) (.spC (.lf 31443849 50348319) (.lf 31443849 50348319))) (.spC (.spC (.lf 31352087 49827914) (.lf 31321470 49705445)) (.spC (.lf 31290912 49338516) (.spC (.lf 31260355 49216286) (.lf 31260355 49216286))))))) = true) :=
  ⟨c4_B12_sub_48, c4_B12_sub_49, c4_B12_sub_50⟩
