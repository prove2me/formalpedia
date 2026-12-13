-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B13_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:46:53.816531+00:00
-- url     : https://prove2.me/submissions/4ad8a966-1998-4548-a551-a1d98f01878b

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
import Definitions.hex_fe.hex_77.Def_YuHalf_Cert_Data_C4_B13_Base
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

private theorem c4_B13_sub_47_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10129489 17016752) (.lf 12117520 20424805)) (.spT (.lf 10109744 16958438) (.lf 12093899 20359847))) (.lf 16125198 27156760)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10089998 16899119) (.lf 12070278 20293884)) (.spT (.lf 10060495 16838459) (.lf 12034985 20223298))) (.lf 16062332 26999594)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p2 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10040944 16780213) (.lf 12011596 20158475)) (.spT (.lf 10021342 16722324) (.lf 11988147 20093991))) (.lf 16007645 26858940)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p3 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9908283 16665882) (.lf 11964719 20030959)) (.spT (.lf 9972455 16605635) (.lf 11929666 19960853))) (.lf 15952958 26702692)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p4 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9860249 16547402) (.lf 11906716 19896166)) (.spT (.lf 9840953 16489878) (.lf 11883415 19832089))) (.lf 15906689 26571849)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p5 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9831418 16441045) (.lf 11871901 19780018)) (.spT (.lf 9792939 16384416) (.lf 11825436 19710319))) (.lf 15860178 26424565)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p6 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9783404 16329735) (.lf 11813921 19652400)) (.spT (.lf 9764221 16266756) (.lf 11790757 19582907))) (.lf 15813667 26300627)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p7 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9738360 16214087) (.lf 11759529 19521455)) (.spT (.lf 9719432 16163375) (.lf 11736673 19464314))) (.lf 15767429 26161910)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p8 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9705285 16111102) (.lf 11719589 19407237)) (.spT (.lf 9676990 16063765) (.lf 11685422 19350290))) (.lf 15713877 26025139)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p9 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9662762 16002845) (.lf 11668240 19284538)) (.spT (.lf 9643962 15952477) (.lf 11645540 19227785))) (.lf 15660246 25902554)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p10 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9634471 15861145) (.lf 11634078 19178675)) (.spT (.lf 9606327 15859507) (.lf 11600093 19122034))) (.lf 15629600 25772412)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p11 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9592269 15759824) (.lf 11583118 19062822)) (.spT (.lf 9578239 15713827) (.lf 11566175 19011994))) (.lf 15583899 25642927)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p12 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9559576 15663161) (.lf 11543639 18954902)) (.spT (.lf 9531597 15571525) (.lf 11509852 18898592))) (.lf 15538360 25521410)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p13 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9523384 15533480) (.lf 11499936 18857680)) (.spT (.lf 9504964 15473179) (.lf 11477692 18790949))) (.lf 15508041 25400135)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p14 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9486364 15433604) (.lf 11455232 18744882)) (.spT (.lf 9387773 15381363) (.lf 11444143 18689436))) (.lf 15462711 25279303)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_47_p15 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9369456 15339348) (.lf 11421813 18640966)) (.spT (.lf 9351298 15301476) (.lf 11399677 18596695))) (.lf 15432540 25173704)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_47 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10129489 17016752) (.lf 12117520 20424805)) (.spT (.lf 10109744 16958438) (.lf 12093899 20359847))) (.lf 16125198 27156760)) (.spT (.spC (.spT (.lf 10089998 16899119) (.lf 12070278 20293884)) (.spT (.lf 10060495 16838459) (.lf 12034985 20223298))) (.lf 16062332 26999594))) (.spC (.spT (.spC (.spT (.lf 10040944 16780213) (.lf 12011596 20158475)) (.spT (.lf 10021342 16722324) (.lf 11988147 20093991))) (.lf 16007645 26858940)) (.spT (.spC (.spT (.lf 9908283 16665882) (.lf 11964719 20030959)) (.spT (.lf 9972455 16605635) (.lf 11929666 19960853))) (.lf 15952958 26702692)))) (.spC (.spC (.spT (.spC (.spT (.lf 9860249 16547402) (.lf 11906716 19896166)) (.spT (.lf 9840953 16489878) (.lf 11883415 19832089))) (.lf 15906689 26571849)) (.spT (.spC (.spT (.lf 9831418 16441045) (.lf 11871901 19780018)) (.spT (.lf 9792939 16384416) (.lf 11825436 19710319))) (.lf 15860178 26424565))) (.spC (.spT (.spC (.spT (.lf 9783404 16329735) (.lf 11813921 19652400)) (.spT (.lf 9764221 16266756) (.lf 11790757 19582907))) (.lf 15813667 26300627)) (.spT (.spC (.spT (.lf 9738360 16214087) (.lf 11759529 19521455)) (.spT (.lf 9719432 16163375) (.lf 11736673 19464314))) (.lf 15767429 26161910))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9705285 16111102) (.lf 11719589 19407237)) (.spT (.lf 9676990 16063765) (.lf 11685422 19350290))) (.lf 15713877 26025139)) (.spT (.spC (.spT (.lf 9662762 16002845) (.lf 11668240 19284538)) (.spT (.lf 9643962 15952477) (.lf 11645540 19227785))) (.lf 15660246 25902554))) (.spC (.spT (.spC (.spT (.lf 9634471 15861145) (.lf 11634078 19178675)) (.spT (.lf 9606327 15859507) (.lf 11600093 19122034))) (.lf 15629600 25772412)) (.spT (.spC (.spT (.lf 9592269 15759824) (.lf 11583118 19062822)) (.spT (.lf 9578239 15713827) (.lf 11566175 19011994))) (.lf 15583899 25642927)))) (.spC (.spC (.spT (.spC (.spT (.lf 9559576 15663161) (.lf 11543639 18954902)) (.spT (.lf 9531597 15571525) (.lf 11509852 18898592))) (.lf 15538360 25521410)) (.spT (.spC (.spT (.lf 9523384 15533480) (.lf 11499936 18857680)) (.spT (.lf 9504964 15473179) (.lf 11477692 18790949))) (.lf 15508041 25400135))) (.spC (.spT (.spC (.spT (.lf 9486364 15433604) (.lf 11455232 18744882)) (.spT (.lf 9387773 15381363) (.lf 11444143 18689436))) (.lf 15462711 25279303)) (.spT (.spC (.spT (.lf 9369456 15339348) (.lf 11421813 18640966)) (.spT (.lf 9351298 15301476) (.lf 11399677 18596695))) (.lf 15432540 25173704)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p0 c4_B13_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p2 c4_B13_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p4 c4_B13_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p6 c4_B13_sub_47_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p8 c4_B13_sub_47_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p10 c4_B13_sub_47_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p12 c4_B13_sub_47_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B13_sub_47_p14 c4_B13_sub_47_p15))))

private theorem c4_B13_sub_48_p0 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9342073 15249200) (.lf 11388432 18541169)) (.spT (.lf 9323969 15211439) (.lf 11366362 18497028))) (.lf 15387438 25054815)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p1 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9305775 15147588) (.lf 11344183 18426766)) (.spT (.lf 9287706 15109900) (.lf 11322156 18382711))) (.lf 15357414 24949730)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p2 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9278574 15067519) (.lf 11311024 18337112)) (.spT (.lf 9260558 15029942) (.lf 11289061 18293186))) (.lf 15312524 24830028)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p3 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9242488 14989497) (.lf 11267033 18246374)) (.spT (.lf 9233498 14937864) (.lf 11256073 18191573))) (.lf 15282645 24725454)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p4 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9215410 14891619) (.lf 11234024 18138954)) (.spT (.lf 9197481 14859688) (.lf 11212168 18100706))) (.lf 15237871 24620908)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p5 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9179535 14820278) (.lf 11190290 18054971)) (.spT (.lf 9170588 14779804) (.lf 11179384 18011344))) (.lf 15208139 24524278)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p6 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9161624 14731870) (.lf 11168456 17960252)) (.spT (.lf 9143765 14694622) (.lf 11146685 17916710))) (.lf 15178464 24427822)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p7 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9125923 14653412) (.lf 11124935 17869214)) (.spT (.lf 9112555 14620098) (.lf 11108639 17831189))) (.lf 15148848 24324164)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p8 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9103827 14574161) (.lf 11097998 17782177)) (.spT (.lf 9086046 14537076) (.lf 11076322 17738825))) (.lf 15112168 24221497)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p9 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9072742 14506038) (.lf 11060105 17703100)) (.spT (.lf 9063865 14465878) (.lf 11049283 17659812))) (.lf 15090041 24132992)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p10 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9055040 14418314) (.lf 11038524 17609138)) (.spT (.lf 9037319 14392156) (.lf 11016923 17576735))) (.lf 15060597 24037284)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p11 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9024107 14351641) (.lf 11000816 17531564)) (.spT (.lf 8967934 14275677) (.lf 10984646 17493835))) (.lf 15031211 23941778)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p12 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8954895 14232211) (.lf 10968676 17445690)) (.spT (.lf 8941720 14199283) (.lf 10952537 17408034))) (.lf 15001996 23854204)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p13 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8924273 14151781) (.lf 10931166 17354271)) (.spT (.lf 8872848 14122713) (.lf 10920428 17322057))) (.lf 14972723 23766387)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p14 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8864243 14082896) (.lf 10909837 17279137)) (.spT (.lf 8855535 14053885) (.lf 10899120 17246986))) (.lf 14943508 23678742)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B13_sub_48_p15 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8838256 14017279) (.lf 10877854 17204150)) (.spT (.lf 8829566 13945874) (.lf 10867158 17172062))) (.lf 14914350 23591268)) = true :=
  (evalC4Tree_of_params p_fn4_B13_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B13_sub_48 :
    evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9342073 15249200) (.lf 11388432 18541169)) (.spT (.lf 9323969 15211439) (.lf 11366362 18497028))) (.lf 15387438 25054815)) (.spT (.spC (.spT (.lf 9305775 15147588) (.lf 11344183 18426766)) (.spT (.lf 9287706 15109900) (.lf 11322156 18382711))) (.lf 15357414 24949730))) (.spC (.spT (.spC (.spT (.lf 9278574 15067519) (.lf 11311024 18337112)) (.spT (.lf 9260558 15029942) (.lf 11289061 18293186))) (.lf 15312524 24830028)) (.spT (.spC (.spT (.lf 9242488 14989497) (.lf 11267033 18246374)) (.spT (.lf 9233498 14937864) (.lf 11256073 18191573))) (.lf 15282645 24725454)))) (.spC (.spC (.spT (.spC (.spT (.lf 9215410 14891619) (.lf 11234024 18138954)) (.spT (.lf 9197481 14859688) (.lf 11212168 18100706))) (.lf 15237871 24620908)) (.spT (.spC (.spT (.lf 9179535 14820278) (.lf 11190290 18054971)) (.spT (.lf 9170588 14779804) (.lf 11179384 18011344))) (.lf 15208139 24524278))) (.spC (.spT (.spC (.spT (.lf 9161624 14731870) (.lf 11168456 17960252)) (.spT (.lf 9143765 14694622) (.lf 11146685 17916710))) (.lf 15178464 24427822)) (.spT (.spC (.spT (.lf 9125923 14653412) (.lf 11124935 17869214)) (.spT (.lf 9112555 14620098) (.lf 11108639 17831189))) (.lf 15148848 24324164))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9103827 14574161) (.lf 11097998 17782177)) (.spT (.lf 9086046 14537076) (.lf 11076322 17738825))) (.lf 15112168 24221497)) (.spT (.spC (.spT (.lf 9072742 14506038) (.lf 11060105 17703100)) (.spT (.lf 9063865 14465878) (.lf 11049283 17659812))) (.lf 15090041 24132992))) (.spC (.spT (.spC (.spT (.lf 9055040 14418314) (.lf 11038524 17609138)) (.spT (.lf 9037319 14392156) (.lf 11016923 17576735))) (.lf 15060597 24037284)) (.spT (.spC (.spT (.lf 9024107 14351641) (.lf 11000816 17531564)) (.spT (.lf 8967934 14275677) (.lf 10984646 17493835))) (.lf 15031211 23941778)))) (.spC (.spC (.spT (.spC (.spT (.lf 8954895 14232211) (.lf 10968676 17445690)) (.spT (.lf 8941720 14199283) (.lf 10952537 17408034))) (.lf 15001996 23854204)) (.spT (.spC (.spT (.lf 8924273 14151781) (.lf 10931166 17354271)) (.spT (.lf 8872848 14122713) (.lf 10920428 17322057))) (.lf 14972723 23766387))) (.spC (.spT (.spC (.spT (.lf 8864243 14082896) (.lf 10909837 17279137)) (.spT (.lf 8855535 14053885) (.lf 10899120 17246986))) (.lf 14943508 23678742)) (.spT (.spC (.spT (.lf 8838256 14017279) (.lf 10877854 17204150)) (.spT (.lf 8829566 13945874) (.lf 10867158 17172062))) (.lf 14914350 23591268)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p0 c4_B13_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p2 c4_B13_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p4 c4_B13_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p6 c4_B13_sub_48_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p8 c4_B13_sub_48_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p10 c4_B13_sub_48_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p12 c4_B13_sub_48_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B13_sub_48_p14 c4_B13_sub_48_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10129489 17016752) (.lf 12117520 20424805)) (.spT (.lf 10109744 16958438) (.lf 12093899 20359847))) (.lf 16125198 27156760)) (.spT (.spC (.spT (.lf 10089998 16899119) (.lf 12070278 20293884)) (.spT (.lf 10060495 16838459) (.lf 12034985 20223298))) (.lf 16062332 26999594))) (.spC (.spT (.spC (.spT (.lf 10040944 16780213) (.lf 12011596 20158475)) (.spT (.lf 10021342 16722324) (.lf 11988147 20093991))) (.lf 16007645 26858940)) (.spT (.spC (.spT (.lf 9908283 16665882) (.lf 11964719 20030959)) (.spT (.lf 9972455 16605635) (.lf 11929666 19960853))) (.lf 15952958 26702692)))) (.spC (.spC (.spT (.spC (.spT (.lf 9860249 16547402) (.lf 11906716 19896166)) (.spT (.lf 9840953 16489878) (.lf 11883415 19832089))) (.lf 15906689 26571849)) (.spT (.spC (.spT (.lf 9831418 16441045) (.lf 11871901 19780018)) (.spT (.lf 9792939 16384416) (.lf 11825436 19710319))) (.lf 15860178 26424565))) (.spC (.spT (.spC (.spT (.lf 9783404 16329735) (.lf 11813921 19652400)) (.spT (.lf 9764221 16266756) (.lf 11790757 19582907))) (.lf 15813667 26300627)) (.spT (.spC (.spT (.lf 9738360 16214087) (.lf 11759529 19521455)) (.spT (.lf 9719432 16163375) (.lf 11736673 19464314))) (.lf 15767429 26161910))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9705285 16111102) (.lf 11719589 19407237)) (.spT (.lf 9676990 16063765) (.lf 11685422 19350290))) (.lf 15713877 26025139)) (.spT (.spC (.spT (.lf 9662762 16002845) (.lf 11668240 19284538)) (.spT (.lf 9643962 15952477) (.lf 11645540 19227785))) (.lf 15660246 25902554))) (.spC (.spT (.spC (.spT (.lf 9634471 15861145) (.lf 11634078 19178675)) (.spT (.lf 9606327 15859507) (.lf 11600093 19122034))) (.lf 15629600 25772412)) (.spT (.spC (.spT (.lf 9592269 15759824) (.lf 11583118 19062822)) (.spT (.lf 9578239 15713827) (.lf 11566175 19011994))) (.lf 15583899 25642927)))) (.spC (.spC (.spT (.spC (.spT (.lf 9559576 15663161) (.lf 11543639 18954902)) (.spT (.lf 9531597 15571525) (.lf 11509852 18898592))) (.lf 15538360 25521410)) (.spT (.spC (.spT (.lf 9523384 15533480) (.lf 11499936 18857680)) (.spT (.lf 9504964 15473179) (.lf 11477692 18790949))) (.lf 15508041 25400135))) (.spC (.spT (.spC (.spT (.lf 9486364 15433604) (.lf 11455232 18744882)) (.spT (.lf 9387773 15381363) (.lf 11444143 18689436))) (.lf 15462711 25279303)) (.spT (.spC (.spT (.lf 9369456 15339348) (.lf 11421813 18640966)) (.spT (.lf 9351298 15301476) (.lf 11399677 18596695))) (.lf 15432540 25173704)))))) = true) ∧
    (evalC4Tree fn4_B13_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9342073 15249200) (.lf 11388432 18541169)) (.spT (.lf 9323969 15211439) (.lf 11366362 18497028))) (.lf 15387438 25054815)) (.spT (.spC (.spT (.lf 9305775 15147588) (.lf 11344183 18426766)) (.spT (.lf 9287706 15109900) (.lf 11322156 18382711))) (.lf 15357414 24949730))) (.spC (.spT (.spC (.spT (.lf 9278574 15067519) (.lf 11311024 18337112)) (.spT (.lf 9260558 15029942) (.lf 11289061 18293186))) (.lf 15312524 24830028)) (.spT (.spC (.spT (.lf 9242488 14989497) (.lf 11267033 18246374)) (.spT (.lf 9233498 14937864) (.lf 11256073 18191573))) (.lf 15282645 24725454)))) (.spC (.spC (.spT (.spC (.spT (.lf 9215410 14891619) (.lf 11234024 18138954)) (.spT (.lf 9197481 14859688) (.lf 11212168 18100706))) (.lf 15237871 24620908)) (.spT (.spC (.spT (.lf 9179535 14820278) (.lf 11190290 18054971)) (.spT (.lf 9170588 14779804) (.lf 11179384 18011344))) (.lf 15208139 24524278))) (.spC (.spT (.spC (.spT (.lf 9161624 14731870) (.lf 11168456 17960252)) (.spT (.lf 9143765 14694622) (.lf 11146685 17916710))) (.lf 15178464 24427822)) (.spT (.spC (.spT (.lf 9125923 14653412) (.lf 11124935 17869214)) (.spT (.lf 9112555 14620098) (.lf 11108639 17831189))) (.lf 15148848 24324164))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9103827 14574161) (.lf 11097998 17782177)) (.spT (.lf 9086046 14537076) (.lf 11076322 17738825))) (.lf 15112168 24221497)) (.spT (.spC (.spT (.lf 9072742 14506038) (.lf 11060105 17703100)) (.spT (.lf 9063865 14465878) (.lf 11049283 17659812))) (.lf 15090041 24132992))) (.spC (.spT (.spC (.spT (.lf 9055040 14418314) (.lf 11038524 17609138)) (.spT (.lf 9037319 14392156) (.lf 11016923 17576735))) (.lf 15060597 24037284)) (.spT (.spC (.spT (.lf 9024107 14351641) (.lf 11000816 17531564)) (.spT (.lf 8967934 14275677) (.lf 10984646 17493835))) (.lf 15031211 23941778)))) (.spC (.spC (.spT (.spC (.spT (.lf 8954895 14232211) (.lf 10968676 17445690)) (.spT (.lf 8941720 14199283) (.lf 10952537 17408034))) (.lf 15001996 23854204)) (.spT (.spC (.spT (.lf 8924273 14151781) (.lf 10931166 17354271)) (.spT (.lf 8872848 14122713) (.lf 10920428 17322057))) (.lf 14972723 23766387))) (.spC (.spT (.spC (.spT (.lf 8864243 14082896) (.lf 10909837 17279137)) (.spT (.lf 8855535 14053885) (.lf 10899120 17246986))) (.lf 14943508 23678742)) (.spT (.spC (.spT (.lf 8838256 14017279) (.lf 10877854 17204150)) (.spT (.lf 8829566 13945874) (.lf 10867158 17172062))) (.lf 14914350 23591268)))))) = true) :=
  ⟨c4_B13_sub_47, c4_B13_sub_48⟩
