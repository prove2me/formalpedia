-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B9_P01_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:16:09.826511+00:00
-- url     : https://prove2.me/submissions/2681045a-364d-4df2-b189-9cf28af837b6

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

private theorem c4_B9_sub_49_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10717844 16843559) (.lf 12881540 20214899)) (.spT (.lf 10691753 16782780) (.lf 12850182 20145914))) (.lf 17125215 26879351)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10665663 16723272) (.lf 12818825 20078199)) (.spT (.lf 10689626 16668977) (.lf 12787590 20015729))) (.lf 17058450 26745821)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p2 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10618950 16611982) (.lf 12762681 19952215)) (.spT (.lf 10593037 16545388) (.lf 12731537 19877470))) (.lf 17008603 26596200)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p3 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10572395 16500092) (.lf 12706729 19825681)) (.spT (.lf 10546571 16446140) (.lf 12675691 19763606))) (.lf 16950582 26447002)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p4 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10525951 16388477) (.lf 12650908 19699457)) (.spT (.lf 10500215 16334710) (.lf 12619977 19637594))) (.lf 16892623 26298138)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p5 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10476249 16279176) (.lf 12591172 19574522)) (.spT (.lf 10455827 16230375) (.lf 12566628 19519297))) (.lf 16843229 26182886)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p6 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10410909 16157719) (.lf 12542084 19464714)) (.spT (.lf 10390615 16103044) (.lf 12517635 19403592))) (.lf 16777563 26035090)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p7 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10366348 16051239) (.lf 12488400 19344079)) (.spT (.lf 10346219 15997010) (.lf 12464151 19283456))) (.lf 16728458 25912327)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p8 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10298634 15937981) (.lf 12436087 19217027)) (.spT (.lf 10278401 15871316) (.lf 12411654 19168162))) (.lf 16679179 25781196)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p9 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10258390 15826712) (.lf 12387490 19117139)) (.spT (.lf 10243252 15776729) (.lf 12369210 19062300))) (.lf 16638518 25659213)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p10 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10218360 15726208) (.lf 12339151 19003795)) (.spT (.lf 10198245 15684081) (.lf 12314861 18955216))) (.lf 16581746 25529619)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p11 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10157574 15611111) (.lf 12294747 18900916)) (.spT (.lf 10132823 15559211) (.lf 12264789 18841000))) (.lf 16533262 25416489)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p12 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10117953 15518242) (.lf 12246789 18795215)) (.spT (.lf 10074338 15488768) (.lf 12222893 18735474))) (.lf 16484839 25303652)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p13 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10054678 15398568) (.lf 12199041 18686591)) (.spT (.lf 10035030 15351358) (.lf 12175203 18632955))) (.lf 16444632 25191073)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p14 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10020424 15306061) (.lf 12157481 18582882)) (.spT (.lf 10000833 15264930) (.lf 12133713 18535345))) (.lf 16396618 25071000)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_49_p15 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9977790 15222283) (.lf 12105755 18485162)) (.spT (.lf 9968122 15178523) (.lf 12094024 18438240))) (.lf 16356646 24967072)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_49 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10717844 16843559) (.lf 12881540 20214899)) (.spT (.lf 10691753 16782780) (.lf 12850182 20145914))) (.lf 17125215 26879351)) (.spT (.spC (.spT (.lf 10665663 16723272) (.lf 12818825 20078199)) (.spT (.lf 10689626 16668977) (.lf 12787590 20015729))) (.lf 17058450 26745821))) (.spC (.spT (.spC (.spT (.lf 10618950 16611982) (.lf 12762681 19952215)) (.spT (.lf 10593037 16545388) (.lf 12731537 19877470))) (.lf 17008603 26596200)) (.spT (.spC (.spT (.lf 10572395 16500092) (.lf 12706729 19825681)) (.spT (.lf 10546571 16446140) (.lf 12675691 19763606))) (.lf 16950582 26447002)))) (.spC (.spC (.spT (.spC (.spT (.lf 10525951 16388477) (.lf 12650908 19699457)) (.spT (.lf 10500215 16334710) (.lf 12619977 19637594))) (.lf 16892623 26298138)) (.spT (.spC (.spT (.lf 10476249 16279176) (.lf 12591172 19574522)) (.spT (.lf 10455827 16230375) (.lf 12566628 19519297))) (.lf 16843229 26182886))) (.spC (.spT (.spC (.spT (.lf 10410909 16157719) (.lf 12542084 19464714)) (.spT (.lf 10390615 16103044) (.lf 12517635 19403592))) (.lf 16777563 26035090)) (.spT (.spC (.spT (.lf 10366348 16051239) (.lf 12488400 19344079)) (.spT (.lf 10346219 15997010) (.lf 12464151 19283456))) (.lf 16728458 25912327))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10298634 15937981) (.lf 12436087 19217027)) (.spT (.lf 10278401 15871316) (.lf 12411654 19168162))) (.lf 16679179 25781196)) (.spT (.spC (.spT (.lf 10258390 15826712) (.lf 12387490 19117139)) (.spT (.lf 10243252 15776729) (.lf 12369210 19062300))) (.lf 16638518 25659213))) (.spC (.spT (.spC (.spT (.lf 10218360 15726208) (.lf 12339151 19003795)) (.spT (.lf 10198245 15684081) (.lf 12314861 18955216))) (.lf 16581746 25529619)) (.spT (.spC (.spT (.lf 10157574 15611111) (.lf 12294747 18900916)) (.spT (.lf 10132823 15559211) (.lf 12264789 18841000))) (.lf 16533262 25416489)))) (.spC (.spC (.spT (.spC (.spT (.lf 10117953 15518242) (.lf 12246789 18795215)) (.spT (.lf 10074338 15488768) (.lf 12222893 18735474))) (.lf 16484839 25303652)) (.spT (.spC (.spT (.lf 10054678 15398568) (.lf 12199041 18686591)) (.spT (.lf 10035030 15351358) (.lf 12175203 18632955))) (.lf 16444632 25191073))) (.spC (.spT (.spC (.spT (.lf 10020424 15306061) (.lf 12157481 18582882)) (.spT (.lf 10000833 15264930) (.lf 12133713 18535345))) (.lf 16396618 25071000)) (.spT (.spC (.spT (.lf 9977790 15222283) (.lf 12105755 18485162)) (.spT (.lf 9968122 15178523) (.lf 12094024 18438240))) (.lf 16356646 24967072)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p0 c4_B9_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p2 c4_B9_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p4 c4_B9_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p6 c4_B9_sub_49_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p8 c4_B9_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p10 c4_B9_sub_49_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p12 c4_B9_sub_49_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B9_sub_49_p14 c4_B9_sub_49_p15))))

private theorem c4_B9_sub_50_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9945097 15132779) (.lf 12066089 18384967)) (.spT (.lf 9883570 15037805) (.lf 12048543 18332328))) (.lf 16310954 24842922)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9864304 14996557) (.lf 12025056 18284658)) (.spT (.lf 9845150 14956242) (.lf 12001707 18237959))) (.lf 16279159 24747536)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p2 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9835442 14914020) (.lf 11989872 18192501)) (.spT (.lf 9816344 14873824) (.lf 11966591 18145939))) (.lf 16231528 24636469)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p3 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9797190 14879366) (.lf 11943242 18098443)) (.spT (.lf 9778130 14839157) (.lf 11920006 18051971))) (.lf 16199857 24541456)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p4 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9768422 14796887) (.lf 11908171 18006511)) (.spT (.lf 9749417 14756796) (.lf 11885004 17960176))) (.lf 16152287 24430604)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p5 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩ ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9730412 14682335) (.lf 11861836 17925806)) (.spT (.lf 9716187 14635051) (.lf 11844494 17873780))) (.lf 16120802 24336147)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p6 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩ ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9701942 14593252) (.lf 11827130 17827233)) (.spT (.lf 9683030 14559211) (.lf 11804075 17786887))) (.lf 16073634 24241873)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p7 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9650542 14521135) (.lf 11792548 17745660)) (.spT (.lf 9631712 14481407) (.lf 11769538 17699640))) (.lf 16042271 24147783)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p8 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9613079 14440873) (.lf 11746769 17652881)) (.spT (.lf 9580761 14409565) (.lf 11735287 17618433))) (.lf 16011237 24054101)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p9 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩ ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9562085 14380574) (.lf 11712411 17583186)) (.spT (.lf 9543373 14341000) (.lf 11689490 17537345))) (.lf 15980026 23960468)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p10 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9534108 14303756) (.lf 11678142 17496998)) (.spT (.lf 9524779 14261174) (.lf 11666715 17451291))) (.lf 15933270 23867048)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p11 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9510840 14231738) (.lf 11649642 17417187)) (.spT (.lf 9492210 14192338) (.lf 11626822 17371547))) (.lf 20136034 30252744)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p12 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9478335 14153693) (.lf 11609826 17328255)) (.spT (.lf 9459750 14125771) (.lf 11587062 17294108))) (.lf 20086888 30143865)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p13 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9459822 14090696) (.lf 11587151 17259057)) (.spT (.lf 9441273 14051468) (.lf 11564431 17213617))) (.lf 20047656 30038277)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p14 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9422887 14015521) (.lf 11541910 17171512)) (.spT (.lf 9368590 13939567) (.lf 11530572 17137499))) (.lf 20008615 29948522)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_50_p15 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9364078 13907301) (.lf 11525019 17103693)) (.spT (.lf 9345681 13868296) (.lf 11502377 17058408))) (.lf 19979334 29862004)) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_50 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9945097 15132779) (.lf 12066089 18384967)) (.spT (.lf 9883570 15037805) (.lf 12048543 18332328))) (.lf 16310954 24842922)) (.spT (.spC (.spT (.lf 9864304 14996557) (.lf 12025056 18284658)) (.spT (.lf 9845150 14956242) (.lf 12001707 18237959))) (.lf 16279159 24747536))) (.spC (.spT (.spC (.spT (.lf 9835442 14914020) (.lf 11989872 18192501)) (.spT (.lf 9816344 14873824) (.lf 11966591 18145939))) (.lf 16231528 24636469)) (.spT (.spC (.spT (.lf 9797190 14879366) (.lf 11943242 18098443)) (.spT (.lf 9778130 14839157) (.lf 11920006 18051971))) (.lf 16199857 24541456)))) (.spC (.spC (.spT (.spC (.spT (.lf 9768422 14796887) (.lf 11908171 18006511)) (.spT (.lf 9749417 14756796) (.lf 11885004 17960176))) (.lf 16152287 24430604)) (.spT (.spC (.spT (.lf 9730412 14682335) (.lf 11861836 17925806)) (.spT (.lf 9716187 14635051) (.lf 11844494 17873780))) (.lf 16120802 24336147))) (.spC (.spT (.spC (.spT (.lf 9701942 14593252) (.lf 11827130 17827233)) (.spT (.lf 9683030 14559211) (.lf 11804075 17786887))) (.lf 16073634 24241873)) (.spT (.spC (.spT (.lf 9650542 14521135) (.lf 11792548 17745660)) (.spT (.lf 9631712 14481407) (.lf 11769538 17699640))) (.lf 16042271 24147783))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9613079 14440873) (.lf 11746769 17652881)) (.spT (.lf 9580761 14409565) (.lf 11735287 17618433))) (.lf 16011237 24054101)) (.spT (.spC (.spT (.lf 9562085 14380574) (.lf 11712411 17583186)) (.spT (.lf 9543373 14341000) (.lf 11689490 17537345))) (.lf 15980026 23960468))) (.spC (.spT (.spC (.spT (.lf 9534108 14303756) (.lf 11678142 17496998)) (.spT (.lf 9524779 14261174) (.lf 11666715 17451291))) (.lf 15933270 23867048)) (.spT (.spC (.spT (.lf 9510840 14231738) (.lf 11649642 17417187)) (.spT (.lf 9492210 14192338) (.lf 11626822 17371547))) (.lf 20136034 30252744)))) (.spC (.spC (.spT (.spC (.spT (.lf 9478335 14153693) (.lf 11609826 17328255)) (.spT (.lf 9459750 14125771) (.lf 11587062 17294108))) (.lf 20086888 30143865)) (.spT (.spC (.spT (.lf 9459822 14090696) (.lf 11587151 17259057)) (.spT (.lf 9441273 14051468) (.lf 11564431 17213617))) (.lf 20047656 30038277))) (.spC (.spT (.spC (.spT (.lf 9422887 14015521) (.lf 11541910 17171512)) (.spT (.lf 9368590 13939567) (.lf 11530572 17137499))) (.lf 20008615 29948522)) (.spT (.spC (.spT (.lf 9364078 13907301) (.lf 11525019 17103693)) (.spT (.lf 9345681 13868296) (.lf 11502377 17058408))) (.lf 19979334 29862004)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p0 c4_B9_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p2 c4_B9_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216796223892085123991415554048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216718852639629787724234358784, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p4 c4_B9_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216873595144540460258596749312, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p6 c4_B9_sub_50_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217028337649451132792959139840, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p8 c4_B9_sub_50_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p10 c4_B9_sub_50_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p12 c4_B9_sub_50_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) c4_B9_sub_50_p14 c4_B9_sub_50_p15))))

private theorem c4_B9_sub_51_p0 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 39022647 63465182) (.lf 39022647 63465182)) (.spC (.lf 38267857 61729165) (.lf 38267857 61729165))) (.spC (.spC (.lf 37010544 60036197) (.lf 37010544 60036197)) (.spC (.lf 36014106 58826237) (.lf 36014106 58826237)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_51_p1 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 35444894 57421819) (.lf 35444894 57421819)) (.spC (.lf 35031943 56251794) (.lf 35031943 56251794))) (.spC (.spC (.lf 34693133 55234831) (.lf 34693133 55234831)) (.spC (.lf 34355651 54256133) (.lf 34355651 54256133)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_51_p2 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34046882 53388109) (.lf 34046882 53388109)) (.spC (.lf 33848165 52593240) (.lf 33848165 52593240))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_51_p3 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33617997 51871735) (.lf 33552337 51674754)) (.spC (.lf 33421783 51217688) (.spC (.lf 33356506 51021857) (.lf 33356506 51021857)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_51_p4 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33293308 50768555) (.lf 33293308 50768555)) (.spC (.lf 33228345 50476223) (.lf 33228345 50476223))) (.spC (.spC (.lf 33147332 50184462) (.lf 33147332 50184462)) (.spC (.lf 33098800 49925624) (.lf 33098800 49925624)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_51_p5 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 33034374 49667635) (.lf 33018244 49603115)) (.spC (.lf 32986031 49425920) (.spT (.lf 28719895 42922056) (.lf 32969924 49361495)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B9_sub_51_p6 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 28705824 42812364) (.lf 32953770 49248647)) (.spT (.lf 28677804 42689983) (.lf 32921605 49119984))) (.spC (.spT (.lf 28663815 42709242) (.lf 32905545 49007569)) (.spT (.lf 28649826 42487485) (.lf 32889486 48911213)))) = true :=
  (evalC4Tree_of_params p_fn4_B9_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B9_sub_51 :
    evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39022647 63465182) (.lf 39022647 63465182)) (.spC (.lf 38267857 61729165) (.lf 38267857 61729165))) (.spC (.spC (.lf 37010544 60036197) (.lf 37010544 60036197)) (.spC (.lf 36014106 58826237) (.lf 36014106 58826237)))) (.spC (.spC (.spC (.lf 35444894 57421819) (.lf 35444894 57421819)) (.spC (.lf 35031943 56251794) (.lf 35031943 56251794))) (.spC (.spC (.lf 34693133 55234831) (.lf 34693133 55234831)) (.spC (.lf 34355651 54256133) (.lf 34355651 54256133))))) (.spC (.spC (.spC (.spC (.lf 34046882 53388109) (.lf 34046882 53388109)) (.spC (.lf 33848165 52593240) (.lf 33848165 52593240))) (.spC (.spC (.lf 33617997 51871735) (.lf 33552337 51674754)) (.spC (.lf 33421783 51217688) (.spC (.lf 33356506 51021857) (.lf 33356506 51021857))))) (.spC (.spC (.spC (.spC (.lf 33293308 50768555) (.lf 33293308 50768555)) (.spC (.lf 33228345 50476223) (.lf 33228345 50476223))) (.spC (.spC (.lf 33147332 50184462) (.lf 33147332 50184462)) (.spC (.lf 33098800 49925624) (.lf 33098800 49925624)))) (.spC (.spC (.spC (.lf 33034374 49667635) (.lf 33018244 49603115)) (.spC (.lf 32986031 49425920) (.spT (.lf 28719895 42922056) (.lf 32969924 49361495)))) (.spC (.spC (.spT (.lf 28705824 42812364) (.lf 32953770 49248647)) (.spT (.lf 28677804 42689983) (.lf 32921605 49119984))) (.spC (.spT (.lf 28663815 42709242) (.lf 32905545 49007569)) (.spT (.lf 28649826 42487485) (.lf 32889486 48911213)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩) (by decide +kernel) c4_B9_sub_51_p0 c4_B9_sub_51_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) c4_B9_sub_51_p2 c4_B9_sub_51_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216950966396995796525777944576, 0, true⟩) (by decide +kernel) c4_B9_sub_51_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩) (by decide +kernel) c4_B9_sub_51_p5 c4_B9_sub_51_p6))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10717844 16843559) (.lf 12881540 20214899)) (.spT (.lf 10691753 16782780) (.lf 12850182 20145914))) (.lf 17125215 26879351)) (.spT (.spC (.spT (.lf 10665663 16723272) (.lf 12818825 20078199)) (.spT (.lf 10689626 16668977) (.lf 12787590 20015729))) (.lf 17058450 26745821))) (.spC (.spT (.spC (.spT (.lf 10618950 16611982) (.lf 12762681 19952215)) (.spT (.lf 10593037 16545388) (.lf 12731537 19877470))) (.lf 17008603 26596200)) (.spT (.spC (.spT (.lf 10572395 16500092) (.lf 12706729 19825681)) (.spT (.lf 10546571 16446140) (.lf 12675691 19763606))) (.lf 16950582 26447002)))) (.spC (.spC (.spT (.spC (.spT (.lf 10525951 16388477) (.lf 12650908 19699457)) (.spT (.lf 10500215 16334710) (.lf 12619977 19637594))) (.lf 16892623 26298138)) (.spT (.spC (.spT (.lf 10476249 16279176) (.lf 12591172 19574522)) (.spT (.lf 10455827 16230375) (.lf 12566628 19519297))) (.lf 16843229 26182886))) (.spC (.spT (.spC (.spT (.lf 10410909 16157719) (.lf 12542084 19464714)) (.spT (.lf 10390615 16103044) (.lf 12517635 19403592))) (.lf 16777563 26035090)) (.spT (.spC (.spT (.lf 10366348 16051239) (.lf 12488400 19344079)) (.spT (.lf 10346219 15997010) (.lf 12464151 19283456))) (.lf 16728458 25912327))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10298634 15937981) (.lf 12436087 19217027)) (.spT (.lf 10278401 15871316) (.lf 12411654 19168162))) (.lf 16679179 25781196)) (.spT (.spC (.spT (.lf 10258390 15826712) (.lf 12387490 19117139)) (.spT (.lf 10243252 15776729) (.lf 12369210 19062300))) (.lf 16638518 25659213))) (.spC (.spT (.spC (.spT (.lf 10218360 15726208) (.lf 12339151 19003795)) (.spT (.lf 10198245 15684081) (.lf 12314861 18955216))) (.lf 16581746 25529619)) (.spT (.spC (.spT (.lf 10157574 15611111) (.lf 12294747 18900916)) (.spT (.lf 10132823 15559211) (.lf 12264789 18841000))) (.lf 16533262 25416489)))) (.spC (.spC (.spT (.spC (.spT (.lf 10117953 15518242) (.lf 12246789 18795215)) (.spT (.lf 10074338 15488768) (.lf 12222893 18735474))) (.lf 16484839 25303652)) (.spT (.spC (.spT (.lf 10054678 15398568) (.lf 12199041 18686591)) (.spT (.lf 10035030 15351358) (.lf 12175203 18632955))) (.lf 16444632 25191073))) (.spC (.spT (.spC (.spT (.lf 10020424 15306061) (.lf 12157481 18582882)) (.spT (.lf 10000833 15264930) (.lf 12133713 18535345))) (.lf 16396618 25071000)) (.spT (.spC (.spT (.lf 9977790 15222283) (.lf 12105755 18485162)) (.spT (.lf 9968122 15178523) (.lf 12094024 18438240))) (.lf 16356646 24967072)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9945097 15132779) (.lf 12066089 18384967)) (.spT (.lf 9883570 15037805) (.lf 12048543 18332328))) (.lf 16310954 24842922)) (.spT (.spC (.spT (.lf 9864304 14996557) (.lf 12025056 18284658)) (.spT (.lf 9845150 14956242) (.lf 12001707 18237959))) (.lf 16279159 24747536))) (.spC (.spT (.spC (.spT (.lf 9835442 14914020) (.lf 11989872 18192501)) (.spT (.lf 9816344 14873824) (.lf 11966591 18145939))) (.lf 16231528 24636469)) (.spT (.spC (.spT (.lf 9797190 14879366) (.lf 11943242 18098443)) (.spT (.lf 9778130 14839157) (.lf 11920006 18051971))) (.lf 16199857 24541456)))) (.spC (.spC (.spT (.spC (.spT (.lf 9768422 14796887) (.lf 11908171 18006511)) (.spT (.lf 9749417 14756796) (.lf 11885004 17960176))) (.lf 16152287 24430604)) (.spT (.spC (.spT (.lf 9730412 14682335) (.lf 11861836 17925806)) (.spT (.lf 9716187 14635051) (.lf 11844494 17873780))) (.lf 16120802 24336147))) (.spC (.spT (.spC (.spT (.lf 9701942 14593252) (.lf 11827130 17827233)) (.spT (.lf 9683030 14559211) (.lf 11804075 17786887))) (.lf 16073634 24241873)) (.spT (.spC (.spT (.lf 9650542 14521135) (.lf 11792548 17745660)) (.spT (.lf 9631712 14481407) (.lf 11769538 17699640))) (.lf 16042271 24147783))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9613079 14440873) (.lf 11746769 17652881)) (.spT (.lf 9580761 14409565) (.lf 11735287 17618433))) (.lf 16011237 24054101)) (.spT (.spC (.spT (.lf 9562085 14380574) (.lf 11712411 17583186)) (.spT (.lf 9543373 14341000) (.lf 11689490 17537345))) (.lf 15980026 23960468))) (.spC (.spT (.spC (.spT (.lf 9534108 14303756) (.lf 11678142 17496998)) (.spT (.lf 9524779 14261174) (.lf 11666715 17451291))) (.lf 15933270 23867048)) (.spT (.spC (.spT (.lf 9510840 14231738) (.lf 11649642 17417187)) (.spT (.lf 9492210 14192338) (.lf 11626822 17371547))) (.lf 20136034 30252744)))) (.spC (.spC (.spT (.spC (.spT (.lf 9478335 14153693) (.lf 11609826 17328255)) (.spT (.lf 9459750 14125771) (.lf 11587062 17294108))) (.lf 20086888 30143865)) (.spT (.spC (.spT (.lf 9459822 14090696) (.lf 11587151 17259057)) (.spT (.lf 9441273 14051468) (.lf 11564431 17213617))) (.lf 20047656 30038277))) (.spC (.spT (.spC (.spT (.lf 9422887 14015521) (.lf 11541910 17171512)) (.spT (.lf 9368590 13939567) (.lf 11530572 17137499))) (.lf 20008615 29948522)) (.spT (.spC (.spT (.lf 9364078 13907301) (.lf 11525019 17103693)) (.spT (.lf 9345681 13868296) (.lf 11502377 17058408))) (.lf 19979334 29862004)))))) = true) ∧
    (evalC4Tree fn4_B9_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.lf 39022647 63465182) (.lf 39022647 63465182)) (.spC (.lf 38267857 61729165) (.lf 38267857 61729165))) (.spC (.spC (.lf 37010544 60036197) (.lf 37010544 60036197)) (.spC (.lf 36014106 58826237) (.lf 36014106 58826237)))) (.spC (.spC (.spC (.lf 35444894 57421819) (.lf 35444894 57421819)) (.spC (.lf 35031943 56251794) (.lf 35031943 56251794))) (.spC (.spC (.lf 34693133 55234831) (.lf 34693133 55234831)) (.spC (.lf 34355651 54256133) (.lf 34355651 54256133))))) (.spC (.spC (.spC (.spC (.lf 34046882 53388109) (.lf 34046882 53388109)) (.spC (.lf 33848165 52593240) (.lf 33848165 52593240))) (.spC (.spC (.lf 33617997 51871735) (.lf 33552337 51674754)) (.spC (.lf 33421783 51217688) (.spC (.lf 33356506 51021857) (.lf 33356506 51021857))))) (.spC (.spC (.spC (.spC (.lf 33293308 50768555) (.lf 33293308 50768555)) (.spC (.lf 33228345 50476223) (.lf 33228345 50476223))) (.spC (.spC (.lf 33147332 50184462) (.lf 33147332 50184462)) (.spC (.lf 33098800 49925624) (.lf 33098800 49925624)))) (.spC (.spC (.spC (.lf 33034374 49667635) (.lf 33018244 49603115)) (.spC (.lf 32986031 49425920) (.spT (.lf 28719895 42922056) (.lf 32969924 49361495)))) (.spC (.spC (.spT (.lf 28705824 42812364) (.lf 32953770 49248647)) (.spT (.lf 28677804 42689983) (.lf 32921605 49119984))) (.spC (.spT (.lf 28663815 42709242) (.lf 32905545 49007569)) (.spT (.lf 28649826 42487485) (.lf 32889486 48911213)))))))) = true) :=
  ⟨c4_B9_sub_49, c4_B9_sub_50, c4_B9_sub_51⟩
