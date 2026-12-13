-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P01_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:49.8563+00:00
-- url     : https://prove2.me/submissions/551de2d7-089d-4076-9803-b108b4df5ed9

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

private theorem c4_B11_sub_48_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11288849 19374358) (.lf 13379376 22928255)) (.spT (.lf 11255776 19280243) (.lf 13340179 22823728))) (.lf 17475104 29936055)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11217379 19196587) (.lf 13294672 22727984)) (.spT (.lf 11178982 19104658) (.lf 13249164 22623967))) (.lf 17389943 29714636)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p2 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11157414 19020737) (.lf 13223602 22533256)) (.spT (.lf 11113745 18943912) (.lf 13171846 22442683))) (.lf 17305443 29511836)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p3 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11086523 18857268) (.lf 13139583 22347469)) (.spT (.lf 11054263 18778212) (.lf 13101349 22258258))) (.lf 17221108 29292566)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p4 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11022031 18685547) (.lf 13063148 22155445)) (.spT (.lf 10989928 18619557) (.lf 13025100 22079349))) (.lf 17137554 29092211)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p5 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10957742 18536461) (.lf 12986953 21986120)) (.spT (.lf 10925764 18458095) (.lf 12949054 21897688))) (.lf 17070741 28908475)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p6 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10848558 18334366) (.lf 12917353 21815996)) (.spT (.lf 10822163 18254835) (.lf 12885924 21727995))) (.lf 16987517 28692031)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p7 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10790488 18185159) (.lf 12848209 21648153)) (.spT (.lf 10758937 18107627) (.lf 12810641 21560495))) (.lf 16921289 28509904)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p8 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10733046 18037681) (.lf 12779812 21482239)) (.spT (.lf 10657055 17921441) (.lf 12748627 21407394))) (.lf 16855852 28329929)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p9 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10625935 17846384) (.lf 12711399 21322157)) (.spT (.lf 10605161 17821970) (.lf 12686548 21241391))) (.lf 16790201 28149389)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p10 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10574161 17753730) (.lf 12649464 21163156)) (.spT (.lf 10597612 17687872) (.lf 12618551 21088966))) (.lf 16708393 27969488)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p11 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10571812 17617743) (.lf 12587832 21010557)) (.spT (.lf 10540779 17547642) (.lf 12550881 20930497))) (.lf 16643253 27790353)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p12 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10471358 17431150) (.lf 12526484 20856360)) (.spT (.lf 10440590 17379870) (.lf 12489678 20795016))) (.lf 16578363 27628126)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p13 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10413999 17307045) (.lf 12457867 20713493)) (.spT (.lf 10393777 17241089) (.lf 12433677 20640923))) (.lf 16513730 27466544)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p14 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10373556 17172521) (.lf 12409487 20565740)) (.spT (.lf 10343283 17109994) (.lf 12373273 20493311))) (.lf 16481602 27305653)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_48_p15 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10323002 17051206) (.lf 12349012 20427889)) (.spT (.lf 10297898 16993348) (.lf 12318981 20361819))) (.lf 16401282 27128950)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_48 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11288849 19374358) (.lf 13379376 22928255)) (.spT (.lf 11255776 19280243) (.lf 13340179 22823728))) (.lf 17475104 29936055)) (.spT (.spC (.spT (.lf 11217379 19196587) (.lf 13294672 22727984)) (.spT (.lf 11178982 19104658) (.lf 13249164 22623967))) (.lf 17389943 29714636))) (.spC (.spT (.spC (.spT (.lf 11157414 19020737) (.lf 13223602 22533256)) (.spT (.lf 11113745 18943912) (.lf 13171846 22442683))) (.lf 17305443 29511836)) (.spT (.spC (.spT (.lf 11086523 18857268) (.lf 13139583 22347469)) (.spT (.lf 11054263 18778212) (.lf 13101349 22258258))) (.lf 17221108 29292566)))) (.spC (.spC (.spT (.spC (.spT (.lf 11022031 18685547) (.lf 13063148 22155445)) (.spT (.lf 10989928 18619557) (.lf 13025100 22079349))) (.lf 17137554 29092211)) (.spT (.spC (.spT (.lf 10957742 18536461) (.lf 12986953 21986120)) (.spT (.lf 10925764 18458095) (.lf 12949054 21897688))) (.lf 17070741 28908475))) (.spC (.spT (.spC (.spT (.lf 10848558 18334366) (.lf 12917353 21815996)) (.spT (.lf 10822163 18254835) (.lf 12885924 21727995))) (.lf 16987517 28692031)) (.spT (.spC (.spT (.lf 10790488 18185159) (.lf 12848209 21648153)) (.spT (.lf 10758937 18107627) (.lf 12810641 21560495))) (.lf 16921289 28509904))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10733046 18037681) (.lf 12779812 21482239)) (.spT (.lf 10657055 17921441) (.lf 12748627 21407394))) (.lf 16855852 28329929)) (.spT (.spC (.spT (.lf 10625935 17846384) (.lf 12711399 21322157)) (.spT (.lf 10605161 17821970) (.lf 12686548 21241391))) (.lf 16790201 28149389))) (.spC (.spT (.spC (.spT (.lf 10574161 17753730) (.lf 12649464 21163156)) (.spT (.lf 10597612 17687872) (.lf 12618551 21088966))) (.lf 16708393 27969488)) (.spT (.spC (.spT (.lf 10571812 17617743) (.lf 12587832 21010557)) (.spT (.lf 10540779 17547642) (.lf 12550881 20930497))) (.lf 16643253 27790353)))) (.spC (.spC (.spT (.spC (.spT (.lf 10471358 17431150) (.lf 12526484 20856360)) (.spT (.lf 10440590 17379870) (.lf 12489678 20795016))) (.lf 16578363 27628126)) (.spT (.spC (.spT (.lf 10413999 17307045) (.lf 12457867 20713493)) (.spT (.lf 10393777 17241089) (.lf 12433677 20640923))) (.lf 16513730 27466544))) (.spC (.spT (.spC (.spT (.lf 10373556 17172521) (.lf 12409487 20565740)) (.spT (.lf 10343283 17109994) (.lf 12373273 20493311))) (.lf 16481602 27305653)) (.spT (.spC (.spT (.lf 10323002 17051206) (.lf 12349012 20427889)) (.spT (.lf 10297898 16993348) (.lf 12318981 20361819))) (.lf 16401282 27128950)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p0 c4_B11_sub_48_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p2 c4_B11_sub_48_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p4 c4_B11_sub_48_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p6 c4_B11_sub_48_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p8 c4_B11_sub_48_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p10 c4_B11_sub_48_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p12 c4_B11_sub_48_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B11_sub_48_p14 c4_B11_sub_48_p15))))

private theorem c4_B11_sub_49_p0 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10270634 16926927) (.lf 12286366 20286480)) (.spT (.lf 10250613 16867613) (.lf 12262416 20220618))) (.lf 16349888 26972531)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p1 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10134980 16814750) (.lf 12238466 20161206)) (.spT (.lf 10110284 16751334) (.lf 12208645 20089636))) (.lf 16286146 26845046)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p2 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10085598 16693629) (.lf 12178836 20023780)) (.spT (.lf 10065900 16634720) (.lf 12155049 19958366))) (.lf 16238448 26670205)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p3 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10046288 16581640) (.lf 12131366 19898810)) (.spT (.lf 10016827 16520216) (.lf 12095791 19827659))) (.lf 16190967 26543589)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p4 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10091565 16469671) (.lf 12072152 19770650)) (.spT (.lf 9977687 16317034) (.lf 12048527 19705683))) (.lf 16127702 26401278)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p5 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9968019 16263202) (.lf 12036853 19648567)) (.spT (.lf 9929005 16205785) (.lf 11989742 19577900))) (.lf 16080545 26259807)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p6 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9914617 16151327) (.lf 11972368 19518556)) (.spT (.lf 9895177 16099242) (.lf 11948893 19459868))) (.lf 16025758 26119008)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p7 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9883377 16087677) (.lf 11934644 19397676)) (.spT (.lf 9864186 16036169) (.lf 11911469 19339740))) (.lf 15986690 25993990)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p8 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9840657 15986066) (.lf 11883058 19281758)) (.spT (.lf 9821531 15934731) (.lf 11859962 19224017))) (.lf 15933059 25855944)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p9 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9797587 15892222) (.lf 11831049 19173489)) (.spT (.lf 9778507 15841012) (.lf 11808009 19115889))) (.lf 15894217 25731649)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p10 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9764118 15790210) (.lf 11790633 19060268)) (.spT (.lf 9745103 15739175) (.lf 11767672 19002865))) (.lf 15839921 25607505)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p11 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9726077 15689564) (.lf 11744697 18946882)) (.spT (.lf 9707108 15638653) (.lf 11721791 18889619))) (.lf 15801287 25483876)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p12 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9642489 15546683) (.lf 11698943 18837011)) (.spT (.lf 9664546 15509035) (.lf 11670395 18791334))) (.lf 15755094 25360604)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p13 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9609574 15450341) (.lf 11659010 18729437)) (.spT (.lf 9590806 15411202) (.lf 11636238 18683894))) (.lf 15708982 25245323)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p14 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9572108 15358363) (.lf 11613553 18624675)) (.spT (.lf 9558066 15312043) (.lf 11596516 18573564))) (.lf 15670689 25130356)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_49_p15 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9498871 15267196) (.lf 11579576 18523951)) (.spT (.lf 9480282 15228248) (.lf 11556915 18478630))) (.lf 15632487 25008108)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_49 :
    evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10270634 16926927) (.lf 12286366 20286480)) (.spT (.lf 10250613 16867613) (.lf 12262416 20220618))) (.lf 16349888 26972531)) (.spT (.spC (.spT (.lf 10134980 16814750) (.lf 12238466 20161206)) (.spT (.lf 10110284 16751334) (.lf 12208645 20089636))) (.lf 16286146 26845046))) (.spC (.spT (.spC (.spT (.lf 10085598 16693629) (.lf 12178836 20023780)) (.spT (.lf 10065900 16634720) (.lf 12155049 19958366))) (.lf 16238448 26670205)) (.spT (.spC (.spT (.lf 10046288 16581640) (.lf 12131366 19898810)) (.spT (.lf 10016827 16520216) (.lf 12095791 19827659))) (.lf 16190967 26543589)))) (.spC (.spC (.spT (.spC (.spT (.lf 10091565 16469671) (.lf 12072152 19770650)) (.spT (.lf 9977687 16317034) (.lf 12048527 19705683))) (.lf 16127702 26401278)) (.spT (.spC (.spT (.lf 9968019 16263202) (.lf 12036853 19648567)) (.spT (.lf 9929005 16205785) (.lf 11989742 19577900))) (.lf 16080545 26259807))) (.spC (.spT (.spC (.spT (.lf 9914617 16151327) (.lf 11972368 19518556)) (.spT (.lf 9895177 16099242) (.lf 11948893 19459868))) (.lf 16025758 26119008)) (.spT (.spC (.spT (.lf 9883377 16087677) (.lf 11934644 19397676)) (.spT (.lf 9864186 16036169) (.lf 11911469 19339740))) (.lf 15986690 25993990))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9840657 15986066) (.lf 11883058 19281758)) (.spT (.lf 9821531 15934731) (.lf 11859962 19224017))) (.lf 15933059 25855944)) (.spT (.spC (.spT (.lf 9797587 15892222) (.lf 11831049 19173489)) (.spT (.lf 9778507 15841012) (.lf 11808009 19115889))) (.lf 15894217 25731649))) (.spC (.spT (.spC (.spT (.lf 9764118 15790210) (.lf 11790633 19060268)) (.spT (.lf 9745103 15739175) (.lf 11767672 19002865))) (.lf 15839921 25607505)) (.spT (.spC (.spT (.lf 9726077 15689564) (.lf 11744697 18946882)) (.spT (.lf 9707108 15638653) (.lf 11721791 18889619))) (.lf 15801287 25483876)))) (.spC (.spC (.spT (.spC (.spT (.lf 9642489 15546683) (.lf 11698943 18837011)) (.spT (.lf 9664546 15509035) (.lf 11670395 18791334))) (.lf 15755094 25360604)) (.spT (.spC (.spT (.lf 9609574 15450341) (.lf 11659010 18729437)) (.spT (.lf 9590806 15411202) (.lf 11636238 18683894))) (.lf 15708982 25245323))) (.spC (.spT (.spC (.spT (.lf 9572108 15358363) (.lf 11613553 18624675)) (.spT (.lf 9558066 15312043) (.lf 11596516 18573564))) (.lf 15670689 25130356)) (.spT (.spC (.spT (.lf 9498871 15267196) (.lf 11579576 18523951)) (.spT (.lf 9480282 15228248) (.lf 11556915 18478630))) (.lf 15632487 25008108)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p0 c4_B11_sub_49_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p2 c4_B11_sub_49_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p4 c4_B11_sub_49_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p6 c4_B11_sub_49_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p8 c4_B11_sub_49_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p10 c4_B11_sub_49_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p12 c4_B11_sub_49_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) c4_B11_sub_49_p14 c4_B11_sub_49_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11288849 19374358) (.lf 13379376 22928255)) (.spT (.lf 11255776 19280243) (.lf 13340179 22823728))) (.lf 17475104 29936055)) (.spT (.spC (.spT (.lf 11217379 19196587) (.lf 13294672 22727984)) (.spT (.lf 11178982 19104658) (.lf 13249164 22623967))) (.lf 17389943 29714636))) (.spC (.spT (.spC (.spT (.lf 11157414 19020737) (.lf 13223602 22533256)) (.spT (.lf 11113745 18943912) (.lf 13171846 22442683))) (.lf 17305443 29511836)) (.spT (.spC (.spT (.lf 11086523 18857268) (.lf 13139583 22347469)) (.spT (.lf 11054263 18778212) (.lf 13101349 22258258))) (.lf 17221108 29292566)))) (.spC (.spC (.spT (.spC (.spT (.lf 11022031 18685547) (.lf 13063148 22155445)) (.spT (.lf 10989928 18619557) (.lf 13025100 22079349))) (.lf 17137554 29092211)) (.spT (.spC (.spT (.lf 10957742 18536461) (.lf 12986953 21986120)) (.spT (.lf 10925764 18458095) (.lf 12949054 21897688))) (.lf 17070741 28908475))) (.spC (.spT (.spC (.spT (.lf 10848558 18334366) (.lf 12917353 21815996)) (.spT (.lf 10822163 18254835) (.lf 12885924 21727995))) (.lf 16987517 28692031)) (.spT (.spC (.spT (.lf 10790488 18185159) (.lf 12848209 21648153)) (.spT (.lf 10758937 18107627) (.lf 12810641 21560495))) (.lf 16921289 28509904))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10733046 18037681) (.lf 12779812 21482239)) (.spT (.lf 10657055 17921441) (.lf 12748627 21407394))) (.lf 16855852 28329929)) (.spT (.spC (.spT (.lf 10625935 17846384) (.lf 12711399 21322157)) (.spT (.lf 10605161 17821970) (.lf 12686548 21241391))) (.lf 16790201 28149389))) (.spC (.spT (.spC (.spT (.lf 10574161 17753730) (.lf 12649464 21163156)) (.spT (.lf 10597612 17687872) (.lf 12618551 21088966))) (.lf 16708393 27969488)) (.spT (.spC (.spT (.lf 10571812 17617743) (.lf 12587832 21010557)) (.spT (.lf 10540779 17547642) (.lf 12550881 20930497))) (.lf 16643253 27790353)))) (.spC (.spC (.spT (.spC (.spT (.lf 10471358 17431150) (.lf 12526484 20856360)) (.spT (.lf 10440590 17379870) (.lf 12489678 20795016))) (.lf 16578363 27628126)) (.spT (.spC (.spT (.lf 10413999 17307045) (.lf 12457867 20713493)) (.spT (.lf 10393777 17241089) (.lf 12433677 20640923))) (.lf 16513730 27466544))) (.spC (.spT (.spC (.spT (.lf 10373556 17172521) (.lf 12409487 20565740)) (.spT (.lf 10343283 17109994) (.lf 12373273 20493311))) (.lf 16481602 27305653)) (.spT (.spC (.spT (.lf 10323002 17051206) (.lf 12349012 20427889)) (.spT (.lf 10297898 16993348) (.lf 12318981 20361819))) (.lf 16401282 27128950)))))) = true) ∧
    (evalC4Tree fn4_B11_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10270634 16926927) (.lf 12286366 20286480)) (.spT (.lf 10250613 16867613) (.lf 12262416 20220618))) (.lf 16349888 26972531)) (.spT (.spC (.spT (.lf 10134980 16814750) (.lf 12238466 20161206)) (.spT (.lf 10110284 16751334) (.lf 12208645 20089636))) (.lf 16286146 26845046))) (.spC (.spT (.spC (.spT (.lf 10085598 16693629) (.lf 12178836 20023780)) (.spT (.lf 10065900 16634720) (.lf 12155049 19958366))) (.lf 16238448 26670205)) (.spT (.spC (.spT (.lf 10046288 16581640) (.lf 12131366 19898810)) (.spT (.lf 10016827 16520216) (.lf 12095791 19827659))) (.lf 16190967 26543589)))) (.spC (.spC (.spT (.spC (.spT (.lf 10091565 16469671) (.lf 12072152 19770650)) (.spT (.lf 9977687 16317034) (.lf 12048527 19705683))) (.lf 16127702 26401278)) (.spT (.spC (.spT (.lf 9968019 16263202) (.lf 12036853 19648567)) (.spT (.lf 9929005 16205785) (.lf 11989742 19577900))) (.lf 16080545 26259807))) (.spC (.spT (.spC (.spT (.lf 9914617 16151327) (.lf 11972368 19518556)) (.spT (.lf 9895177 16099242) (.lf 11948893 19459868))) (.lf 16025758 26119008)) (.spT (.spC (.spT (.lf 9883377 16087677) (.lf 11934644 19397676)) (.spT (.lf 9864186 16036169) (.lf 11911469 19339740))) (.lf 15986690 25993990))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 9840657 15986066) (.lf 11883058 19281758)) (.spT (.lf 9821531 15934731) (.lf 11859962 19224017))) (.lf 15933059 25855944)) (.spT (.spC (.spT (.lf 9797587 15892222) (.lf 11831049 19173489)) (.spT (.lf 9778507 15841012) (.lf 11808009 19115889))) (.lf 15894217 25731649))) (.spC (.spT (.spC (.spT (.lf 9764118 15790210) (.lf 11790633 19060268)) (.spT (.lf 9745103 15739175) (.lf 11767672 19002865))) (.lf 15839921 25607505)) (.spT (.spC (.spT (.lf 9726077 15689564) (.lf 11744697 18946882)) (.spT (.lf 9707108 15638653) (.lf 11721791 18889619))) (.lf 15801287 25483876)))) (.spC (.spC (.spT (.spC (.spT (.lf 9642489 15546683) (.lf 11698943 18837011)) (.spT (.lf 9664546 15509035) (.lf 11670395 18791334))) (.lf 15755094 25360604)) (.spT (.spC (.spT (.lf 9609574 15450341) (.lf 11659010 18729437)) (.spT (.lf 9590806 15411202) (.lf 11636238 18683894))) (.lf 15708982 25245323))) (.spC (.spT (.spC (.spT (.lf 9572108 15358363) (.lf 11613553 18624675)) (.spT (.lf 9558066 15312043) (.lf 11596516 18573564))) (.lf 15670689 25130356)) (.spT (.spC (.spT (.lf 9498871 15267196) (.lf 11579576 18523951)) (.spT (.lf 9480282 15228248) (.lf 11556915 18478630))) (.lf 15632487 25008108)))))) = true) :=
  ⟨c4_B11_sub_48, c4_B11_sub_49⟩
