-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B7_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:08:13.454824+00:00
-- url     : https://prove2.me/submissions/c9a68389-024d-44d5-9c8b-ce57c5c030c0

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
import Definitions.hex_ce.hex_48.Def_YuHalf_Cert_Data_C4_B7_Base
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

private theorem c4_B7_sub_103_p0 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16754687 17905122) (.lf 19408144 20786019)) (.spT (.lf 16754687 17886113) (.lf 19408144 20767010))) (.lf 30117753 32251351)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p1 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16754707 17869006) (.lf 19408168 20749906)) (.spT (.lf 16670730 17841917) (.lf 19398668 20721407))) (.lf 30103047 32200140)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p2 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16678922 17832933) (.lf 19408200 20713838)) (.spT (.lf 16738341 17816762) (.lf 19389210 20694847))) (.lf 30088369 32148994)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p3 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16662602 17787378) (.lf 19389210 20665464)) (.spT (.lf 16662602 17768388) (.lf 19389210 20646474))) (.lf 30088369 32100621)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p4 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16654474 17762290) (.lf 19379751 20638972)) (.spT (.lf 16654474 17743309) (.lf 19379751 20619991))) (.lf 30073692 32049569)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p5 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16646346 17718152) (.lf 19370293 20593430)) (.spT (.lf 16646346 17699180) (.lf 19370293 20574458))) (.lf 30155668 31998458)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p6 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16654514 17690150) (.lf 19379798 20566839)) (.spT (.lf 16646366 17672595) (.lf 19370316 20547876))) (.lf 30140943 31947335)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p7 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16638218 17644662) (.lf 19360835 20518536)) (.spT (.lf 16713846 17701327) (.lf 19360835 20499573))) (.lf 30044338 31899032)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p8 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16646390 17616772) (.lf 19370344 20492058)) (.spT (.lf 16630102 17600632) (.lf 19351391 20473104))) (.lf 30029682 31848049)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p9 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16630102 17583376) (.lf 19351391 20455848)) (.spT (.lf 16705693 17640014) (.lf 19351391 20436895))) (.lf 30126240 31811840)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p10 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16712104 17631073) (.lf 19358817 20429028)) (.spT (.lf 16712104 17612224) (.lf 19358817 20410178))) (.lf 30111537 31760816)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p11 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16695831 17597606) (.lf 19339967 20392836)) (.spT (.lf 16695831 17578756) (.lf 19339967 20373986))) (.lf 30015026 31628113)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p12 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16621981 17551116) (.lf 19341942 20346631)) (.spT (.lf 16697536 17551116) (.lf 19341942 20346631))) (.lf 30015019 31579832)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p13 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16622001 17527140) (.lf 19341965 20322659)) (.spT (.lf 16630137 17516305) (.lf 19351432 20313191))) (.lf 30000363 31540907)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p14 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16622005 17497853) (.lf 19341970 20293372)) (.spT (.lf 16630141 17487017) (.lf 19351437 20283905))) (.lf 30000370 31492688)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_103_p15 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16613869 17472515) (.lf 19332502 20266665)) (.spT (.lf 16613869 17453580) (.lf 19332502 20247730))) (.lf 30000370 31456514)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_103 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16754687 17905122) (.lf 19408144 20786019)) (.spT (.lf 16754687 17886113) (.lf 19408144 20767010))) (.lf 30117753 32251351)) (.spT (.spC (.spT (.lf 16754707 17869006) (.lf 19408168 20749906)) (.spT (.lf 16670730 17841917) (.lf 19398668 20721407))) (.lf 30103047 32200140))) (.spC (.spT (.spC (.spT (.lf 16678922 17832933) (.lf 19408200 20713838)) (.spT (.lf 16738341 17816762) (.lf 19389210 20694847))) (.lf 30088369 32148994)) (.spT (.spC (.spT (.lf 16662602 17787378) (.lf 19389210 20665464)) (.spT (.lf 16662602 17768388) (.lf 19389210 20646474))) (.lf 30088369 32100621)))) (.spC (.spC (.spT (.spC (.spT (.lf 16654474 17762290) (.lf 19379751 20638972)) (.spT (.lf 16654474 17743309) (.lf 19379751 20619991))) (.lf 30073692 32049569)) (.spT (.spC (.spT (.lf 16646346 17718152) (.lf 19370293 20593430)) (.spT (.lf 16646346 17699180) (.lf 19370293 20574458))) (.lf 30155668 31998458))) (.spC (.spT (.spC (.spT (.lf 16654514 17690150) (.lf 19379798 20566839)) (.spT (.lf 16646366 17672595) (.lf 19370316 20547876))) (.lf 30140943 31947335)) (.spT (.spC (.spT (.lf 16638218 17644662) (.lf 19360835 20518536)) (.spT (.lf 16713846 17701327) (.lf 19360835 20499573))) (.lf 30044338 31899032))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16646390 17616772) (.lf 19370344 20492058)) (.spT (.lf 16630102 17600632) (.lf 19351391 20473104))) (.lf 30029682 31848049)) (.spT (.spC (.spT (.lf 16630102 17583376) (.lf 19351391 20455848)) (.spT (.lf 16705693 17640014) (.lf 19351391 20436895))) (.lf 30126240 31811840))) (.spC (.spT (.spC (.spT (.lf 16712104 17631073) (.lf 19358817 20429028)) (.spT (.lf 16712104 17612224) (.lf 19358817 20410178))) (.lf 30111537 31760816)) (.spT (.spC (.spT (.lf 16695831 17597606) (.lf 19339967 20392836)) (.spT (.lf 16695831 17578756) (.lf 19339967 20373986))) (.lf 30015026 31628113)))) (.spC (.spC (.spT (.spC (.spT (.lf 16621981 17551116) (.lf 19341942 20346631)) (.spT (.lf 16697536 17551116) (.lf 19341942 20346631))) (.lf 30015019 31579832)) (.spT (.spC (.spT (.lf 16622001 17527140) (.lf 19341965 20322659)) (.spT (.lf 16630137 17516305) (.lf 19351432 20313191))) (.lf 30000363 31540907))) (.spC (.spT (.spC (.spT (.lf 16622005 17497853) (.lf 19341970 20293372)) (.spT (.lf 16630141 17487017) (.lf 19351437 20283905))) (.lf 30000370 31492688)) (.spT (.spC (.spT (.lf 16613869 17472515) (.lf 19332502 20266665)) (.spT (.lf 16613869 17453580) (.lf 19332502 20247730))) (.lf 30000370 31456514)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240007599628686004145774133248, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p0 c4_B7_sub_103_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240317084638507349214498914304, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p2 c4_B7_sub_103_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240626569648328694283223695360, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p4 c4_B7_sub_103_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240936054658150039351948476416, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p6 c4_B7_sub_103_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p8 c4_B7_sub_103_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p10 c4_B7_sub_103_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p12 c4_B7_sub_103_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) c4_B7_sub_103_p14 c4_B7_sub_103_p15))))

private theorem c4_B7_sub_104_p0 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16695950 17437386) (.lf 19340105 20232636)) (.spT (.lf 16687818 17419907) (.lf 19330685 20213795))) (.lf 30000620 31422577)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p1 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16695950 17410632) (.lf 19340105 20205882)) (.spT (.lf 16687818 17383732) (.lf 19330685 20177620))) (.lf 30000620 31386403)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p2 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16612307 17385240) (.lf 19330685 20179128)) (.spT (.lf 16695950 17365037) (.lf 19340105 20160287))) (.lf 30097085 31350229)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p3 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16687818 17349065) (.lf 19330685 20142953)) (.spT (.lf 16695950 17338283) (.lf 19340105 20133533))) (.lf 30097085 31314054)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p4 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16687818 17322311) (.lf 19330685 20116199)) (.spT (.lf 16687818 17312891) (.lf 19330685 20106779))) (.lf 30097085 31277880)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p5 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16687818 17295557) (.lf 19330685 20089445)) (.spT (.lf 16650063 17276716) (.lf 19330685 20070604))) (.lf 30097085 31241706)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p6 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16621375 17268409) (.lf 19341236 20063822)) (.spT (.lf 16621375 17249521) (.lf 19341236 20044934))) (.lf 30048853 31157299)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p7 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16630280 17241099) (.lf 19351598 20038010)) (.spT (.lf 16668076 17259960) (.lf 19351598 20019075))) (.lf 30048853 31121124)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p8 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16622128 17215792) (.lf 19342112 20011332)) (.spT (.lf 16659905 17234635) (.lf 19342112 19992397))) (.lf 30097057 31084968)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p9 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16697659 17217287) (.lf 19342085 19975045)) (.spT (.lf 16659882 17217287) (.lf 19342085 19975045))) (.lf 30015240 31015304)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p10 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16697667 17200017) (.lf 19342094 19957777)) (.spT (.lf 16697667 17181073) (.lf 19342094 19938832))) (.lf 30015255 30979097)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p11 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16674445 17177655) (.lf 19358992 19937824)) (.spT (.lf 16704115 17160140) (.lf 19349563 19918965))) (.lf 30029918 30945575)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p12 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16705820 17154703) (.lf 19351538 19913809)) (.spT (.lf 16705820 17135749) (.lf 19351538 19894855))) (.lf 30126470 30921557)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p13 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16712271 17133590) (.lf 19359011 19893761)) (.spT (.lf 16682586 17113376) (.lf 19368445 19874893))) (.lf 30044581 30888019)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p14 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16690704 17106787) (.lf 19377870 19869648)) (.spT (.lf 16690704 17087919) (.lf 19377870 19850779))) (.lf 30141173 30863900)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_104_p15 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16682598 17081285) (.lf 19368459 19842803)) (.spT (.lf 16690728 17070500) (.lf 19377898 19833365))) (.lf 30155897 30842427)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_104 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16695950 17437386) (.lf 19340105 20232636)) (.spT (.lf 16687818 17419907) (.lf 19330685 20213795))) (.lf 30000620 31422577)) (.spT (.spC (.spT (.lf 16695950 17410632) (.lf 19340105 20205882)) (.spT (.lf 16687818 17383732) (.lf 19330685 20177620))) (.lf 30000620 31386403))) (.spC (.spT (.spC (.spT (.lf 16612307 17385240) (.lf 19330685 20179128)) (.spT (.lf 16695950 17365037) (.lf 19340105 20160287))) (.lf 30097085 31350229)) (.spT (.spC (.spT (.lf 16687818 17349065) (.lf 19330685 20142953)) (.spT (.lf 16695950 17338283) (.lf 19340105 20133533))) (.lf 30097085 31314054)))) (.spC (.spC (.spT (.spC (.spT (.lf 16687818 17322311) (.lf 19330685 20116199)) (.spT (.lf 16687818 17312891) (.lf 19330685 20106779))) (.lf 30097085 31277880)) (.spT (.spC (.spT (.lf 16687818 17295557) (.lf 19330685 20089445)) (.spT (.lf 16650063 17276716) (.lf 19330685 20070604))) (.lf 30097085 31241706))) (.spC (.spT (.spC (.spT (.lf 16621375 17268409) (.lf 19341236 20063822)) (.spT (.lf 16621375 17249521) (.lf 19341236 20044934))) (.lf 30048853 31157299)) (.spT (.spC (.spT (.lf 16630280 17241099) (.lf 19351598 20038010)) (.spT (.lf 16668076 17259960) (.lf 19351598 20019075))) (.lf 30048853 31121124))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16622128 17215792) (.lf 19342112 20011332)) (.spT (.lf 16659905 17234635) (.lf 19342112 19992397))) (.lf 30097057 31084968)) (.spT (.spC (.spT (.lf 16697659 17217287) (.lf 19342085 19975045)) (.spT (.lf 16659882 17217287) (.lf 19342085 19975045))) (.lf 30015240 31015304))) (.spC (.spT (.spC (.spT (.lf 16697667 17200017) (.lf 19342094 19957777)) (.spT (.lf 16697667 17181073) (.lf 19342094 19938832))) (.lf 30015255 30979097)) (.spT (.spC (.spT (.lf 16674445 17177655) (.lf 19358992 19937824)) (.spT (.lf 16704115 17160140) (.lf 19349563 19918965))) (.lf 30029918 30945575)))) (.spC (.spC (.spT (.spC (.spT (.lf 16705820 17154703) (.lf 19351538 19913809)) (.spT (.lf 16705820 17135749) (.lf 19351538 19894855))) (.lf 30126470 30921557)) (.spT (.spC (.spT (.lf 16712271 17133590) (.lf 19359011 19893761)) (.spT (.lf 16682586 17113376) (.lf 19368445 19874893))) (.lf 30044581 30888019))) (.spC (.spT (.spC (.spT (.lf 16690704 17106787) (.lf 19377870 19869648)) (.spT (.lf 16690704 17087919) (.lf 19377870 19850779))) (.lf 30141173 30863900)) (.spT (.spC (.spT (.lf 16682598 17081285) (.lf 19368459 19842803)) (.spT (.lf 16690728 17070500) (.lf 19377898 19833365))) (.lf 30155897 30842427)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p0 c4_B7_sub_104_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p2 c4_B7_sub_104_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p4 c4_B7_sub_104_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p6 c4_B7_sub_104_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p8 c4_B7_sub_104_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p10 c4_B7_sub_104_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p12 c4_B7_sub_104_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) c4_B7_sub_104_p14 c4_B7_sub_104_p15))))

private theorem c4_B7_sub_105_p0 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16698735 17061374) (.lf 19387193 19825564)) (.spT (.lf 16698735 17080362) (.lf 19387193 19806686))) (.lf 30155675 30806229)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p1 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16706893 17071060) (.lf 19396664 19798716)) (.spT (.lf 16706893 17052173) (.lf 19396664 19779829))) (.lf 30170407 30784745)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p2 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16707889 17054619) (.lf 19397821 19782438)) (.spT (.lf 16707889 17035676) (.lf 19397821 19763495))) (.lf 30136765 30714876)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p3 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16716051 17026418) (.lf 19407298 19755569)) (.spT (.lf 16716051 17016942) (.lf 19407298 19746093))) (.lf 30151487 30693348)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p4 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16716059 17008971) (.lf 19407307 19738124)) (.spT (.lf 16724225 16998157) (.lf 19416788 19728643))) (.lf 30166231 30671770)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p5 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16724221 16990247) (.lf 19416783 19720732)) (.spT (.lf 16732391 16979427) (.lf 19426268 19711246))) (.lf 30180961 30650231)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p6 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16732383 16962053) (.lf 19426259 19693871)) (.spT (.lf 16740558 16960718) (.lf 19435749 19693871))) (.lf 30195690 30580236)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p7 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16740554 16944333) (.lf 19435745 19677485)) (.spT (.lf 16748732 16952492) (.lf 19445239 19667990))) (.lf 30210434 30558653)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p8 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16748724 16925510) (.lf 19445230 19659995)) (.spT (.lf 16756906 16933673) (.lf 19454730 19650496))) (.lf 30225178 30536974)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p9 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16756902 16906763) (.lf 19454725 19642583)) (.spT (.lf 16765088 16914930) (.lf 19464229 19633079))) (.lf 30239937 30515370)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p10 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16765092 16926000) (.lf 19464234 19625142)) (.spT (.lf 16773282 16896155) (.lf 19473742 19615633))) (.lf 30254717 30493733)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p11 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16781476 16889536) (.lf 19483256 19610343)) (.spT (.lf 16781476 16880023) (.lf 19483256 19600829))) (.lf 30269497 30484244)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p12 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16789670 16889804) (.lf 19492769 19592903)) (.spT (.lf 16797868 16869439) (.lf 19502287 19592903))) (.lf 30284277 30462596)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p13 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16797868 16859897) (.lf 19502287 19583361)) (.spT (.lf 16806074 16868094) (.lf 19511814 19573834))) (.lf 30313866 30394940)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p14 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16814276 16861502) (.lf 19521337 19568562)) (.spT (.lf 16814276 16851970) (.lf 19521337 19559030))) (.lf 30328660 30385418)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B7_sub_105_p15 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16822490 16842719) (.lf 19530873 19551101)) (.spT (.lf 16830705 16831860) (.lf 19540410 19541565))) (.lf 30343476 30363705)) = true :=
  (evalC4Tree_of_params p_fn4_B7_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B7_sub_105 :
    evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16698735 17061374) (.lf 19387193 19825564)) (.spT (.lf 16698735 17080362) (.lf 19387193 19806686))) (.lf 30155675 30806229)) (.spT (.spC (.spT (.lf 16706893 17071060) (.lf 19396664 19798716)) (.spT (.lf 16706893 17052173) (.lf 19396664 19779829))) (.lf 30170407 30784745))) (.spC (.spT (.spC (.spT (.lf 16707889 17054619) (.lf 19397821 19782438)) (.spT (.lf 16707889 17035676) (.lf 19397821 19763495))) (.lf 30136765 30714876)) (.spT (.spC (.spT (.lf 16716051 17026418) (.lf 19407298 19755569)) (.spT (.lf 16716051 17016942) (.lf 19407298 19746093))) (.lf 30151487 30693348)))) (.spC (.spC (.spT (.spC (.spT (.lf 16716059 17008971) (.lf 19407307 19738124)) (.spT (.lf 16724225 16998157) (.lf 19416788 19728643))) (.lf 30166231 30671770)) (.spT (.spC (.spT (.lf 16724221 16990247) (.lf 19416783 19720732)) (.spT (.lf 16732391 16979427) (.lf 19426268 19711246))) (.lf 30180961 30650231))) (.spC (.spT (.spC (.spT (.lf 16732383 16962053) (.lf 19426259 19693871)) (.spT (.lf 16740558 16960718) (.lf 19435749 19693871))) (.lf 30195690 30580236)) (.spT (.spC (.spT (.lf 16740554 16944333) (.lf 19435745 19677485)) (.spT (.lf 16748732 16952492) (.lf 19445239 19667990))) (.lf 30210434 30558653))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16748724 16925510) (.lf 19445230 19659995)) (.spT (.lf 16756906 16933673) (.lf 19454730 19650496))) (.lf 30225178 30536974)) (.spT (.spC (.spT (.lf 16756902 16906763) (.lf 19454725 19642583)) (.spT (.lf 16765088 16914930) (.lf 19464229 19633079))) (.lf 30239937 30515370))) (.spC (.spT (.spC (.spT (.lf 16765092 16926000) (.lf 19464234 19625142)) (.spT (.lf 16773282 16896155) (.lf 19473742 19615633))) (.lf 30254717 30493733)) (.spT (.spC (.spT (.lf 16781476 16889536) (.lf 19483256 19610343)) (.spT (.lf 16781476 16880023) (.lf 19483256 19600829))) (.lf 30269497 30484244)))) (.spC (.spC (.spT (.spC (.spT (.lf 16789670 16889804) (.lf 19492769 19592903)) (.spT (.lf 16797868 16869439) (.lf 19502287 19592903))) (.lf 30284277 30462596)) (.spT (.spC (.spT (.lf 16797868 16859897) (.lf 19502287 19583361)) (.spT (.lf 16806074 16868094) (.lf 19511814 19573834))) (.lf 30313866 30394940))) (.spC (.spT (.spC (.spT (.lf 16814276 16861502) (.lf 19521337 19568562)) (.spT (.lf 16814276 16851970) (.lf 19521337 19559030))) (.lf 30328660 30385418)) (.spT (.spC (.spT (.lf 16822490 16842719) (.lf 19530873 19551101)) (.spT (.lf 16830705 16831860) (.lf 19540410 19541565))) (.lf 30343476 30363705)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p0 c4_B7_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p2 c4_B7_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p4 c4_B7_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p6 c4_B7_sub_105_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246197299825112905520269754368, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p8 c4_B7_sub_105_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246506784834934250588994535424, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p10 c4_B7_sub_105_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246816269844755595657719316480, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p12 c4_B7_sub_105_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423247125754854576940726444097536, 0, true⟩) (by decide +kernel) c4_B7_sub_105_p14 c4_B7_sub_105_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16754687 17905122) (.lf 19408144 20786019)) (.spT (.lf 16754687 17886113) (.lf 19408144 20767010))) (.lf 30117753 32251351)) (.spT (.spC (.spT (.lf 16754707 17869006) (.lf 19408168 20749906)) (.spT (.lf 16670730 17841917) (.lf 19398668 20721407))) (.lf 30103047 32200140))) (.spC (.spT (.spC (.spT (.lf 16678922 17832933) (.lf 19408200 20713838)) (.spT (.lf 16738341 17816762) (.lf 19389210 20694847))) (.lf 30088369 32148994)) (.spT (.spC (.spT (.lf 16662602 17787378) (.lf 19389210 20665464)) (.spT (.lf 16662602 17768388) (.lf 19389210 20646474))) (.lf 30088369 32100621)))) (.spC (.spC (.spT (.spC (.spT (.lf 16654474 17762290) (.lf 19379751 20638972)) (.spT (.lf 16654474 17743309) (.lf 19379751 20619991))) (.lf 30073692 32049569)) (.spT (.spC (.spT (.lf 16646346 17718152) (.lf 19370293 20593430)) (.spT (.lf 16646346 17699180) (.lf 19370293 20574458))) (.lf 30155668 31998458))) (.spC (.spT (.spC (.spT (.lf 16654514 17690150) (.lf 19379798 20566839)) (.spT (.lf 16646366 17672595) (.lf 19370316 20547876))) (.lf 30140943 31947335)) (.spT (.spC (.spT (.lf 16638218 17644662) (.lf 19360835 20518536)) (.spT (.lf 16713846 17701327) (.lf 19360835 20499573))) (.lf 30044338 31899032))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16646390 17616772) (.lf 19370344 20492058)) (.spT (.lf 16630102 17600632) (.lf 19351391 20473104))) (.lf 30029682 31848049)) (.spT (.spC (.spT (.lf 16630102 17583376) (.lf 19351391 20455848)) (.spT (.lf 16705693 17640014) (.lf 19351391 20436895))) (.lf 30126240 31811840))) (.spC (.spT (.spC (.spT (.lf 16712104 17631073) (.lf 19358817 20429028)) (.spT (.lf 16712104 17612224) (.lf 19358817 20410178))) (.lf 30111537 31760816)) (.spT (.spC (.spT (.lf 16695831 17597606) (.lf 19339967 20392836)) (.spT (.lf 16695831 17578756) (.lf 19339967 20373986))) (.lf 30015026 31628113)))) (.spC (.spC (.spT (.spC (.spT (.lf 16621981 17551116) (.lf 19341942 20346631)) (.spT (.lf 16697536 17551116) (.lf 19341942 20346631))) (.lf 30015019 31579832)) (.spT (.spC (.spT (.lf 16622001 17527140) (.lf 19341965 20322659)) (.spT (.lf 16630137 17516305) (.lf 19351432 20313191))) (.lf 30000363 31540907))) (.spC (.spT (.spC (.spT (.lf 16622005 17497853) (.lf 19341970 20293372)) (.spT (.lf 16630141 17487017) (.lf 19351437 20283905))) (.lf 30000370 31492688)) (.spT (.spC (.spT (.lf 16613869 17472515) (.lf 19332502 20266665)) (.spT (.lf 16613869 17453580) (.lf 19332502 20247730))) (.lf 30000370 31456514)))))) = true) ∧
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16695950 17437386) (.lf 19340105 20232636)) (.spT (.lf 16687818 17419907) (.lf 19330685 20213795))) (.lf 30000620 31422577)) (.spT (.spC (.spT (.lf 16695950 17410632) (.lf 19340105 20205882)) (.spT (.lf 16687818 17383732) (.lf 19330685 20177620))) (.lf 30000620 31386403))) (.spC (.spT (.spC (.spT (.lf 16612307 17385240) (.lf 19330685 20179128)) (.spT (.lf 16695950 17365037) (.lf 19340105 20160287))) (.lf 30097085 31350229)) (.spT (.spC (.spT (.lf 16687818 17349065) (.lf 19330685 20142953)) (.spT (.lf 16695950 17338283) (.lf 19340105 20133533))) (.lf 30097085 31314054)))) (.spC (.spC (.spT (.spC (.spT (.lf 16687818 17322311) (.lf 19330685 20116199)) (.spT (.lf 16687818 17312891) (.lf 19330685 20106779))) (.lf 30097085 31277880)) (.spT (.spC (.spT (.lf 16687818 17295557) (.lf 19330685 20089445)) (.spT (.lf 16650063 17276716) (.lf 19330685 20070604))) (.lf 30097085 31241706))) (.spC (.spT (.spC (.spT (.lf 16621375 17268409) (.lf 19341236 20063822)) (.spT (.lf 16621375 17249521) (.lf 19341236 20044934))) (.lf 30048853 31157299)) (.spT (.spC (.spT (.lf 16630280 17241099) (.lf 19351598 20038010)) (.spT (.lf 16668076 17259960) (.lf 19351598 20019075))) (.lf 30048853 31121124))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16622128 17215792) (.lf 19342112 20011332)) (.spT (.lf 16659905 17234635) (.lf 19342112 19992397))) (.lf 30097057 31084968)) (.spT (.spC (.spT (.lf 16697659 17217287) (.lf 19342085 19975045)) (.spT (.lf 16659882 17217287) (.lf 19342085 19975045))) (.lf 30015240 31015304))) (.spC (.spT (.spC (.spT (.lf 16697667 17200017) (.lf 19342094 19957777)) (.spT (.lf 16697667 17181073) (.lf 19342094 19938832))) (.lf 30015255 30979097)) (.spT (.spC (.spT (.lf 16674445 17177655) (.lf 19358992 19937824)) (.spT (.lf 16704115 17160140) (.lf 19349563 19918965))) (.lf 30029918 30945575)))) (.spC (.spC (.spT (.spC (.spT (.lf 16705820 17154703) (.lf 19351538 19913809)) (.spT (.lf 16705820 17135749) (.lf 19351538 19894855))) (.lf 30126470 30921557)) (.spT (.spC (.spT (.lf 16712271 17133590) (.lf 19359011 19893761)) (.spT (.lf 16682586 17113376) (.lf 19368445 19874893))) (.lf 30044581 30888019))) (.spC (.spT (.spC (.spT (.lf 16690704 17106787) (.lf 19377870 19869648)) (.spT (.lf 16690704 17087919) (.lf 19377870 19850779))) (.lf 30141173 30863900)) (.spT (.spC (.spT (.lf 16682598 17081285) (.lf 19368459 19842803)) (.spT (.lf 16690728 17070500) (.lf 19377898 19833365))) (.lf 30155897 30842427)))))) = true) ∧
    (evalC4Tree fn4_B7_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16698735 17061374) (.lf 19387193 19825564)) (.spT (.lf 16698735 17080362) (.lf 19387193 19806686))) (.lf 30155675 30806229)) (.spT (.spC (.spT (.lf 16706893 17071060) (.lf 19396664 19798716)) (.spT (.lf 16706893 17052173) (.lf 19396664 19779829))) (.lf 30170407 30784745))) (.spC (.spT (.spC (.spT (.lf 16707889 17054619) (.lf 19397821 19782438)) (.spT (.lf 16707889 17035676) (.lf 19397821 19763495))) (.lf 30136765 30714876)) (.spT (.spC (.spT (.lf 16716051 17026418) (.lf 19407298 19755569)) (.spT (.lf 16716051 17016942) (.lf 19407298 19746093))) (.lf 30151487 30693348)))) (.spC (.spC (.spT (.spC (.spT (.lf 16716059 17008971) (.lf 19407307 19738124)) (.spT (.lf 16724225 16998157) (.lf 19416788 19728643))) (.lf 30166231 30671770)) (.spT (.spC (.spT (.lf 16724221 16990247) (.lf 19416783 19720732)) (.spT (.lf 16732391 16979427) (.lf 19426268 19711246))) (.lf 30180961 30650231))) (.spC (.spT (.spC (.spT (.lf 16732383 16962053) (.lf 19426259 19693871)) (.spT (.lf 16740558 16960718) (.lf 19435749 19693871))) (.lf 30195690 30580236)) (.spT (.spC (.spT (.lf 16740554 16944333) (.lf 19435745 19677485)) (.spT (.lf 16748732 16952492) (.lf 19445239 19667990))) (.lf 30210434 30558653))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16748724 16925510) (.lf 19445230 19659995)) (.spT (.lf 16756906 16933673) (.lf 19454730 19650496))) (.lf 30225178 30536974)) (.spT (.spC (.spT (.lf 16756902 16906763) (.lf 19454725 19642583)) (.spT (.lf 16765088 16914930) (.lf 19464229 19633079))) (.lf 30239937 30515370))) (.spC (.spT (.spC (.spT (.lf 16765092 16926000) (.lf 19464234 19625142)) (.spT (.lf 16773282 16896155) (.lf 19473742 19615633))) (.lf 30254717 30493733)) (.spT (.spC (.spT (.lf 16781476 16889536) (.lf 19483256 19610343)) (.spT (.lf 16781476 16880023) (.lf 19483256 19600829))) (.lf 30269497 30484244)))) (.spC (.spC (.spT (.spC (.spT (.lf 16789670 16889804) (.lf 19492769 19592903)) (.spT (.lf 16797868 16869439) (.lf 19502287 19592903))) (.lf 30284277 30462596)) (.spT (.spC (.spT (.lf 16797868 16859897) (.lf 19502287 19583361)) (.spT (.lf 16806074 16868094) (.lf 19511814 19573834))) (.lf 30313866 30394940))) (.spC (.spT (.spC (.spT (.lf 16814276 16861502) (.lf 19521337 19568562)) (.spT (.lf 16814276 16851970) (.lf 19521337 19559030))) (.lf 30328660 30385418)) (.spT (.spC (.spT (.lf 16822490 16842719) (.lf 19530873 19551101)) (.spT (.lf 16830705 16831860) (.lf 19540410 19541565))) (.lf 30343476 30363705)))))) = true) :=
  ⟨c4_B7_sub_103, c4_B7_sub_104, c4_B7_sub_105⟩
