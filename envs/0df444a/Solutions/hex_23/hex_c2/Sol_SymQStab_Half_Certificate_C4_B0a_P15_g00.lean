-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P15_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:31.781289+00:00
-- url     : https://prove2.me/submissions/55ef9177-76f5-41d0-ad27-aa602ad04972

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_229_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39069241 39069241) (.lf 49338828 49338828)) (.spT (.lf 39039770 39039770) (.lf 49301610 49301610))) (.spC (.spT (.lf 39011300 39011300) (.lf 49265656 49265656)) (.spT (.lf 38983824 38983824) (.lf 49230958 49230958)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_229_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38957338 38957338) (.lf 49197510 49197510)) (.spT (.lf 38931838 38931838) (.lf 49165307 49165307))) (.spC (.spT (.lf 38907319 38907319) (.lf 49134344 49134344)) (.spT (.lf 38883778 38883778) (.lf 49104614 49104614)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_229_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38861209 38861209) (.lf 49076112 49076112)) (.spT (.lf 38839609 38839609) (.lf 49048835 49048835))) (.spC (.spT (.lf 38818974 38818974) (.lf 49022777 49022777)) (.spT (.lf 38799302 38799302) (.lf 48997933 48997933)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_229_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38780587 38780587) (.lf 48974299 48974299)) (.spT (.lf 38762828 38762828) (.lf 48951872 48951872))) (.spC (.spT (.lf 38746021 38746021) (.lf 48930647 48930647)) (.spT (.lf 38730163 38730163) (.lf 48910621 48910621)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_229_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38715252 38715252) (.lf 48891791 48891791)) (.spT (.lf 38701285 38701285) (.lf 48874152 48874152))) (.spC (.spT (.lf 38688260 38688260) (.lf 48857703 48857703)) (.spT (.lf 38676175 38676175) (.lf 48842441 48842441)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_229_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38665026 38665026) (.lf 48828362 48828362)) (.spT (.lf 38654814 38654814) (.lf 48815465 48815465))) (.spC (.spT (.lf 38645535 38645535) (.lf 48803748 48803748)) (.spT (.lf 38637189 38637189) (.lf 48793207 48793207)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_229_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38629773 38629773) (.lf 48783843 48783843)) (.spT (.lf 38623287 38623287) (.lf 48775652 48775652))) (.spC (.spT (.lf 38617730 38617730) (.lf 48768634 48768634)) (.spT (.lf 38613100 38613100) (.lf 48762788 48762788)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_229_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38609398 38609398) (.lf 48758111 48758111)) (.spT (.lf 38606621 38606621) (.lf 48754605 48754605))) (.spC (.spT (.lf 38604770 38604770) (.lf 48752268 48752268)) (.spT (.lf 38603845 38603845) (.lf 48751099 48751099)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_229 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39069241 39069241) (.lf 49338828 49338828)) (.spT (.lf 39039770 39039770) (.lf 49301610 49301610))) (.spC (.spT (.lf 39011300 39011300) (.lf 49265656 49265656)) (.spT (.lf 38983824 38983824) (.lf 49230958 49230958)))) (.spC (.spC (.spT (.lf 38957338 38957338) (.lf 49197510 49197510)) (.spT (.lf 38931838 38931838) (.lf 49165307 49165307))) (.spC (.spT (.lf 38907319 38907319) (.lf 49134344 49134344)) (.spT (.lf 38883778 38883778) (.lf 49104614 49104614))))) (.spC (.spC (.spC (.spT (.lf 38861209 38861209) (.lf 49076112 49076112)) (.spT (.lf 38839609 38839609) (.lf 49048835 49048835))) (.spC (.spT (.lf 38818974 38818974) (.lf 49022777 49022777)) (.spT (.lf 38799302 38799302) (.lf 48997933 48997933)))) (.spC (.spC (.spT (.lf 38780587 38780587) (.lf 48974299 48974299)) (.spT (.lf 38762828 38762828) (.lf 48951872 48951872))) (.spC (.spT (.lf 38746021 38746021) (.lf 48930647 48930647)) (.spT (.lf 38730163 38730163) (.lf 48910621 48910621)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38715252 38715252) (.lf 48891791 48891791)) (.spT (.lf 38701285 38701285) (.lf 48874152 48874152))) (.spC (.spT (.lf 38688260 38688260) (.lf 48857703 48857703)) (.spT (.lf 38676175 38676175) (.lf 48842441 48842441)))) (.spC (.spC (.spT (.lf 38665026 38665026) (.lf 48828362 48828362)) (.spT (.lf 38654814 38654814) (.lf 48815465 48815465))) (.spC (.spT (.lf 38645535 38645535) (.lf 48803748 48803748)) (.spT (.lf 38637189 38637189) (.lf 48793207 48793207))))) (.spC (.spC (.spC (.spT (.lf 38629773 38629773) (.lf 48783843 48783843)) (.spT (.lf 38623287 38623287) (.lf 48775652 48775652))) (.spC (.spT (.lf 38617730 38617730) (.lf 48768634 48768634)) (.spT (.lf 38613100 38613100) (.lf 48762788 48762788)))) (.spC (.spC (.spT (.lf 38609398 38609398) (.lf 48758111 48758111)) (.spT (.lf 38606621 38606621) (.lf 48754605 48754605))) (.spC (.spT (.lf 38604770 38604770) (.lf 48752268 48752268)) (.spT (.lf 38603845 38603845) (.lf 48751099 48751099))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B0a_sub_229_p0 c4_B0a_sub_229_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B0a_sub_229_p2 c4_B0a_sub_229_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B0a_sub_229_p4 c4_B0a_sub_229_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B0a_sub_229_p6 c4_B0a_sub_229_p7)))

private theorem c4_B0a_sub_230_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61914766 61914766) (.lf 67087266 67385842)) (.spT (.lf 61815034 61815034) (.lf 66989041 67254876))) (.lf 88510408 88510408)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61717250 61717250) (.lf 66858458 67141583)) (.spT (.lf 61621393 61621393) (.lf 66793167 67043645))) (.lf 88230599 88230599)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61527446 61527446) (.lf 66695356 66961716)) (.spT (.lf 61435389 61435389) (.lf 66597753 66864113))) (.lf 87961769 87961769)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61345205 61345205) (.lf 66467854 66746267)) (.spT (.lf 61256875 61256875) (.lf 66402944 66648902))) (.lf 87703707 87703707)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61170383 61170383) (.lf 66306174 66535103)) (.spT (.lf 61085712 61085712) (.lf 66209093 66438022))) (.lf 87456212 87456212)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 61002846 61002846) (.lf 66144562 66358387)) (.spT (.lf 60921769 60921769) (.lf 66047765 66261590))) (.lf 87219091 87219091)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60842465 60842465) (.lf 65950889 66180128)) (.spT (.lf 60764919 60764919) (.lf 65886515 66083567))) (.lf 86992163 86992163)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60689117 60689117) (.lf 65790111 66014386)) (.spT (.lf 60615044 60615044) (.lf 65758003 65950169))) (.lf 86775257 86775257)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60542688 60542688) (.lf 65662587 65855071)) (.spT (.lf 60472033 60472033) (.lf 65566496 65758980))) (.lf 86568209 86568209)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60403068 60403068) (.lf 65502497 65690007)) (.spT (.lf 60335779 60335779) (.lf 65438561 65626071))) (.lf 86370865 86370865)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60270153 60270153) (.lf 65374687 65552226)) (.spT (.lf 60206180 60206180) (.lf 65278970 65456509))) (.lf 86183080 86183080)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60143848 60143848) (.lf 65215237 65402959)) (.spT (.lf 60083144 60083144) (.lf 65151581 65339303))) (.lf 86004716 86004716)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p12 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60024059 60024059) (.lf 65120232 65261050)) (.spT (.lf 59966581 59966581) (.lf 65024934 65197518))) (.lf 85835643 85835643)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p13 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59910700 59910700) (.lf 64993215 65144213)) (.spT (.lf 59856406 59856406) (.lf 64929776 65080774))) (.lf 85675741 85675741)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p14 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59803689 59803689) (.lf 64866306 65017366)) (.spT (.lf 59752541 59752541) (.lf 64802991 64954051))) (.lf 85524893 85524893)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_230_p15 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59702951 59702951) (.lf 64771333 64922440)) (.spT (.lf 59654912 59654912) (.lf 64739722 64859217))) (.lf 85382993 85382993)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_230 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 61914766 61914766) (.lf 67087266 67385842)) (.spT (.lf 61815034 61815034) (.lf 66989041 67254876))) (.lf 88510408 88510408)) (.spT (.spC (.spT (.lf 61717250 61717250) (.lf 66858458 67141583)) (.spT (.lf 61621393 61621393) (.lf 66793167 67043645))) (.lf 88230599 88230599))) (.spC (.spT (.spC (.spT (.lf 61527446 61527446) (.lf 66695356 66961716)) (.spT (.lf 61435389 61435389) (.lf 66597753 66864113))) (.lf 87961769 87961769)) (.spT (.spC (.spT (.lf 61345205 61345205) (.lf 66467854 66746267)) (.spT (.lf 61256875 61256875) (.lf 66402944 66648902))) (.lf 87703707 87703707)))) (.spC (.spC (.spT (.spC (.spT (.lf 61170383 61170383) (.lf 66306174 66535103)) (.spT (.lf 61085712 61085712) (.lf 66209093 66438022))) (.lf 87456212 87456212)) (.spT (.spC (.spT (.lf 61002846 61002846) (.lf 66144562 66358387)) (.spT (.lf 60921769 60921769) (.lf 66047765 66261590))) (.lf 87219091 87219091))) (.spC (.spT (.spC (.spT (.lf 60842465 60842465) (.lf 65950889 66180128)) (.spT (.lf 60764919 60764919) (.lf 65886515 66083567))) (.lf 86992163 86992163)) (.spT (.spC (.spT (.lf 60689117 60689117) (.lf 65790111 66014386)) (.spT (.lf 60615044 60615044) (.lf 65758003 65950169))) (.lf 86775257 86775257))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60542688 60542688) (.lf 65662587 65855071)) (.spT (.lf 60472033 60472033) (.lf 65566496 65758980))) (.lf 86568209 86568209)) (.spT (.spC (.spT (.lf 60403068 60403068) (.lf 65502497 65690007)) (.spT (.lf 60335779 60335779) (.lf 65438561 65626071))) (.lf 86370865 86370865))) (.spC (.spT (.spC (.spT (.lf 60270153 60270153) (.lf 65374687 65552226)) (.spT (.lf 60206180 60206180) (.lf 65278970 65456509))) (.lf 86183080 86183080)) (.spT (.spC (.spT (.lf 60143848 60143848) (.lf 65215237 65402959)) (.spT (.lf 60083144 60083144) (.lf 65151581 65339303))) (.lf 86004716 86004716)))) (.spC (.spC (.spT (.spC (.spT (.lf 60024059 60024059) (.lf 65120232 65261050)) (.spT (.lf 59966581 59966581) (.lf 65024934 65197518))) (.lf 85835643 85835643)) (.spT (.spC (.spT (.lf 59910700 59910700) (.lf 64993215 65144213)) (.spT (.lf 59856406 59856406) (.lf 64929776 65080774))) (.lf 85675741 85675741))) (.spC (.spT (.spC (.spT (.lf 59803689 59803689) (.lf 64866306 65017366)) (.spT (.lf 59752541 59752541) (.lf 64802991 64954051))) (.lf 85524893 85524893)) (.spT (.spC (.spT (.lf 59702951 59702951) (.lf 64771333 64922440)) (.spT (.lf 59654912 59654912) (.lf 64739722 64859217))) (.lf 85382993 85382993)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p0 c4_B0a_sub_230_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p2 c4_B0a_sub_230_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p4 c4_B0a_sub_230_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p6 c4_B0a_sub_230_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240162342133596676680136523776, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p8 c4_B0a_sub_230_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240781312153239366817586085888, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p10 c4_B0a_sub_230_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p12 c4_B0a_sub_230_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) c4_B0a_sub_230_p14 c4_B0a_sub_230_p15))))

private theorem c4_B0a_sub_231_p0 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59608414 59608414) (.lf 64652486 64798801)) (.spT (.lf 59563450 59563450) (.lf 64620917 64735664))) (.lf 85249941 85249941)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p1 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59520012 59520012) (.lf 64589395 64704187)) (.spT (.lf 59478091 59478091) (.lf 64526350 64641143))) (.lf 85125643 85125643)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p2 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59437682 59437682) (.lf 64494889 64609746)) (.spT (.lf 59398776 59398776) (.lf 64431936 64546793))) (.lf 85010012 85010012)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p3 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59361368 59361368) (.lf 64400491 64515378)) (.spT (.lf 59325450 59325450) (.lf 64369045 64483933))) (.lf 84902968 84902968)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p4 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59291016 59291016) (.lf 64337630 64447662)) (.spT (.lf 59258061 59258061) (.lf 64306215 64384832))) (.lf 84804437 84804437)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p5 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59226579 59226579) (.lf 64274831 64353479)) (.spT (.lf 59196564 59196564) (.lf 64243447 64322094))) (.lf 84714351 84714351)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p6 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59168011 59168011) (.lf 64212093 64290771)) (.spT (.lf 59140916 59140916) (.lf 64180740 64259418))) (.lf 84632648 84632648)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p7 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59115273 59115273) (.lf 64149417 64228126)) (.spT (.lf 59091079 59091079) (.lf 64149417 64196803))) (.lf 84559272 84559272)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p8 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59068329 59068329) (.lf 64118582 64192312)) (.spT (.lf 59047019 59047019) (.lf 64087274 64161004))) (.lf 84494173 84494173)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p9 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59027147 59027147) (.lf 64087274 64129727)) (.spT (.lf 59008707 59008707) (.lf 64055996 64098449))) (.lf 84437308 84437308)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p10 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58991698 58991698) (.lf 64055996 64093496)) (.spT (.lf 58976117 58976117) (.lf 64024719 64062218))) (.lf 84388637 84388637)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p11 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58961960 58961960) (.lf 64024734 64062234)) (.spT (.lf 58949226 58949226) (.lf 63993472 64030972))) (.lf 84348128 84348128)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p12 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58937912 58937912) (.lf 63993503 64031002)) (.spT (.lf 58928017 58928017) (.lf 63962256 63999755))) (.lf 84315754 84315754)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p13 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58919538 58919538) (.lf 63962256 63994807)) (.spT (.lf 58912475 58912475) (.lf 63962256 63994807))) (.lf 84291492 84291492)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p14 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58906825 58906825) (.lf 63962271 63968539)) (.spT (.lf 58902589 58902589) (.lf 63962271 63968539))) (.lf 84275326 84275326)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_231_p15 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 58899765 58899765) (.lf 63962271 63963593)) (.spT (.lf 58898353 58898353) (.lf 63962271 63963593))) (.lf 84267246 84267246)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_231 :
    evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59608414 59608414) (.lf 64652486 64798801)) (.spT (.lf 59563450 59563450) (.lf 64620917 64735664))) (.lf 85249941 85249941)) (.spT (.spC (.spT (.lf 59520012 59520012) (.lf 64589395 64704187)) (.spT (.lf 59478091 59478091) (.lf 64526350 64641143))) (.lf 85125643 85125643))) (.spC (.spT (.spC (.spT (.lf 59437682 59437682) (.lf 64494889 64609746)) (.spT (.lf 59398776 59398776) (.lf 64431936 64546793))) (.lf 85010012 85010012)) (.spT (.spC (.spT (.lf 59361368 59361368) (.lf 64400491 64515378)) (.spT (.lf 59325450 59325450) (.lf 64369045 64483933))) (.lf 84902968 84902968)))) (.spC (.spC (.spT (.spC (.spT (.lf 59291016 59291016) (.lf 64337630 64447662)) (.spT (.lf 59258061 59258061) (.lf 64306215 64384832))) (.lf 84804437 84804437)) (.spT (.spC (.spT (.lf 59226579 59226579) (.lf 64274831 64353479)) (.spT (.lf 59196564 59196564) (.lf 64243447 64322094))) (.lf 84714351 84714351))) (.spC (.spT (.spC (.spT (.lf 59168011 59168011) (.lf 64212093 64290771)) (.spT (.lf 59140916 59140916) (.lf 64180740 64259418))) (.lf 84632648 84632648)) (.spT (.spC (.spT (.lf 59115273 59115273) (.lf 64149417 64228126)) (.spT (.lf 59091079 59091079) (.lf 64149417 64196803))) (.lf 84559272 84559272))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59068329 59068329) (.lf 64118582 64192312)) (.spT (.lf 59047019 59047019) (.lf 64087274 64161004))) (.lf 84494173 84494173)) (.spT (.spC (.spT (.lf 59027147 59027147) (.lf 64087274 64129727)) (.spT (.lf 59008707 59008707) (.lf 64055996 64098449))) (.lf 84437308 84437308))) (.spC (.spT (.spC (.spT (.lf 58991698 58991698) (.lf 64055996 64093496)) (.spT (.lf 58976117 58976117) (.lf 64024719 64062218))) (.lf 84388637 84388637)) (.spT (.spC (.spT (.lf 58961960 58961960) (.lf 64024734 64062234)) (.spT (.lf 58949226 58949226) (.lf 63993472 64030972))) (.lf 84348128 84348128)))) (.spC (.spC (.spT (.spC (.spT (.lf 58937912 58937912) (.lf 63993503 64031002)) (.spT (.lf 58928017 58928017) (.lf 63962256 63999755))) (.lf 84315754 84315754)) (.spT (.spC (.spT (.lf 58919538 58919538) (.lf 63962256 63994807)) (.spT (.lf 58912475 58912475) (.lf 63962256 63994807))) (.lf 84291492 84291492))) (.spC (.spT (.spC (.spT (.lf 58906825 58906825) (.lf 63962271 63968539)) (.spT (.lf 58902589 58902589) (.lf 63962271 63968539))) (.lf 84275326 84275326)) (.spT (.spC (.spT (.lf 58899765 58899765) (.lf 63962271 63963593)) (.spT (.lf 58898353 58898353) (.lf 63962271 63963593))) (.lf 84267246 84267246)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p0 c4_B0a_sub_231_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p2 c4_B0a_sub_231_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p4 c4_B0a_sub_231_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p6 c4_B0a_sub_231_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p8 c4_B0a_sub_231_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p10 c4_B0a_sub_231_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246352042330023578054632144896, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p12 c4_B0a_sub_231_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246971012349666268192081707008, 0, true⟩) (by decide +kernel) c4_B0a_sub_231_p14 c4_B0a_sub_231_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39069241 39069241) (.lf 49338828 49338828)) (.spT (.lf 39039770 39039770) (.lf 49301610 49301610))) (.spC (.spT (.lf 39011300 39011300) (.lf 49265656 49265656)) (.spT (.lf 38983824 38983824) (.lf 49230958 49230958)))) (.spC (.spC (.spT (.lf 38957338 38957338) (.lf 49197510 49197510)) (.spT (.lf 38931838 38931838) (.lf 49165307 49165307))) (.spC (.spT (.lf 38907319 38907319) (.lf 49134344 49134344)) (.spT (.lf 38883778 38883778) (.lf 49104614 49104614))))) (.spC (.spC (.spC (.spT (.lf 38861209 38861209) (.lf 49076112 49076112)) (.spT (.lf 38839609 38839609) (.lf 49048835 49048835))) (.spC (.spT (.lf 38818974 38818974) (.lf 49022777 49022777)) (.spT (.lf 38799302 38799302) (.lf 48997933 48997933)))) (.spC (.spC (.spT (.lf 38780587 38780587) (.lf 48974299 48974299)) (.spT (.lf 38762828 38762828) (.lf 48951872 48951872))) (.spC (.spT (.lf 38746021 38746021) (.lf 48930647 48930647)) (.spT (.lf 38730163 38730163) (.lf 48910621 48910621)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38715252 38715252) (.lf 48891791 48891791)) (.spT (.lf 38701285 38701285) (.lf 48874152 48874152))) (.spC (.spT (.lf 38688260 38688260) (.lf 48857703 48857703)) (.spT (.lf 38676175 38676175) (.lf 48842441 48842441)))) (.spC (.spC (.spT (.lf 38665026 38665026) (.lf 48828362 48828362)) (.spT (.lf 38654814 38654814) (.lf 48815465 48815465))) (.spC (.spT (.lf 38645535 38645535) (.lf 48803748 48803748)) (.spT (.lf 38637189 38637189) (.lf 48793207 48793207))))) (.spC (.spC (.spC (.spT (.lf 38629773 38629773) (.lf 48783843 48783843)) (.spT (.lf 38623287 38623287) (.lf 48775652 48775652))) (.spC (.spT (.lf 38617730 38617730) (.lf 48768634 48768634)) (.spT (.lf 38613100 38613100) (.lf 48762788 48762788)))) (.spC (.spC (.spT (.lf 38609398 38609398) (.lf 48758111 48758111)) (.spT (.lf 38606621 38606621) (.lf 48754605 48754605))) (.spC (.spT (.lf 38604770 38604770) (.lf 48752268 48752268)) (.spT (.lf 38603845 38603845) (.lf 48751099 48751099))))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 61914766 61914766) (.lf 67087266 67385842)) (.spT (.lf 61815034 61815034) (.lf 66989041 67254876))) (.lf 88510408 88510408)) (.spT (.spC (.spT (.lf 61717250 61717250) (.lf 66858458 67141583)) (.spT (.lf 61621393 61621393) (.lf 66793167 67043645))) (.lf 88230599 88230599))) (.spC (.spT (.spC (.spT (.lf 61527446 61527446) (.lf 66695356 66961716)) (.spT (.lf 61435389 61435389) (.lf 66597753 66864113))) (.lf 87961769 87961769)) (.spT (.spC (.spT (.lf 61345205 61345205) (.lf 66467854 66746267)) (.spT (.lf 61256875 61256875) (.lf 66402944 66648902))) (.lf 87703707 87703707)))) (.spC (.spC (.spT (.spC (.spT (.lf 61170383 61170383) (.lf 66306174 66535103)) (.spT (.lf 61085712 61085712) (.lf 66209093 66438022))) (.lf 87456212 87456212)) (.spT (.spC (.spT (.lf 61002846 61002846) (.lf 66144562 66358387)) (.spT (.lf 60921769 60921769) (.lf 66047765 66261590))) (.lf 87219091 87219091))) (.spC (.spT (.spC (.spT (.lf 60842465 60842465) (.lf 65950889 66180128)) (.spT (.lf 60764919 60764919) (.lf 65886515 66083567))) (.lf 86992163 86992163)) (.spT (.spC (.spT (.lf 60689117 60689117) (.lf 65790111 66014386)) (.spT (.lf 60615044 60615044) (.lf 65758003 65950169))) (.lf 86775257 86775257))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 60542688 60542688) (.lf 65662587 65855071)) (.spT (.lf 60472033 60472033) (.lf 65566496 65758980))) (.lf 86568209 86568209)) (.spT (.spC (.spT (.lf 60403068 60403068) (.lf 65502497 65690007)) (.spT (.lf 60335779 60335779) (.lf 65438561 65626071))) (.lf 86370865 86370865))) (.spC (.spT (.spC (.spT (.lf 60270153 60270153) (.lf 65374687 65552226)) (.spT (.lf 60206180 60206180) (.lf 65278970 65456509))) (.lf 86183080 86183080)) (.spT (.spC (.spT (.lf 60143848 60143848) (.lf 65215237 65402959)) (.spT (.lf 60083144 60083144) (.lf 65151581 65339303))) (.lf 86004716 86004716)))) (.spC (.spC (.spT (.spC (.spT (.lf 60024059 60024059) (.lf 65120232 65261050)) (.spT (.lf 59966581 59966581) (.lf 65024934 65197518))) (.lf 85835643 85835643)) (.spT (.spC (.spT (.lf 59910700 59910700) (.lf 64993215 65144213)) (.spT (.lf 59856406 59856406) (.lf 64929776 65080774))) (.lf 85675741 85675741))) (.spC (.spT (.spC (.spT (.lf 59803689 59803689) (.lf 64866306 65017366)) (.spT (.lf 59752541 59752541) (.lf 64802991 64954051))) (.lf 85524893 85524893)) (.spT (.spC (.spT (.lf 59702951 59702951) (.lf 64771333 64922440)) (.spT (.lf 59654912 59654912) (.lf 64739722 64859217))) (.lf 85382993 85382993)))))) = true) ∧
    (evalC4Tree fn4_B0a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59608414 59608414) (.lf 64652486 64798801)) (.spT (.lf 59563450 59563450) (.lf 64620917 64735664))) (.lf 85249941 85249941)) (.spT (.spC (.spT (.lf 59520012 59520012) (.lf 64589395 64704187)) (.spT (.lf 59478091 59478091) (.lf 64526350 64641143))) (.lf 85125643 85125643))) (.spC (.spT (.spC (.spT (.lf 59437682 59437682) (.lf 64494889 64609746)) (.spT (.lf 59398776 59398776) (.lf 64431936 64546793))) (.lf 85010012 85010012)) (.spT (.spC (.spT (.lf 59361368 59361368) (.lf 64400491 64515378)) (.spT (.lf 59325450 59325450) (.lf 64369045 64483933))) (.lf 84902968 84902968)))) (.spC (.spC (.spT (.spC (.spT (.lf 59291016 59291016) (.lf 64337630 64447662)) (.spT (.lf 59258061 59258061) (.lf 64306215 64384832))) (.lf 84804437 84804437)) (.spT (.spC (.spT (.lf 59226579 59226579) (.lf 64274831 64353479)) (.spT (.lf 59196564 59196564) (.lf 64243447 64322094))) (.lf 84714351 84714351))) (.spC (.spT (.spC (.spT (.lf 59168011 59168011) (.lf 64212093 64290771)) (.spT (.lf 59140916 59140916) (.lf 64180740 64259418))) (.lf 84632648 84632648)) (.spT (.spC (.spT (.lf 59115273 59115273) (.lf 64149417 64228126)) (.spT (.lf 59091079 59091079) (.lf 64149417 64196803))) (.lf 84559272 84559272))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59068329 59068329) (.lf 64118582 64192312)) (.spT (.lf 59047019 59047019) (.lf 64087274 64161004))) (.lf 84494173 84494173)) (.spT (.spC (.spT (.lf 59027147 59027147) (.lf 64087274 64129727)) (.spT (.lf 59008707 59008707) (.lf 64055996 64098449))) (.lf 84437308 84437308))) (.spC (.spT (.spC (.spT (.lf 58991698 58991698) (.lf 64055996 64093496)) (.spT (.lf 58976117 58976117) (.lf 64024719 64062218))) (.lf 84388637 84388637)) (.spT (.spC (.spT (.lf 58961960 58961960) (.lf 64024734 64062234)) (.spT (.lf 58949226 58949226) (.lf 63993472 64030972))) (.lf 84348128 84348128)))) (.spC (.spC (.spT (.spC (.spT (.lf 58937912 58937912) (.lf 63993503 64031002)) (.spT (.lf 58928017 58928017) (.lf 63962256 63999755))) (.lf 84315754 84315754)) (.spT (.spC (.spT (.lf 58919538 58919538) (.lf 63962256 63994807)) (.spT (.lf 58912475 58912475) (.lf 63962256 63994807))) (.lf 84291492 84291492))) (.spC (.spT (.spC (.spT (.lf 58906825 58906825) (.lf 63962271 63968539)) (.spT (.lf 58902589 58902589) (.lf 63962271 63968539))) (.lf 84275326 84275326)) (.spT (.spC (.spT (.lf 58899765 58899765) (.lf 63962271 63963593)) (.spT (.lf 58898353 58898353) (.lf 63962271 63963593))) (.lf 84267246 84267246)))))) = true) :=
  ⟨c4_B0a_sub_229, c4_B0a_sub_230, c4_B0a_sub_231⟩
