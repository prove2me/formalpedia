-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P10_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:35.590364+00:00
-- url     : https://prove2.me/submissions/91d03283-e5e3-4f75-a135-41115b914114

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_184_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68592978 68592978) (.lf 90353454 90353454)) (.spT (.lf 68376134 68376134) (.lf 90067818 90067818))) (.spC (.spT (.lf 68167799 68167799) (.lf 89793391 89793391)) (.spT (.lf 67967808 67967808) (.lf 89529956 89529956)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_184_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67776006 67776006) (.lf 89277306 89277306)) (.spT (.lf 67592245 67592245) (.lf 89035248 89035248))) (.spC (.spT (.lf 67416382 67416382) (.lf 88803595 88803595)) (.spT (.lf 67248286 67248286) (.lf 88582172 88582172)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_184_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67087830 67087830) (.lf 88370812 88370812)) (.spT (.lf 66934894 66934894) (.lf 88169359 88169359))) (.spC (.spT (.lf 66789366 66789366) (.lf 87977664 87977664)) (.spT (.lf 66651139 66651139) (.lf 87795586 87795586)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_184_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66520113 66520113) (.lf 87622993 87622993)) (.spT (.lf 66396193 66396193) (.lf 87459760 87459760))) (.spC (.spT (.lf 66279291 66279291) (.lf 87305772 87305772)) (.spT (.lf 66169323 66169323) (.lf 87160917 87160917)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_184_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 66066211 66066211) (.lf 87025095 87025095)) (.spT (.lf 65969884 65969884) (.lf 86898208 86898208))) (.spC (.spT (.lf 65880273 65880273) (.lf 86780170 86780170)) (.spT (.lf 65797317 65797317) (.lf 86670897 86670897)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_184_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65720959 65720959) (.lf 86570314 86570314)) (.spT (.lf 65651144 65651144) (.lf 86478352 86478352))) (.spC (.spT (.lf 65587827 65587827) (.lf 86394947 86394947)) (.spT (.lf 65530963 65530963) (.lf 86320044 86320044)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_184_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65480513 65480513) (.lf 86253589 86253589)) (.spT (.lf 65436444 65436444) (.lf 86195540 86195540))) (.spC (.spT (.lf 65398726 65398726) (.lf 86145856 86145856)) (.spT (.lf 65367333 65367333) (.lf 86104503 86104503)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_184_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65342243 65342243) (.lf 86071455 86071455)) (.spT (.lf 65323441 65323441) (.lf 86046688 86046688))) (.spC (.spT (.lf 65310913 65310913) (.lf 86030185 86030185)) (.spT (.lf 65304652 65304652) (.lf 86021937 86021937)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_184 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 68592978 68592978) (.lf 90353454 90353454)) (.spT (.lf 68376134 68376134) (.lf 90067818 90067818))) (.spC (.spT (.lf 68167799 68167799) (.lf 89793391 89793391)) (.spT (.lf 67967808 67967808) (.lf 89529956 89529956)))) (.spC (.spC (.spT (.lf 67776006 67776006) (.lf 89277306 89277306)) (.spT (.lf 67592245 67592245) (.lf 89035248 89035248))) (.spC (.spT (.lf 67416382 67416382) (.lf 88803595 88803595)) (.spT (.lf 67248286 67248286) (.lf 88582172 88582172))))) (.spC (.spC (.spC (.spT (.lf 67087830 67087830) (.lf 88370812 88370812)) (.spT (.lf 66934894 66934894) (.lf 88169359 88169359))) (.spC (.spT (.lf 66789366 66789366) (.lf 87977664 87977664)) (.spT (.lf 66651139 66651139) (.lf 87795586 87795586)))) (.spC (.spC (.spT (.lf 66520113 66520113) (.lf 87622993 87622993)) (.spT (.lf 66396193 66396193) (.lf 87459760 87459760))) (.spC (.spT (.lf 66279291 66279291) (.lf 87305772 87305772)) (.spT (.lf 66169323 66169323) (.lf 87160917 87160917)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66066211 66066211) (.lf 87025095 87025095)) (.spT (.lf 65969884 65969884) (.lf 86898208 86898208))) (.spC (.spT (.lf 65880273 65880273) (.lf 86780170 86780170)) (.spT (.lf 65797317 65797317) (.lf 86670897 86670897)))) (.spC (.spC (.spT (.lf 65720959 65720959) (.lf 86570314 86570314)) (.spT (.lf 65651144 65651144) (.lf 86478352 86478352))) (.spC (.spT (.lf 65587827 65587827) (.lf 86394947 86394947)) (.spT (.lf 65530963 65530963) (.lf 86320044 86320044))))) (.spC (.spC (.spC (.spT (.lf 65480513 65480513) (.lf 86253589 86253589)) (.spT (.lf 65436444 65436444) (.lf 86195540 86195540))) (.spC (.spT (.lf 65398726 65398726) (.lf 86145856 86145856)) (.spT (.lf 65367333 65367333) (.lf 86104503 86104503)))) (.spC (.spC (.spT (.lf 65342243 65342243) (.lf 86071455 86071455)) (.spT (.lf 65323441 65323441) (.lf 86046688 86046688))) (.spC (.spT (.lf 65310913 65310913) (.lf 86030185 86030185)) (.spT (.lf 65304652 65304652) (.lf 86021937 86021937))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B1a_sub_184_p0 c4_B1a_sub_184_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B1a_sub_184_p2 c4_B1a_sub_184_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B1a_sub_184_p4 c4_B1a_sub_184_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B1a_sub_184_p6 c4_B1a_sub_184_p7)))

private theorem c4_B1a_sub_185_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 112113930 112113930) (.lf 121494030 123721275)) (.spT (.lf 111759503 111759503) (.lf 121138091 123306012))) (.lf 166249310 166249310)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 111418983 111418983) (.lf 120784692 122865327)) (.spT (.lf 111092103 111092103) (.lf 120489663 122452287))) (.lf 165237709 165237709)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110778606 110778606) (.lf 120154493 122118872)) (.spT (.lf 110478251 110478251) (.lf 119861576 121708788))) (.lf 164306389 164306389)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 110190807 110190807) (.lf 119627242 121397030)) (.spT (.lf 109916057 109916057) (.lf 119335753 120988945))) (.lf 163452467 163452467)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109653794 109653794) (.lf 119105582 120739679)) (.spT (.lf 109403824 109403824) (.lf 118873294 120391247))) (.lf 162673353 162673353)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 109165961 109165961) (.lf 118583387 120119440)) (.spT (.lf 108940032 108940032) (.lf 118409850 119830213))) (.lf 161966726 161966726)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108725872 108725872) (.lf 118179255 119580468)) (.spT (.lf 108523327 108523327) (.lf 118063958 119292225))) (.lf 161330515 161330515)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 108332253 108332253) (.lf 117890816 119042151)) (.spT (.lf 108152512 108152512) (.lf 117718461 118812344))) (.lf 160762884 160762884)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p8 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107983978 107983978) (.lf 117515155 118557419)) (.spT (.lf 107826533 107826533) (.lf 117457942 118385781))) (.lf 160262217 160262217)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p9 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107680066 107680066) (.lf 117285857 118193486)) (.spT (.lf 107544476 107544476) (.lf 117171655 118022182))) (.lf 159827105 159827105)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p10 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107419669 107419669) (.lf 117057006 117830524)) (.spT (.lf 107305559 107305559) (.lf 116943027 117716545))) (.lf 159456339 159456339)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p11 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107202068 107202068) (.lf 116926931 117555864)) (.spT (.lf 107109124 107109124) (.lf 116812800 117384667))) (.lf 159148895 159148895)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p12 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107026666 107026666) (.lf 116756874 117252765)) (.spT (.lf 106954636 106954636) (.lf 116756874 117195783))) (.lf 158903934 158903934)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p13 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106892986 106892986) (.lf 116699864 117061645)) (.spT (.lf 106841674 106841674) (.lf 116699864 117004690))) (.lf 158720790 158720790)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p14 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106800666 106800666) (.lf 116699892 116917552)) (.spT (.lf 106769934 106769934) (.lf 116642937 116803642))) (.lf 158598967 158598967)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_185_p15 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106749458 106749458) (.lf 116699892 116783479)) (.spT (.lf 106739223 106739223) (.lf 116699892 116726525))) (.lf 158538137 158538137)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_185 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 112113930 112113930) (.lf 121494030 123721275)) (.spT (.lf 111759503 111759503) (.lf 121138091 123306012))) (.lf 166249310 166249310)) (.spT (.spC (.spT (.lf 111418983 111418983) (.lf 120784692 122865327)) (.spT (.lf 111092103 111092103) (.lf 120489663 122452287))) (.lf 165237709 165237709))) (.spC (.spT (.spC (.spT (.lf 110778606 110778606) (.lf 120154493 122118872)) (.spT (.lf 110478251 110478251) (.lf 119861576 121708788))) (.lf 164306389 164306389)) (.spT (.spC (.spT (.lf 110190807 110190807) (.lf 119627242 121397030)) (.spT (.lf 109916057 109916057) (.lf 119335753 120988945))) (.lf 163452467 163452467)))) (.spC (.spC (.spT (.spC (.spT (.lf 109653794 109653794) (.lf 119105582 120739679)) (.spT (.lf 109403824 109403824) (.lf 118873294 120391247))) (.lf 162673353 162673353)) (.spT (.spC (.spT (.lf 109165961 109165961) (.lf 118583387 120119440)) (.spT (.lf 108940032 108940032) (.lf 118409850 119830213))) (.lf 161966726 161966726))) (.spC (.spT (.spC (.spT (.lf 108725872 108725872) (.lf 118179255 119580468)) (.spT (.lf 108523327 108523327) (.lf 118063958 119292225))) (.lf 161330515 161330515)) (.spT (.spC (.spT (.lf 108332253 108332253) (.lf 117890816 119042151)) (.spT (.lf 108152512 108152512) (.lf 117718461 118812344))) (.lf 160762884 160762884))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 107983978 107983978) (.lf 117515155 118557419)) (.spT (.lf 107826533 107826533) (.lf 117457942 118385781))) (.lf 160262217 160262217)) (.spT (.spC (.spT (.lf 107680066 107680066) (.lf 117285857 118193486)) (.spT (.lf 107544476 107544476) (.lf 117171655 118022182))) (.lf 159827105 159827105))) (.spC (.spT (.spC (.spT (.lf 107419669 107419669) (.lf 117057006 117830524)) (.spT (.lf 107305559 107305559) (.lf 116943027 117716545))) (.lf 159456339 159456339)) (.spT (.spC (.spT (.lf 107202068 107202068) (.lf 116926931 117555864)) (.spT (.lf 107109124 107109124) (.lf 116812800 117384667))) (.lf 159148895 159148895)))) (.spC (.spC (.spT (.spC (.spT (.lf 107026666 107026666) (.lf 116756874 117252765)) (.spT (.lf 106954636 106954636) (.lf 116756874 117195783))) (.lf 158903934 158903934)) (.spT (.spC (.spT (.lf 106892986 106892986) (.lf 116699864 117061645)) (.spT (.lf 106841674 106841674) (.lf 116699864 117004690))) (.lf 158720790 158720790))) (.spC (.spT (.spC (.spT (.lf 106800666 106800666) (.lf 116699892 116917552)) (.spT (.lf 106769934 106769934) (.lf 116642937 116803642))) (.lf 158598967 158598967)) (.spT (.spC (.spT (.lf 106749458 106749458) (.lf 116699892 116783479)) (.spT (.lf 106739223 106739223) (.lf 116699892 116726525))) (.lf 158538137 158538137)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p0 c4_B1a_sub_185_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p2 c4_B1a_sub_185_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423240471827143418021748861304832, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p4 c4_B1a_sub_185_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p6 c4_B1a_sub_185_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p8 c4_B1a_sub_185_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p10 c4_B1a_sub_185_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p12 c4_B1a_sub_185_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B1a_sub_185_p14 c4_B1a_sub_185_p15))))

private theorem c4_B1a_sub_186_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209700789 209700789) (.lf 227836902 232841501)) (.spT (.lf 208424793 208424793) (.lf 226614958 231286301))) (.lf 317341412 317341412)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_186_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 207250059 207250059) (.lf 225509774 229737127)) (.spT (.lf 206172954 206172954) (.lf 224520214 228417714))) (.lf 313773501 313773501)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_186_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205190209 205190209) (.lf 223660353 227095865)) (.spT (.lf 204298895 204298895) (.lf 222787532 226004839))) (.lf 310788741 310788741)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_186_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 203496402 203496402) (.lf 222027795 225041547)) (.spT (.lf 202780413 202780413) (.lf 221486264 224066790))) (.lf 308351465 308351465)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_186_p4 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202148889 202148889) (.lf 220881407 223197588)) (.spT (.lf 201600055 201600055) (.lf 220450839 222444094))) (.lf 306433463 306433463)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_186_p5 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 201132384 201132384) (.lf 220128228 221740241)) (.spT (.lf 200744586 200744586) (.lf 219806246 221203605))) (.lf 305013108 305013108)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_186_p6 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200435601 200435601) (.lf 219698708 220674521)) (.spT (.lf 200204590 200204590) (.lf 219591590 220353168))) (.lf 304074700 304074700)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_186_p7 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200050926 200050926) (.lf 219484473 219998883)) (.spT (.lf 199974198 199974198) (.lf 219591590 219784647))) (.lf 303608017 303608017)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_186 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 209700789 209700789) (.lf 227836902 232841501)) (.spT (.lf 208424793 208424793) (.lf 226614958 231286301))) (.lf 317341412 317341412)) (.spT (.spC (.spT (.lf 207250059 207250059) (.lf 225509774 229737127)) (.spT (.lf 206172954 206172954) (.lf 224520214 228417714))) (.lf 313773501 313773501))) (.spC (.spT (.spC (.spT (.lf 205190209 205190209) (.lf 223660353 227095865)) (.spT (.lf 204298895 204298895) (.lf 222787532 226004839))) (.lf 310788741 310788741)) (.spT (.spC (.spT (.lf 203496402 203496402) (.lf 222027795 225041547)) (.spT (.lf 202780413 202780413) (.lf 221486264 224066790))) (.lf 308351465 308351465)))) (.spC (.spC (.spT (.spC (.spT (.lf 202148889 202148889) (.lf 220881407 223197588)) (.spT (.lf 201600055 201600055) (.lf 220450839 222444094))) (.lf 306433463 306433463)) (.spT (.spC (.spT (.lf 201132384 201132384) (.lf 220128228 221740241)) (.spT (.lf 200744586 200744586) (.lf 219806246 221203605))) (.lf 305013108 305013108))) (.spC (.spT (.spC (.spT (.lf 200435601 200435601) (.lf 219698708 220674521)) (.spT (.lf 200204590 200204590) (.lf 219591590 220353168))) (.lf 304074700 304074700)) (.spT (.spC (.spT (.lf 200050926 200050926) (.lf 219484473 219998883)) (.spT (.lf 199974198 199974198) (.lf 219591590 219784647))) (.lf 303608017 303608017))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B1a_sub_186_p0 c4_B1a_sub_186_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B1a_sub_186_p2 c4_B1a_sub_186_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B1a_sub_186_p4 c4_B1a_sub_186_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B1a_sub_186_p6 c4_B1a_sub_186_p7)))

private theorem c4_B1a_sub_187_p0 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 396434583 406576862) (.lf 437445057 449296106)) (.spT (.lf 391724641 400604495) (.lf 433181460 443753430))) (.lf 598293204 617376576)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_187_p1 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 389625530 396816396) (.lf 429931619 438801906)) (.spT (.lf 386135867 392497653) (.lf 427001218 434196991))) (.lf 591173743 604191375)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_187_p2 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 385033061 389140298) (.lf 425781700 430720543)) (.spT (.lf 383907233 386771927) (.lf 424536724 428230591))) (.lf 587026324 595088222)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_187_p3 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 383159878 385471404) (.lf 423710276 426021801)) (.spT (.lf 383347060 384002658) (.lf 423917267 424572865))) (.lf 585597341 587494884)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_187 :
    evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 396434583 406576862) (.lf 437445057 449296106)) (.spT (.lf 391724641 400604495) (.lf 433181460 443753430))) (.lf 598293204 617376576)) (.spT (.spC (.spT (.lf 389625530 396816396) (.lf 429931619 438801906)) (.spT (.lf 386135867 392497653) (.lf 427001218 434196991))) (.lf 591173743 604191375))) (.spC (.spT (.spC (.spT (.lf 385033061 389140298) (.lf 425781700 430720543)) (.spT (.lf 383907233 386771927) (.lf 424536724 428230591))) (.lf 587026324 595088222)) (.spT (.spC (.spT (.lf 383159878 385471404) (.lf 423710276 426021801)) (.spT (.lf 383347060 384002658) (.lf 423917267 424572865))) (.lf 585597341 587494884)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B1a_sub_187_p0 c4_B1a_sub_187_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B1a_sub_187_p2 c4_B1a_sub_187_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 68592978 68592978) (.lf 90353454 90353454)) (.spT (.lf 68376134 68376134) (.lf 90067818 90067818))) (.spC (.spT (.lf 68167799 68167799) (.lf 89793391 89793391)) (.spT (.lf 67967808 67967808) (.lf 89529956 89529956)))) (.spC (.spC (.spT (.lf 67776006 67776006) (.lf 89277306 89277306)) (.spT (.lf 67592245 67592245) (.lf 89035248 89035248))) (.spC (.spT (.lf 67416382 67416382) (.lf 88803595 88803595)) (.spT (.lf 67248286 67248286) (.lf 88582172 88582172))))) (.spC (.spC (.spC (.spT (.lf 67087830 67087830) (.lf 88370812 88370812)) (.spT (.lf 66934894 66934894) (.lf 88169359 88169359))) (.spC (.spT (.lf 66789366 66789366) (.lf 87977664 87977664)) (.spT (.lf 66651139 66651139) (.lf 87795586 87795586)))) (.spC (.spC (.spT (.lf 66520113 66520113) (.lf 87622993 87622993)) (.spT (.lf 66396193 66396193) (.lf 87459760 87459760))) (.spC (.spT (.lf 66279291 66279291) (.lf 87305772 87305772)) (.spT (.lf 66169323 66169323) (.lf 87160917 87160917)))))) (.spC (.spC (.spC (.spC (.spT (.lf 66066211 66066211) (.lf 87025095 87025095)) (.spT (.lf 65969884 65969884) (.lf 86898208 86898208))) (.spC (.spT (.lf 65880273 65880273) (.lf 86780170 86780170)) (.spT (.lf 65797317 65797317) (.lf 86670897 86670897)))) (.spC (.spC (.spT (.lf 65720959 65720959) (.lf 86570314 86570314)) (.spT (.lf 65651144 65651144) (.lf 86478352 86478352))) (.spC (.spT (.lf 65587827 65587827) (.lf 86394947 86394947)) (.spT (.lf 65530963 65530963) (.lf 86320044 86320044))))) (.spC (.spC (.spC (.spT (.lf 65480513 65480513) (.lf 86253589 86253589)) (.spT (.lf 65436444 65436444) (.lf 86195540 86195540))) (.spC (.spT (.lf 65398726 65398726) (.lf 86145856 86145856)) (.spT (.lf 65367333 65367333) (.lf 86104503 86104503)))) (.spC (.spC (.spT (.lf 65342243 65342243) (.lf 86071455 86071455)) (.spT (.lf 65323441 65323441) (.lf 86046688 86046688))) (.spC (.spT (.lf 65310913 65310913) (.lf 86030185 86030185)) (.spT (.lf 65304652 65304652) (.lf 86021937 86021937))))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 112113930 112113930) (.lf 121494030 123721275)) (.spT (.lf 111759503 111759503) (.lf 121138091 123306012))) (.lf 166249310 166249310)) (.spT (.spC (.spT (.lf 111418983 111418983) (.lf 120784692 122865327)) (.spT (.lf 111092103 111092103) (.lf 120489663 122452287))) (.lf 165237709 165237709))) (.spC (.spT (.spC (.spT (.lf 110778606 110778606) (.lf 120154493 122118872)) (.spT (.lf 110478251 110478251) (.lf 119861576 121708788))) (.lf 164306389 164306389)) (.spT (.spC (.spT (.lf 110190807 110190807) (.lf 119627242 121397030)) (.spT (.lf 109916057 109916057) (.lf 119335753 120988945))) (.lf 163452467 163452467)))) (.spC (.spC (.spT (.spC (.spT (.lf 109653794 109653794) (.lf 119105582 120739679)) (.spT (.lf 109403824 109403824) (.lf 118873294 120391247))) (.lf 162673353 162673353)) (.spT (.spC (.spT (.lf 109165961 109165961) (.lf 118583387 120119440)) (.spT (.lf 108940032 108940032) (.lf 118409850 119830213))) (.lf 161966726 161966726))) (.spC (.spT (.spC (.spT (.lf 108725872 108725872) (.lf 118179255 119580468)) (.spT (.lf 108523327 108523327) (.lf 118063958 119292225))) (.lf 161330515 161330515)) (.spT (.spC (.spT (.lf 108332253 108332253) (.lf 117890816 119042151)) (.spT (.lf 108152512 108152512) (.lf 117718461 118812344))) (.lf 160762884 160762884))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 107983978 107983978) (.lf 117515155 118557419)) (.spT (.lf 107826533 107826533) (.lf 117457942 118385781))) (.lf 160262217 160262217)) (.spT (.spC (.spT (.lf 107680066 107680066) (.lf 117285857 118193486)) (.spT (.lf 107544476 107544476) (.lf 117171655 118022182))) (.lf 159827105 159827105))) (.spC (.spT (.spC (.spT (.lf 107419669 107419669) (.lf 117057006 117830524)) (.spT (.lf 107305559 107305559) (.lf 116943027 117716545))) (.lf 159456339 159456339)) (.spT (.spC (.spT (.lf 107202068 107202068) (.lf 116926931 117555864)) (.spT (.lf 107109124 107109124) (.lf 116812800 117384667))) (.lf 159148895 159148895)))) (.spC (.spC (.spT (.spC (.spT (.lf 107026666 107026666) (.lf 116756874 117252765)) (.spT (.lf 106954636 106954636) (.lf 116756874 117195783))) (.lf 158903934 158903934)) (.spT (.spC (.spT (.lf 106892986 106892986) (.lf 116699864 117061645)) (.spT (.lf 106841674 106841674) (.lf 116699864 117004690))) (.lf 158720790 158720790))) (.spC (.spT (.spC (.spT (.lf 106800666 106800666) (.lf 116699892 116917552)) (.spT (.lf 106769934 106769934) (.lf 116642937 116803642))) (.lf 158598967 158598967)) (.spT (.spC (.spT (.lf 106749458 106749458) (.lf 116699892 116783479)) (.spT (.lf 106739223 106739223) (.lf 116699892 116726525))) (.lf 158538137 158538137)))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 209700789 209700789) (.lf 227836902 232841501)) (.spT (.lf 208424793 208424793) (.lf 226614958 231286301))) (.lf 317341412 317341412)) (.spT (.spC (.spT (.lf 207250059 207250059) (.lf 225509774 229737127)) (.spT (.lf 206172954 206172954) (.lf 224520214 228417714))) (.lf 313773501 313773501))) (.spC (.spT (.spC (.spT (.lf 205190209 205190209) (.lf 223660353 227095865)) (.spT (.lf 204298895 204298895) (.lf 222787532 226004839))) (.lf 310788741 310788741)) (.spT (.spC (.spT (.lf 203496402 203496402) (.lf 222027795 225041547)) (.spT (.lf 202780413 202780413) (.lf 221486264 224066790))) (.lf 308351465 308351465)))) (.spC (.spC (.spT (.spC (.spT (.lf 202148889 202148889) (.lf 220881407 223197588)) (.spT (.lf 201600055 201600055) (.lf 220450839 222444094))) (.lf 306433463 306433463)) (.spT (.spC (.spT (.lf 201132384 201132384) (.lf 220128228 221740241)) (.spT (.lf 200744586 200744586) (.lf 219806246 221203605))) (.lf 305013108 305013108))) (.spC (.spT (.spC (.spT (.lf 200435601 200435601) (.lf 219698708 220674521)) (.spT (.lf 200204590 200204590) (.lf 219591590 220353168))) (.lf 304074700 304074700)) (.spT (.spC (.spT (.lf 200050926 200050926) (.lf 219484473 219998883)) (.spT (.lf 199974198 199974198) (.lf 219591590 219784647))) (.lf 303608017 303608017))))) = true) ∧
    (evalC4Tree fn4_B1a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 396434583 406576862) (.lf 437445057 449296106)) (.spT (.lf 391724641 400604495) (.lf 433181460 443753430))) (.lf 598293204 617376576)) (.spT (.spC (.spT (.lf 389625530 396816396) (.lf 429931619 438801906)) (.spT (.lf 386135867 392497653) (.lf 427001218 434196991))) (.lf 591173743 604191375))) (.spC (.spT (.spC (.spT (.lf 385033061 389140298) (.lf 425781700 430720543)) (.spT (.lf 383907233 386771927) (.lf 424536724 428230591))) (.lf 587026324 595088222)) (.spT (.spC (.spT (.lf 383159878 385471404) (.lf 423710276 426021801)) (.spT (.lf 383347060 384002658) (.lf 423917267 424572865))) (.lf 585597341 587494884)))) = true) :=
  ⟨c4_B1a_sub_184, c4_B1a_sub_185, c4_B1a_sub_186, c4_B1a_sub_187⟩
