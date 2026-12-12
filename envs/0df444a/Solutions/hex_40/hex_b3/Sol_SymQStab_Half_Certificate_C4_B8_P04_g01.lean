-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:35.197326+00:00
-- url     : https://prove2.me/submissions/c9caa7df-948f-4ef8-b936-38190da1c027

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

private theorem c4_B8_sub_107_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68406799 75639169) (.lf 79240455 87710957)) (.spT (.lf 68273322 75198877) (.lf 79085839 87247110))) (.spC (.spT (.lf 68206779 75133689) (.lf 79008757 86861551)) (.spT (.lf 68140236 74759722) (.lf 78931676 86476143)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_107_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68007279 74397474) (.lf 78777662 86091033)) (.spT (.lf 67940865 74024237) (.lf 78700731 85706377))) (.spC (.spT (.lf 67874582 73651353) (.lf 78623950 85322096)) (.spT (.lf 67808298 73278844) (.lf 78547169 84938190)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_107_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67775737 72979688) (.lf 78509450 84633435)) (.spT (.lf 67709549 72646057) (.lf 78432781 84288423))) (.spC (.spT (.lf 67676553 72651731) (.lf 78394559 83982194)) (.spT (.lf 67676553 72345502) (.lf 78394559 83675965)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_107_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67643491 72044602) (.lf 78356261 83369531)) (.spT (.lf 67610462 71782313) (.lf 78318001 83101712))) (.spC (.spT (.lf 67610478 71476455) (.lf 78318020 82795856)) (.spT (.lf 67610478 71208767) (.lf 78318020 82528168)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_107_p4 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67609881 70948439) (.lf 78317329 82267741)) (.spT (.lf 67609881 70718994) (.lf 78317329 82038295))) (.spC (.spT (.lf 67642910 70483851) (.lf 78355588 81808682)) (.spT (.lf 67675939 70554990) (.lf 78393848 81579125)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_107_p5 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67708839 70320801) (.lf 78431958 81350295)) (.spT (.lf 67741884 70085749) (.lf 78470236 81120626))) (.spC (.spT (.lf 67741884 69855856) (.lf 78470236 80890733)) (.spT (.lf 67808102 69653304) (.lf 78546942 80698968)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_107_p6 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 67874259 69450155) (.lf 78623576 80506596)) (.spT (.lf 67940542 69285796) (.lf 78700357 80353034))) (.spC (.spT (.lf 68007020 69236389) (.lf 78777363 80160593)) (.spT (.lf 68073498 69071698) (.lf 78854369 80006581)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_107_p7 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68173280 68901656) (.lf 78969954 79852568)) (.spT (.lf 68239888 68736643) (.lf 79047111 79698254))) (.spC (.spT (.lf 68373202 68715492) (.lf 79201537 79543828)) (.spT (.lf 68473407 68583548) (.lf 79317612 79427753)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_107 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 68406799 75639169) (.lf 79240455 87710957)) (.spT (.lf 68273322 75198877) (.lf 79085839 87247110))) (.spC (.spT (.lf 68206779 75133689) (.lf 79008757 86861551)) (.spT (.lf 68140236 74759722) (.lf 78931676 86476143)))) (.spC (.spC (.spT (.lf 68007279 74397474) (.lf 78777662 86091033)) (.spT (.lf 67940865 74024237) (.lf 78700731 85706377))) (.spC (.spT (.lf 67874582 73651353) (.lf 78623950 85322096)) (.spT (.lf 67808298 73278844) (.lf 78547169 84938190))))) (.spC (.spC (.spC (.spT (.lf 67775737 72979688) (.lf 78509450 84633435)) (.spT (.lf 67709549 72646057) (.lf 78432781 84288423))) (.spC (.spT (.lf 67676553 72651731) (.lf 78394559 83982194)) (.spT (.lf 67676553 72345502) (.lf 78394559 83675965)))) (.spC (.spC (.spT (.lf 67643491 72044602) (.lf 78356261 83369531)) (.spT (.lf 67610462 71782313) (.lf 78318001 83101712))) (.spC (.spT (.lf 67610478 71476455) (.lf 78318020 82795856)) (.spT (.lf 67610478 71208767) (.lf 78318020 82528168)))))) (.spC (.spC (.spC (.spC (.spT (.lf 67609881 70948439) (.lf 78317329 82267741)) (.spT (.lf 67609881 70718994) (.lf 78317329 82038295))) (.spC (.spT (.lf 67642910 70483851) (.lf 78355588 81808682)) (.spT (.lf 67675939 70554990) (.lf 78393848 81579125)))) (.spC (.spC (.spT (.lf 67708839 70320801) (.lf 78431958 81350295)) (.spT (.lf 67741884 70085749) (.lf 78470236 81120626))) (.spC (.spT (.lf 67741884 69855856) (.lf 78470236 80890733)) (.spT (.lf 67808102 69653304) (.lf 78546942 80698968))))) (.spC (.spC (.spC (.spT (.lf 67874259 69450155) (.lf 78623576 80506596)) (.spT (.lf 67940542 69285796) (.lf 78700357 80353034))) (.spC (.spT (.lf 68007020 69236389) (.lf 78777363 80160593)) (.spT (.lf 68073498 69071698) (.lf 78854369 80006581)))) (.spC (.spC (.spT (.lf 68173280 68901656) (.lf 78969954 79852568)) (.spT (.lf 68239888 68736643) (.lf 79047111 79698254))) (.spC (.spT (.lf 68373202 68715492) (.lf 79201537 79543828)) (.spT (.lf 68473407 68583548) (.lf 79317612 79427753))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B8_sub_107_p0 c4_B8_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B8_sub_107_p2 c4_B8_sub_107_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B8_sub_107_p4 c4_B8_sub_107_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B8_sub_107_p6 c4_B8_sub_107_p7)))

private theorem c4_B8_sub_108_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 122513225 135473969) (.lf 143868741 159077434)) (.spT (.lf 122035590 134163761) (.lf 143307849 157675205))) (.spC (.spT (.lf 121797704 132669873) (.lf 143028497 156135486)) (.spT (.lf 121678761 131435702) (.lf 142888820 154878399)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_108_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121442263 130786686) (.lf 142611098 153626745)) (.spT (.lf 121323783 129626340) (.lf 142471965 152444116))) (.spC (.spT (.lf 121264485 128593453) (.lf 142402331 151400077)) (.spT (.lf 121205303 127840101) (.lf 142332833 150357600)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_108_p2 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 120926734 126883629) (.lf 142332155 149401020)) (.spT (.lf 121044826 126236427) (.lf 142471152 148497545))) (.spC (.spT (.lf 121382619 125667208) (.lf 142541058 147660847)) (.spT (.lf 121560513 124938633) (.lf 142749960 146964506)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_108_p3 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 121797241 124477658) (.lf 143027953 146267072)) (.spT (.lf 121755461 123735997) (.lf 143307577 145568011))) (.spC (.spT (.lf 122273942 123413416) (.lf 143587749 145007668)) (.spT (.lf 122351250 122788652) (.lf 144008827 144446230)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_108 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 122513225 135473969) (.lf 143868741 159077434)) (.spT (.lf 122035590 134163761) (.lf 143307849 157675205))) (.spC (.spT (.lf 121797704 132669873) (.lf 143028497 156135486)) (.spT (.lf 121678761 131435702) (.lf 142888820 154878399)))) (.spC (.spC (.spT (.lf 121442263 130786686) (.lf 142611098 153626745)) (.spT (.lf 121323783 129626340) (.lf 142471965 152444116))) (.spC (.spT (.lf 121264485 128593453) (.lf 142402331 151400077)) (.spT (.lf 121205303 127840101) (.lf 142332833 150357600))))) (.spC (.spC (.spC (.spT (.lf 120926734 126883629) (.lf 142332155 149401020)) (.spT (.lf 121044826 126236427) (.lf 142471152 148497545))) (.spC (.spT (.lf 121382619 125667208) (.lf 142541058 147660847)) (.spT (.lf 121560513 124938633) (.lf 142749960 146964506)))) (.spC (.spC (.spT (.lf 121797241 124477658) (.lf 143027953 146267072)) (.spT (.lf 121755461 123735997) (.lf 143307577 145568011))) (.spC (.spT (.lf 122273942 123413416) (.lf 143587749 145007668)) (.spT (.lf 122351250 122788652) (.lf 144008827 144446230)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B8_sub_108_p0 c4_B8_sub_108_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B8_sub_108_p2 c4_B8_sub_108_p3))

private theorem c4_B8_sub_109_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 229270129 253382018) (.lf 271727560 300085193)) (.spT (.lf 227929368 248358303) (.lf 270138510 294788359))) (.spC (.spT (.lf 227487665 244759560) (.lf 269615010 290046457)) (.spT (.lf 227265509 241643207) (.lf 269351714 285833722)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_109_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 227486799 237947127) (.lf 311741169 326414216)) (.spT (.lf 227931544 235753261) (.lf 312350634 322282828))) (.spC (.spT (.lf 228598661 233252598) (.lf 270931746 276644011)) (.spT (.lf 229408457 231144228) (.lf 272522343 274258115)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_109 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 229270129 253382018) (.lf 271727560 300085193)) (.spT (.lf 227929368 248358303) (.lf 270138510 294788359))) (.spC (.spT (.lf 227487665 244759560) (.lf 269615010 290046457)) (.spT (.lf 227265509 241643207) (.lf 269351714 285833722)))) (.spC (.spC (.spT (.lf 227486799 237947127) (.lf 311741169 326414216)) (.spT (.lf 227931544 235753261) (.lf 312350634 322282828))) (.spC (.spT (.lf 228598661 233252598) (.lf 270931746 276644011)) (.spT (.lf 229408457 231144228) (.lf 272522343 274258115))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B8_sub_109_p0 c4_B8_sub_109_p1)

private theorem c4_B8_sub_110_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 440027477 483120198) (.spT (.lf 395505044 432595192) (.lf 438308620 478823054))) (.lf 603000617 666464980)) (.spT (.spC (.lf 436284411 467225556) (.spT (.lf 394723271 419698342) (.lf 436497440 464030113))) (.lf 600652026 643768550))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_110_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 395852445 414450098) (.lf 436802698 457959742)) (.spT (.lf 396629388 410075608) (.lf 437660014 452815844))) (.lf 601518577 626946327)) (.spT (.spC (.lf 439372125 448448884) (.lf 441959204 444999447)) (.lf 607101033 615203645))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_110 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 440027477 483120198) (.spT (.lf 395505044 432595192) (.lf 438308620 478823054))) (.lf 603000617 666464980)) (.spT (.spC (.lf 436284411 467225556) (.spT (.lf 394723271 419698342) (.lf 436497440 464030113))) (.lf 600652026 643768550))) (.spC (.spT (.spC (.spT (.lf 395852445 414450098) (.lf 436802698 457959742)) (.spT (.lf 396629388 410075608) (.lf 437660014 452815844))) (.lf 601518577 626946327)) (.spT (.spC (.lf 439372125 448448884) (.lf 441959204 444999447)) (.lf 607101033 615203645)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B8_sub_110_p0 c4_B8_sub_110_p1)

private theorem c4_B8_sub_111_p0 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 764611037 846419535) (.lf 843708730 935404440)) (.spT (.lf 763120567 818633836) (.lf 842064074 905800625))) (.lf 1150041212 1259767229)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_111_p1 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 764593570 797116741) (.lf 843689457 881156120)) (.spT (.lf 770590383 781581895) (.lf 850306629 862958897))) (.lf 1158740378 1194430208)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_111 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 764611037 846419535) (.lf 843708730 935404440)) (.spT (.lf 763120567 818633836) (.lf 842064074 905800625))) (.lf 1150041212 1259767229)) (.spT (.spC (.spT (.lf 764593570 797116741) (.lf 843689457 881156120)) (.spT (.lf 770590383 781581895) (.lf 850306629 862958897))) (.lf 1158740378 1194430208))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B8_sub_111_p0 c4_B8_sub_111_p1)

theorem c4_B8_sub_112 :
    evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1440824216 1587359327) (.lf 1719094987 1899640971)) (.spT (.lf 1453524919 1500746831) (.lf 1737367768 1793947136))) (.spC (.spT (.lf 1978314911 2189862173) (.lf 2220473790 2464856154)) (.spT (.lf 2001589204 2070867118) (.lf 2250749686 2330409287)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s2_1 _ _ _ _ _).trans (by decide +kernel)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 68406799 75639169) (.lf 79240455 87710957)) (.spT (.lf 68273322 75198877) (.lf 79085839 87247110))) (.spC (.spT (.lf 68206779 75133689) (.lf 79008757 86861551)) (.spT (.lf 68140236 74759722) (.lf 78931676 86476143)))) (.spC (.spC (.spT (.lf 68007279 74397474) (.lf 78777662 86091033)) (.spT (.lf 67940865 74024237) (.lf 78700731 85706377))) (.spC (.spT (.lf 67874582 73651353) (.lf 78623950 85322096)) (.spT (.lf 67808298 73278844) (.lf 78547169 84938190))))) (.spC (.spC (.spC (.spT (.lf 67775737 72979688) (.lf 78509450 84633435)) (.spT (.lf 67709549 72646057) (.lf 78432781 84288423))) (.spC (.spT (.lf 67676553 72651731) (.lf 78394559 83982194)) (.spT (.lf 67676553 72345502) (.lf 78394559 83675965)))) (.spC (.spC (.spT (.lf 67643491 72044602) (.lf 78356261 83369531)) (.spT (.lf 67610462 71782313) (.lf 78318001 83101712))) (.spC (.spT (.lf 67610478 71476455) (.lf 78318020 82795856)) (.spT (.lf 67610478 71208767) (.lf 78318020 82528168)))))) (.spC (.spC (.spC (.spC (.spT (.lf 67609881 70948439) (.lf 78317329 82267741)) (.spT (.lf 67609881 70718994) (.lf 78317329 82038295))) (.spC (.spT (.lf 67642910 70483851) (.lf 78355588 81808682)) (.spT (.lf 67675939 70554990) (.lf 78393848 81579125)))) (.spC (.spC (.spT (.lf 67708839 70320801) (.lf 78431958 81350295)) (.spT (.lf 67741884 70085749) (.lf 78470236 81120626))) (.spC (.spT (.lf 67741884 69855856) (.lf 78470236 80890733)) (.spT (.lf 67808102 69653304) (.lf 78546942 80698968))))) (.spC (.spC (.spC (.spT (.lf 67874259 69450155) (.lf 78623576 80506596)) (.spT (.lf 67940542 69285796) (.lf 78700357 80353034))) (.spC (.spT (.lf 68007020 69236389) (.lf 78777363 80160593)) (.spT (.lf 68073498 69071698) (.lf 78854369 80006581)))) (.spC (.spC (.spT (.lf 68173280 68901656) (.lf 78969954 79852568)) (.spT (.lf 68239888 68736643) (.lf 79047111 79698254))) (.spC (.spT (.lf 68373202 68715492) (.lf 79201537 79543828)) (.spT (.lf 68473407 68583548) (.lf 79317612 79427753))))))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 122513225 135473969) (.lf 143868741 159077434)) (.spT (.lf 122035590 134163761) (.lf 143307849 157675205))) (.spC (.spT (.lf 121797704 132669873) (.lf 143028497 156135486)) (.spT (.lf 121678761 131435702) (.lf 142888820 154878399)))) (.spC (.spC (.spT (.lf 121442263 130786686) (.lf 142611098 153626745)) (.spT (.lf 121323783 129626340) (.lf 142471965 152444116))) (.spC (.spT (.lf 121264485 128593453) (.lf 142402331 151400077)) (.spT (.lf 121205303 127840101) (.lf 142332833 150357600))))) (.spC (.spC (.spC (.spT (.lf 120926734 126883629) (.lf 142332155 149401020)) (.spT (.lf 121044826 126236427) (.lf 142471152 148497545))) (.spC (.spT (.lf 121382619 125667208) (.lf 142541058 147660847)) (.spT (.lf 121560513 124938633) (.lf 142749960 146964506)))) (.spC (.spC (.spT (.lf 121797241 124477658) (.lf 143027953 146267072)) (.spT (.lf 121755461 123735997) (.lf 143307577 145568011))) (.spC (.spT (.lf 122273942 123413416) (.lf 143587749 145007668)) (.spT (.lf 122351250 122788652) (.lf 144008827 144446230)))))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 229270129 253382018) (.lf 271727560 300085193)) (.spT (.lf 227929368 248358303) (.lf 270138510 294788359))) (.spC (.spT (.lf 227487665 244759560) (.lf 269615010 290046457)) (.spT (.lf 227265509 241643207) (.lf 269351714 285833722)))) (.spC (.spC (.spT (.lf 227486799 237947127) (.lf 311741169 326414216)) (.spT (.lf 227931544 235753261) (.lf 312350634 322282828))) (.spC (.spT (.lf 228598661 233252598) (.lf 270931746 276644011)) (.spT (.lf 229408457 231144228) (.lf 272522343 274258115))))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 440027477 483120198) (.spT (.lf 395505044 432595192) (.lf 438308620 478823054))) (.lf 603000617 666464980)) (.spT (.spC (.lf 436284411 467225556) (.spT (.lf 394723271 419698342) (.lf 436497440 464030113))) (.lf 600652026 643768550))) (.spC (.spT (.spC (.spT (.lf 395852445 414450098) (.lf 436802698 457959742)) (.spT (.lf 396629388 410075608) (.lf 437660014 452815844))) (.lf 601518577 626946327)) (.spT (.spC (.lf 439372125 448448884) (.lf 441959204 444999447)) (.lf 607101033 615203645)))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 764611037 846419535) (.lf 843708730 935404440)) (.spT (.lf 763120567 818633836) (.lf 842064074 905800625))) (.lf 1150041212 1259767229)) (.spT (.spC (.spT (.lf 764593570 797116741) (.lf 843689457 881156120)) (.spT (.lf 770590383 781581895) (.lf 850306629 862958897))) (.lf 1158740378 1194430208))) = true) ∧
    (evalC4Tree fn4_B8_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1440824216 1587359327) (.lf 1719094987 1899640971)) (.spT (.lf 1453524919 1500746831) (.lf 1737367768 1793947136))) (.spC (.spT (.lf 1978314911 2189862173) (.lf 2220473790 2464856154)) (.spT (.lf 2001589204 2070867118) (.lf 2250749686 2330409287)))) = true) :=
  ⟨c4_B8_sub_107, c4_B8_sub_108, c4_B8_sub_109, c4_B8_sub_110, c4_B8_sub_111, c4_B8_sub_112⟩
