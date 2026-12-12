-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P05_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:26:49.077636+00:00
-- url     : https://prove2.me/submissions/c0266d4d-2f85-4c88-b796-555d331f2bb8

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_123_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41968702 41968702) (.lf 46134413 47107018)) (.spT (.lf 41937044 41937044) (.lf 46111886 47039438))) (.spC (.spT (.lf 41906460 41906460) (.lf 46089382 46994418)) (.spT (.lf 41876945 41876945) (.lf 46089382 46949409)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_123_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41848494 41848494) (.lf 46066899 46904476)) (.spT (.lf 41821101 41821101) (.lf 46044405 46859489))) (.spC (.spT (.lf 41794763 41794763) (.lf 46044416 46814535)) (.spT (.lf 41769474 41769474) (.lf 46021934 46769570)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_123_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41745230 41745230) (.lf 46021934 46724626)) (.spT (.lf 41722027 41722027) (.lf 45999473 46679705))) (.spC (.spT (.lf 41699861 41699861) (.lf 45999473 46657244)) (.spT (.lf 41678729 41678729) (.lf 45999473 46612323)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_123_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41658626 41658626) (.lf 45977023 46567445)) (.spT (.lf 41639548 41639548) (.lf 45977023 46544996))) (.spC (.spT (.lf 41621494 41621494) (.lf 45977023 46500096)) (.spT (.lf 41604460 41604460) (.lf 45954574 46455197)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_123_p4 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41588442 41588442) (.lf 45954661 46433393)) (.spT (.lf 41573439 41573439) (.lf 45954661 46388515))) (.spC (.spT (.lf 41559447 41559447) (.lf 45954661 46366076)) (.spT (.lf 41546464 41546464) (.lf 45954661 46343638)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_123_p5 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41534489 41534489) (.lf 45954650 46298771)) (.spT (.lf 41523518 41523518) (.lf 45954650 46276321))) (.spC (.spT (.lf 41513551 41513551) (.lf 45977100 46253871)) (.spT (.lf 41504585 41504585) (.lf 45977100 46231422)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_123_p6 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41496619 41496619) (.lf 45977078 46208994)) (.spT (.lf 41489652 41489652) (.lf 45999528 46186544))) (.spC (.spT (.lf 41483682 41483682) (.lf 45999539 46164083)) (.spT (.lf 41478709 41478709) (.lf 45999539 46141623)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_123_p7 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 41474732 41474732) (.lf 46022000 46119140)) (.spT (.lf 41471749 41471749) (.lf 46022000 46096668))) (.spC (.spT (.lf 41469761 41469761) (.lf 46044482 46096657)) (.spT (.lf 41468767 41468767) (.lf 46066965 46074175)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_123 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41968702 41968702) (.lf 46134413 47107018)) (.spT (.lf 41937044 41937044) (.lf 46111886 47039438))) (.spC (.spT (.lf 41906460 41906460) (.lf 46089382 46994418)) (.spT (.lf 41876945 41876945) (.lf 46089382 46949409)))) (.spC (.spC (.spT (.lf 41848494 41848494) (.lf 46066899 46904476)) (.spT (.lf 41821101 41821101) (.lf 46044405 46859489))) (.spC (.spT (.lf 41794763 41794763) (.lf 46044416 46814535)) (.spT (.lf 41769474 41769474) (.lf 46021934 46769570))))) (.spC (.spC (.spC (.spT (.lf 41745230 41745230) (.lf 46021934 46724626)) (.spT (.lf 41722027 41722027) (.lf 45999473 46679705))) (.spC (.spT (.lf 41699861 41699861) (.lf 45999473 46657244)) (.spT (.lf 41678729 41678729) (.lf 45999473 46612323)))) (.spC (.spC (.spT (.lf 41658626 41658626) (.lf 45977023 46567445)) (.spT (.lf 41639548 41639548) (.lf 45977023 46544996))) (.spC (.spT (.lf 41621494 41621494) (.lf 45977023 46500096)) (.spT (.lf 41604460 41604460) (.lf 45954574 46455197)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41588442 41588442) (.lf 45954661 46433393)) (.spT (.lf 41573439 41573439) (.lf 45954661 46388515))) (.spC (.spT (.lf 41559447 41559447) (.lf 45954661 46366076)) (.spT (.lf 41546464 41546464) (.lf 45954661 46343638)))) (.spC (.spC (.spT (.lf 41534489 41534489) (.lf 45954650 46298771)) (.spT (.lf 41523518 41523518) (.lf 45954650 46276321))) (.spC (.spT (.lf 41513551 41513551) (.lf 45977100 46253871)) (.spT (.lf 41504585 41504585) (.lf 45977100 46231422))))) (.spC (.spC (.spC (.spT (.lf 41496619 41496619) (.lf 45977078 46208994)) (.spT (.lf 41489652 41489652) (.lf 45999528 46186544))) (.spC (.spT (.lf 41483682 41483682) (.lf 45999539 46164083)) (.spT (.lf 41478709 41478709) (.lf 45999539 46141623)))) (.spC (.spC (.spT (.lf 41474732 41474732) (.lf 46022000 46119140)) (.spT (.lf 41471749 41471749) (.lf 46022000 46096668))) (.spC (.spT (.lf 41469761 41469761) (.lf 46044482 46096657)) (.spT (.lf 41468767 41468767) (.lf 46066965 46074175))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B3_sub_123_p0 c4_B3_sub_123_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B3_sub_123_p2 c4_B3_sub_123_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B3_sub_123_p4 c4_B3_sub_123_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B3_sub_123_p6 c4_B3_sub_123_p7)))

private theorem c4_B3_sub_124_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 72180485 72180485) (.lf 80253517 83794754)) (.spT (.lf 71952300 71952300) (.lf 80096925 83481570))) (.spC (.spT (.lf 71733069 71733069) (.lf 79901375 83168843)) (.spT (.lf 71522619 71522619) (.lf 79745546 82896142)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_124_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 71320785 71320785) (.lf 79551591 82546886)) (.spT (.lf 71127412 71127412) (.lf 79396369 82314053))) (.spC (.spT (.lf 70942352 70942352) (.lf 79241449 82042942)) (.spT (.lf 70765464 70765464) (.lf 79086831 81772362)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_124_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 70596616 70596616) (.lf 78970288 81538596)) (.spT (.lf 70435682 70435682) (.lf 78854666 81268810))) (.spC (.spT (.lf 70282542 70282542) (.lf 78739381 81038128)) (.spT (.lf 70137086 70137086) (.lf 78624097 80845987)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_124_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69999207 69999207) (.lf 78509223 80616316)) (.spT (.lf 69868806 69868806) (.lf 78432592 80424736))) (.spC (.spT (.lf 69745789 69745789) (.lf 78356035 80233381)) (.spT (.lf 69630070 69630070) (.lf 78279552 80042176)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_124_p4 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69521565 69521565) (.lf 78210275 79862377)) (.spT (.lf 69420200 69420200) (.lf 78133935 79671527))) (.spC (.spT (.lf 69325903 69325903) (.lf 78095765 79518810)) (.spT (.lf 69238608 69238608) (.lf 78019499 79366279)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_124_p5 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 69158256 69158256) (.lf 78019667 79214008)) (.spT (.lf 69084790 69084790) (.lf 77981590 79099777))) (.spC (.spT (.lf 69018161 69018161) (.lf 77943531 78947562)) (.spT (.lf 68958323 68958323) (.lf 77943531 78833387)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_124_p6 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68905235 68905235) (.lf 77943606 78719435)) (.spT (.lf 68858861 68858861) (.lf 77943606 78605260))) (.spC (.spT (.lf 68819170 68819170) (.lf 77943606 78529143)) (.spT (.lf 68786134 68786134) (.lf 77943606 78414968)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_124_p7 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 68759733 68759733) (.lf 77981627 78338907)) (.spT (.lf 68739947 68739947) (.lf 78019704 78262753))) (.spC (.spT (.lf 68726764 68726764) (.lf 78019648 78186543)) (.spT (.lf 68720175 68720175) (.lf 78095914 78148410)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_124 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 72180485 72180485) (.lf 80253517 83794754)) (.spT (.lf 71952300 71952300) (.lf 80096925 83481570))) (.spC (.spT (.lf 71733069 71733069) (.lf 79901375 83168843)) (.spT (.lf 71522619 71522619) (.lf 79745546 82896142)))) (.spC (.spC (.spT (.lf 71320785 71320785) (.lf 79551591 82546886)) (.spT (.lf 71127412 71127412) (.lf 79396369 82314053))) (.spC (.spT (.lf 70942352 70942352) (.lf 79241449 82042942)) (.spT (.lf 70765464 70765464) (.lf 79086831 81772362))))) (.spC (.spC (.spC (.spT (.lf 70596616 70596616) (.lf 78970288 81538596)) (.spT (.lf 70435682 70435682) (.lf 78854666 81268810))) (.spC (.spT (.lf 70282542 70282542) (.lf 78739381 81038128)) (.spT (.lf 70137086 70137086) (.lf 78624097 80845987)))) (.spC (.spC (.spT (.lf 69999207 69999207) (.lf 78509223 80616316)) (.spT (.lf 69868806 69868806) (.lf 78432592 80424736))) (.spC (.spT (.lf 69745789 69745789) (.lf 78356035 80233381)) (.spT (.lf 69630070 69630070) (.lf 78279552 80042176)))))) (.spC (.spC (.spC (.spC (.spT (.lf 69521565 69521565) (.lf 78210275 79862377)) (.spT (.lf 69420200 69420200) (.lf 78133935 79671527))) (.spC (.spT (.lf 69325903 69325903) (.lf 78095765 79518810)) (.spT (.lf 69238608 69238608) (.lf 78019499 79366279)))) (.spC (.spC (.spT (.lf 69158256 69158256) (.lf 78019667 79214008)) (.spT (.lf 69084790 69084790) (.lf 77981590 79099777))) (.spC (.spT (.lf 69018161 69018161) (.lf 77943531 78947562)) (.spT (.lf 68958323 68958323) (.lf 77943531 78833387))))) (.spC (.spC (.spC (.spT (.lf 68905235 68905235) (.lf 77943606 78719435)) (.spT (.lf 68858861 68858861) (.lf 77943606 78605260))) (.spC (.spT (.lf 68819170 68819170) (.lf 77943606 78529143)) (.spT (.lf 68786134 68786134) (.lf 77943606 78414968)))) (.spC (.spC (.spT (.lf 68759733 68759733) (.lf 77981627 78338907)) (.spT (.lf 68739947 68739947) (.lf 78019704 78262753))) (.spC (.spT (.lf 68726764 68726764) (.lf 78019648 78186543)) (.spT (.lf 68720175 68720175) (.lf 78095914 78148410))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B3_sub_124_p0 c4_B3_sub_124_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B3_sub_124_p2 c4_B3_sub_124_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B3_sub_124_p4 c4_B3_sub_124_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B3_sub_124_p6 c4_B3_sub_124_p7)))

private theorem c4_B3_sub_125_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123821851 129268178) (.lf 145739742 152324661)) (.spT (.lf 123219018 128528426) (.lf 145030201 151189395))) (.spC (.spT (.lf 122738629 127486477) (.lf 144464777 150059099)) (.spT (.lf 127046429 127046429) (.lf 143901561 149073471)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_125_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 126440849 126440849) (.lf 143339420 148086705)) (.spT (.lf 125891610 125891610) (.lf 142920299 147248462))) (.spC (.spT (.lf 125397103 125397103) (.lf 142641429 146481980)) (.spT (.lf 124955902 124955902) (.lf 142363105 145855749)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_125_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 124566749 124566749) (.lf 142098412 145180662)) (.spT (.lf 124228550 124228550) (.lf 141890464 144487499))) (.spC (.spT (.lf 123940365 123940365) (.lf 141751966 144002758)) (.spT (.lf 123701399 123701399) (.lf 141682785 143518491)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_125_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 123510999 123510999) (.lf 141682920 143103877)) (.spT (.lf 123368646 123368646) (.lf 141682920 142688790))) (.spC (.spT (.lf 123273957 123273957) (.lf 141821282 142412201)) (.spT (.lf 123226676 123226676) (.lf 141959780 142135206)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_125 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 123821851 129268178) (.lf 145739742 152324661)) (.spT (.lf 123219018 128528426) (.lf 145030201 151189395))) (.spC (.spT (.lf 122738629 127486477) (.lf 144464777 150059099)) (.spT (.lf 127046429 127046429) (.lf 143901561 149073471)))) (.spC (.spC (.spT (.lf 126440849 126440849) (.lf 143339420 148086705)) (.spT (.lf 125891610 125891610) (.lf 142920299 147248462))) (.spC (.spT (.lf 125397103 125397103) (.lf 142641429 146481980)) (.spT (.lf 124955902 124955902) (.lf 142363105 145855749))))) (.spC (.spC (.spC (.spT (.lf 124566749 124566749) (.lf 142098412 145180662)) (.spT (.lf 124228550 124228550) (.lf 141890464 144487499))) (.spC (.spT (.lf 123940365 123940365) (.lf 141751966 144002758)) (.spT (.lf 123701399 123701399) (.lf 141682785 143518491)))) (.spC (.spC (.spT (.lf 123510999 123510999) (.lf 141682920 143103877)) (.spT (.lf 123368646 123368646) (.lf 141682920 142688790))) (.spC (.spT (.lf 123273957 123273957) (.lf 141821282 142412201)) (.spT (.lf 123226676 123226676) (.lf 141959780 142135206)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B3_sub_125_p0 c4_B3_sub_125_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B3_sub_125_p2 c4_B3_sub_125_p3))

private theorem c4_B3_sub_126_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.spC (.lf 231798335 242940528) (.lf 231798335 242940528)) (.lf 333938806 333938806)) (.spT (.spC (.lf 229994457 239282664) (.lf 229994457 239282664)) (.lf 330184289 330184289))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_126_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spT (.lf 228430280 236404534) (.lf 327043421 327043421)) (.spT (.lf 227539713 234199764) (.lf 324478672 324478672))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_126_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 226777292 231612985) (.lf 322460357 322460357)) (.spT (.lf 226445422 229578238) (.lf 320965715 320965715))) (.spC (.spT (.lf 225921297 228399336) (.lf 319978227 319978227)) (.spT (.lf 226777184 227157738) (.lf 319487135 319487135)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_126 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 231798335 242940528) (.lf 231798335 242940528)) (.lf 333938806 333938806)) (.spT (.spC (.lf 229994457 239282664) (.lf 229994457 239282664)) (.lf 330184289 330184289))) (.spC (.spT (.lf 228430280 236404534) (.lf 327043421 327043421)) (.spT (.lf 227539713 234199764) (.lf 324478672 324478672)))) (.spC (.spC (.spT (.lf 226777292 231612985) (.lf 322460357 322460357)) (.spT (.lf 226445422 229578238) (.lf 320965715 320965715))) (.spC (.spT (.lf 225921297 228399336) (.lf 319978227 319978227)) (.spT (.lf 226777184 227157738) (.lf 319487135 319487135))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B3_sub_126_p0 c4_B3_sub_126_p1) c4_B3_sub_126_p2)

private theorem c4_B3_sub_127_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 402120565 423361839) (.lf 444677601 468524408)) (.spT (.lf 399374376 417162790) (.lf 441640779 462016931))) (.lf 608778499 640739567)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_127_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 397521444 412195821) (.lf 438644352 455888911)) (.spT (.lf 395113730 407221276) (.lf 436929222 450743523))) (.lf 601692813 624924445)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_127_p2 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 394073271 403384892) (.lf 435778649 445941401)) (.spT (.lf 393689184 400240854) (.lf 435353914 442755884))) (.lf 598786217 612145351)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_127_p3 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 393689184 398117432) (.lf 435353914 439782162)) (.spT (.lf 394458108 395910305) (.lf 436204214 437656411))) (.lf 601395871 605398970)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_127 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 402120565 423361839) (.lf 444677601 468524408)) (.spT (.lf 399374376 417162790) (.lf 441640779 462016931))) (.lf 608778499 640739567)) (.spT (.spC (.spT (.lf 397521444 412195821) (.lf 438644352 455888911)) (.spT (.lf 395113730 407221276) (.lf 436929222 450743523))) (.lf 601692813 624924445))) (.spC (.spT (.spC (.spT (.lf 394073271 403384892) (.lf 435778649 445941401)) (.spT (.lf 393689184 400240854) (.lf 435353914 442755884))) (.lf 598786217 612145351)) (.spT (.spC (.spT (.lf 393689184 398117432) (.lf 435353914 439782162)) (.spT (.lf 394458108 395910305) (.lf 436204214 437656411))) (.lf 601395871 605398970)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B3_sub_127_p0 c4_B3_sub_127_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B3_sub_127_p2 c4_B3_sub_127_p3))

private theorem c4_B3_sub_128_p0 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 770327021 817489088) (.lf 850016024 903818840)) (.spT (.lf 764492188 795213562) (.lf 841763441 879061092))) (.lf 1150226645 1222551925)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_128_p1 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 761006711 779563669) (.lf 839731543 861568703)) (.spT (.lf 762865545 768700706) (.lf 841782670 849261938))) (.lf 1149360614 1172003031)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_128 :
    evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 770327021 817489088) (.lf 850016024 903818840)) (.spT (.lf 764492188 795213562) (.lf 841763441 879061092))) (.lf 1150226645 1222551925)) (.spT (.spC (.spT (.lf 761006711 779563669) (.lf 839731543 861568703)) (.spT (.lf 762865545 768700706) (.lf 841782670 849261938))) (.lf 1149360614 1172003031))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B3_sub_128_p0 c4_B3_sub_128_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 41968702 41968702) (.lf 46134413 47107018)) (.spT (.lf 41937044 41937044) (.lf 46111886 47039438))) (.spC (.spT (.lf 41906460 41906460) (.lf 46089382 46994418)) (.spT (.lf 41876945 41876945) (.lf 46089382 46949409)))) (.spC (.spC (.spT (.lf 41848494 41848494) (.lf 46066899 46904476)) (.spT (.lf 41821101 41821101) (.lf 46044405 46859489))) (.spC (.spT (.lf 41794763 41794763) (.lf 46044416 46814535)) (.spT (.lf 41769474 41769474) (.lf 46021934 46769570))))) (.spC (.spC (.spC (.spT (.lf 41745230 41745230) (.lf 46021934 46724626)) (.spT (.lf 41722027 41722027) (.lf 45999473 46679705))) (.spC (.spT (.lf 41699861 41699861) (.lf 45999473 46657244)) (.spT (.lf 41678729 41678729) (.lf 45999473 46612323)))) (.spC (.spC (.spT (.lf 41658626 41658626) (.lf 45977023 46567445)) (.spT (.lf 41639548 41639548) (.lf 45977023 46544996))) (.spC (.spT (.lf 41621494 41621494) (.lf 45977023 46500096)) (.spT (.lf 41604460 41604460) (.lf 45954574 46455197)))))) (.spC (.spC (.spC (.spC (.spT (.lf 41588442 41588442) (.lf 45954661 46433393)) (.spT (.lf 41573439 41573439) (.lf 45954661 46388515))) (.spC (.spT (.lf 41559447 41559447) (.lf 45954661 46366076)) (.spT (.lf 41546464 41546464) (.lf 45954661 46343638)))) (.spC (.spC (.spT (.lf 41534489 41534489) (.lf 45954650 46298771)) (.spT (.lf 41523518 41523518) (.lf 45954650 46276321))) (.spC (.spT (.lf 41513551 41513551) (.lf 45977100 46253871)) (.spT (.lf 41504585 41504585) (.lf 45977100 46231422))))) (.spC (.spC (.spC (.spT (.lf 41496619 41496619) (.lf 45977078 46208994)) (.spT (.lf 41489652 41489652) (.lf 45999528 46186544))) (.spC (.spT (.lf 41483682 41483682) (.lf 45999539 46164083)) (.spT (.lf 41478709 41478709) (.lf 45999539 46141623)))) (.spC (.spC (.spT (.lf 41474732 41474732) (.lf 46022000 46119140)) (.spT (.lf 41471749 41471749) (.lf 46022000 46096668))) (.spC (.spT (.lf 41469761 41469761) (.lf 46044482 46096657)) (.spT (.lf 41468767 41468767) (.lf 46066965 46074175))))))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 72180485 72180485) (.lf 80253517 83794754)) (.spT (.lf 71952300 71952300) (.lf 80096925 83481570))) (.spC (.spT (.lf 71733069 71733069) (.lf 79901375 83168843)) (.spT (.lf 71522619 71522619) (.lf 79745546 82896142)))) (.spC (.spC (.spT (.lf 71320785 71320785) (.lf 79551591 82546886)) (.spT (.lf 71127412 71127412) (.lf 79396369 82314053))) (.spC (.spT (.lf 70942352 70942352) (.lf 79241449 82042942)) (.spT (.lf 70765464 70765464) (.lf 79086831 81772362))))) (.spC (.spC (.spC (.spT (.lf 70596616 70596616) (.lf 78970288 81538596)) (.spT (.lf 70435682 70435682) (.lf 78854666 81268810))) (.spC (.spT (.lf 70282542 70282542) (.lf 78739381 81038128)) (.spT (.lf 70137086 70137086) (.lf 78624097 80845987)))) (.spC (.spC (.spT (.lf 69999207 69999207) (.lf 78509223 80616316)) (.spT (.lf 69868806 69868806) (.lf 78432592 80424736))) (.spC (.spT (.lf 69745789 69745789) (.lf 78356035 80233381)) (.spT (.lf 69630070 69630070) (.lf 78279552 80042176)))))) (.spC (.spC (.spC (.spC (.spT (.lf 69521565 69521565) (.lf 78210275 79862377)) (.spT (.lf 69420200 69420200) (.lf 78133935 79671527))) (.spC (.spT (.lf 69325903 69325903) (.lf 78095765 79518810)) (.spT (.lf 69238608 69238608) (.lf 78019499 79366279)))) (.spC (.spC (.spT (.lf 69158256 69158256) (.lf 78019667 79214008)) (.spT (.lf 69084790 69084790) (.lf 77981590 79099777))) (.spC (.spT (.lf 69018161 69018161) (.lf 77943531 78947562)) (.spT (.lf 68958323 68958323) (.lf 77943531 78833387))))) (.spC (.spC (.spC (.spT (.lf 68905235 68905235) (.lf 77943606 78719435)) (.spT (.lf 68858861 68858861) (.lf 77943606 78605260))) (.spC (.spT (.lf 68819170 68819170) (.lf 77943606 78529143)) (.spT (.lf 68786134 68786134) (.lf 77943606 78414968)))) (.spC (.spC (.spT (.lf 68759733 68759733) (.lf 77981627 78338907)) (.spT (.lf 68739947 68739947) (.lf 78019704 78262753))) (.spC (.spT (.lf 68726764 68726764) (.lf 78019648 78186543)) (.spT (.lf 68720175 68720175) (.lf 78095914 78148410))))))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 123821851 129268178) (.lf 145739742 152324661)) (.spT (.lf 123219018 128528426) (.lf 145030201 151189395))) (.spC (.spT (.lf 122738629 127486477) (.lf 144464777 150059099)) (.spT (.lf 127046429 127046429) (.lf 143901561 149073471)))) (.spC (.spC (.spT (.lf 126440849 126440849) (.lf 143339420 148086705)) (.spT (.lf 125891610 125891610) (.lf 142920299 147248462))) (.spC (.spT (.lf 125397103 125397103) (.lf 142641429 146481980)) (.spT (.lf 124955902 124955902) (.lf 142363105 145855749))))) (.spC (.spC (.spC (.spT (.lf 124566749 124566749) (.lf 142098412 145180662)) (.spT (.lf 124228550 124228550) (.lf 141890464 144487499))) (.spC (.spT (.lf 123940365 123940365) (.lf 141751966 144002758)) (.spT (.lf 123701399 123701399) (.lf 141682785 143518491)))) (.spC (.spC (.spT (.lf 123510999 123510999) (.lf 141682920 143103877)) (.spT (.lf 123368646 123368646) (.lf 141682920 142688790))) (.spC (.spT (.lf 123273957 123273957) (.lf 141821282 142412201)) (.spT (.lf 123226676 123226676) (.lf 141959780 142135206)))))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.lf 231798335 242940528) (.lf 231798335 242940528)) (.lf 333938806 333938806)) (.spT (.spC (.lf 229994457 239282664) (.lf 229994457 239282664)) (.lf 330184289 330184289))) (.spC (.spT (.lf 228430280 236404534) (.lf 327043421 327043421)) (.spT (.lf 227539713 234199764) (.lf 324478672 324478672)))) (.spC (.spC (.spT (.lf 226777292 231612985) (.lf 322460357 322460357)) (.spT (.lf 226445422 229578238) (.lf 320965715 320965715))) (.spC (.spT (.lf 225921297 228399336) (.lf 319978227 319978227)) (.spT (.lf 226777184 227157738) (.lf 319487135 319487135))))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 402120565 423361839) (.lf 444677601 468524408)) (.spT (.lf 399374376 417162790) (.lf 441640779 462016931))) (.lf 608778499 640739567)) (.spT (.spC (.spT (.lf 397521444 412195821) (.lf 438644352 455888911)) (.spT (.lf 395113730 407221276) (.lf 436929222 450743523))) (.lf 601692813 624924445))) (.spC (.spT (.spC (.spT (.lf 394073271 403384892) (.lf 435778649 445941401)) (.spT (.lf 393689184 400240854) (.lf 435353914 442755884))) (.lf 598786217 612145351)) (.spT (.spC (.spT (.lf 393689184 398117432) (.lf 435353914 439782162)) (.spT (.lf 394458108 395910305) (.lf 436204214 437656411))) (.lf 601395871 605398970)))) = true) ∧
    (evalC4Tree fn4_B3_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 770327021 817489088) (.lf 850016024 903818840)) (.spT (.lf 764492188 795213562) (.lf 841763441 879061092))) (.lf 1150226645 1222551925)) (.spT (.spC (.spT (.lf 761006711 779563669) (.lf 839731543 861568703)) (.spT (.lf 762865545 768700706) (.lf 841782670 849261938))) (.lf 1149360614 1172003031))) = true) :=
  ⟨c4_B3_sub_123, c4_B3_sub_124, c4_B3_sub_125, c4_B3_sub_126, c4_B3_sub_127, c4_B3_sub_128⟩
