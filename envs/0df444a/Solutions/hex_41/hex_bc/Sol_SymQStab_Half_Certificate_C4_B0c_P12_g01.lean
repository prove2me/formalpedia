-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P12_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:12:04.118389+00:00
-- url     : https://prove2.me/submissions/79a0c6ed-1155-4ac6-905a-abd9dd01b505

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_199_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14745128 14745128) (.lf 16006438 16050357)) (.spT (.lf 14743011 14743011) (.lf 15998627 16042545))) (.lf 21191020 21191020)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14740916 14740916) (.lf 15998627 16042545)) (.spT (.lf 14738845 14738845) (.lf 15998627 16042545))) (.lf 21185000 21185000)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26348584 26348584) (.lf 28871527 28955487)) (.spT (.lf 26341098 26341098) (.lf 28857437 28941396))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14736797 14736797) (.lf 15990819 16034750)) (.spT (.lf 14734771 14734771) (.lf 15990819 16034750))) (.lf 21179112 21179112)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14732768 14732768) (.lf 15990819 16033492)) (.spT (.lf 14730789 14730789) (.lf 15990819 16033492))) (.lf 21173355 21173355)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩ ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26333777 26333777) (.lf 28843353 28927306)) (.spT (.lf 26326619 26326619) (.lf 28843353 28927306))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14728832 14728832) (.lf 15983011 16026949)) (.spT (.lf 14726898 14726898) (.lf 15983011 16026949))) (.lf 21167730 21167730)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14724986 14724986) (.lf 15983011 16025692)) (.spT (.lf 14723098 14723098) (.lf 15983011 16025692))) (.lf 21162236 21162236)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩ ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26319625 26319625) (.lf 28829269 28913209)) (.spT (.lf 26312794 26312794) (.lf 28829269 28913209))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14721232 14721232) (.lf 15975206 16016644)) (.spT (.lf 14719389 14719389) (.lf 15975206 16016644))) (.lf 21156873 21156873)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14717569 14717569) (.lf 15975206 16015389)) (.spT (.lf 14715772 14715772) (.lf 15975206 16015389))) (.lf 21151641 21151641)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_199_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26306125 26306125) (.lf 28829262 28901627)) (.spT (.lf 26299620 26299620) (.lf 28815192 28887557))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_199 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14745128 14745128) (.lf 16006438 16050357)) (.spT (.lf 14743011 14743011) (.lf 15998627 16042545))) (.lf 21191020 21191020)) (.spT (.spC (.spT (.lf 14740916 14740916) (.lf 15998627 16042545)) (.spT (.lf 14738845 14738845) (.lf 15998627 16042545))) (.lf 21185000 21185000))) (.spC (.spT (.lf 26348584 26348584) (.lf 28871527 28955487)) (.spT (.lf 26341098 26341098) (.lf 28857437 28941396)))) (.spT (.spC (.spT (.spC (.spT (.lf 14736797 14736797) (.lf 15990819 16034750)) (.spT (.lf 14734771 14734771) (.lf 15990819 16034750))) (.lf 21179112 21179112)) (.spT (.spC (.spT (.lf 14732768 14732768) (.lf 15990819 16033492)) (.spT (.lf 14730789 14730789) (.lf 15990819 16033492))) (.lf 21173355 21173355))) (.spC (.spT (.lf 26333777 26333777) (.lf 28843353 28927306)) (.spT (.lf 26326619 26326619) (.lf 28843353 28927306))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14728832 14728832) (.lf 15983011 16026949)) (.spT (.lf 14726898 14726898) (.lf 15983011 16026949))) (.lf 21167730 21167730)) (.spT (.spC (.spT (.lf 14724986 14724986) (.lf 15983011 16025692)) (.spT (.lf 14723098 14723098) (.lf 15983011 16025692))) (.lf 21162236 21162236))) (.spC (.spT (.lf 26319625 26319625) (.lf 28829269 28913209)) (.spT (.lf 26312794 26312794) (.lf 28829269 28913209)))) (.spT (.spC (.spT (.spC (.spT (.lf 14721232 14721232) (.lf 15975206 16016644)) (.spT (.lf 14719389 14719389) (.lf 15975206 16016644))) (.lf 21156873 21156873)) (.spT (.spC (.spT (.lf 14717569 14717569) (.lf 15975206 16015389)) (.spT (.lf 14715772 14715772) (.lf 15975206 16015389))) (.lf 21151641 21151641))) (.spC (.spT (.lf 26306125 26306125) (.lf 28829262 28901627)) (.spT (.lf 26299620 26299620) (.lf 28815192 28887557)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243876162251452817504833896448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243721419746542144970471505920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243644048494086808703290310656, 0, true⟩) (by decide +kernel) c4_B0c_sub_199_p0 c4_B0c_sub_199_p1) c4_B0c_sub_199_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243798790998997481237652701184, 0, true⟩) (by decide +kernel) c4_B0c_sub_199_p3 c4_B0c_sub_199_p4) c4_B0c_sub_199_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244030904756363490039196286976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243953533503908153772015091712, 0, true⟩) (by decide +kernel) c4_B0c_sub_199_p6 c4_B0c_sub_199_p7) c4_B0c_sub_199_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244108276008818826306377482240, 0, true⟩) (by decide +kernel) c4_B0c_sub_199_p9 c4_B0c_sub_199_p10) c4_B0c_sub_199_p11)))

private theorem c4_B0c_sub_200_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14713997 14713997) (.lf 15975206 16008856)) (.spT (.lf 14712245 14712245) (.lf 15967410 16008856))) (.lf 21146539 21146539)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14710515 14710515) (.lf 15967410 16007601)) (.spT (.lf 14708808 14708808) (.lf 15967410 16007601))) (.lf 21141568 21141568)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26293276 26293276) (.lf 28815192 28887550)) (.spT (.lf 26287095 26287095) (.lf 28801129 28873487))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14707124 14707124) (.lf 15967406 15999813)) (.spT (.lf 14705462 14705462) (.lf 15967406 15999813))) (.lf 21136726 21136726)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14703823 14703823) (.lf 15959613 15999813)) (.spT (.lf 14702207 14702207) (.lf 15959613 15992020))) (.lf 21132015 21132015)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩ ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26281075 26281075) (.lf 28801122 28873473)) (.spT (.lf 26275217 26275217) (.lf 28787066 28859417))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14700613 14700613) (.lf 15959617 15997313)) (.spT (.lf 14699042 14699042) (.lf 15959617 15989520))) (.lf 21127433 21127433)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14697493 14697493) (.lf 15959613 15989520)) (.spT (.lf 14695966 14695966) (.lf 15951824 15989520))) (.lf 21122981 21122981)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩ ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26269520 26269520) (.lf 28787073 28847872)) (.spT (.lf 26263984 26263984) (.lf 28787073 28847872))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14694463 14694463) (.lf 15951824 15981735)) (.spT (.lf 14692981 14692981) (.lf 15951824 15981735))) (.lf 21118658 21118658)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14691522 14691522) (.lf 15951820 15981735)) (.spT (.lf 14690086 14690086) (.lf 15951820 15981735))) (.lf 21114464 21114464)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_200_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26258609 26258609) (.lf 28773017 28833809)) (.spT (.lf 26253395 26253395) (.lf 28773017 28833809))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_200 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14713997 14713997) (.lf 15975206 16008856)) (.spT (.lf 14712245 14712245) (.lf 15967410 16008856))) (.lf 21146539 21146539)) (.spT (.spC (.spT (.lf 14710515 14710515) (.lf 15967410 16007601)) (.spT (.lf 14708808 14708808) (.lf 15967410 16007601))) (.lf 21141568 21141568))) (.spC (.spT (.lf 26293276 26293276) (.lf 28815192 28887550)) (.spT (.lf 26287095 26287095) (.lf 28801129 28873487)))) (.spT (.spC (.spT (.spC (.spT (.lf 14707124 14707124) (.lf 15967406 15999813)) (.spT (.lf 14705462 14705462) (.lf 15967406 15999813))) (.lf 21136726 21136726)) (.spT (.spC (.spT (.lf 14703823 14703823) (.lf 15959613 15999813)) (.spT (.lf 14702207 14702207) (.lf 15959613 15992020))) (.lf 21132015 21132015))) (.spC (.spT (.lf 26281075 26281075) (.lf 28801122 28873473)) (.spT (.lf 26275217 26275217) (.lf 28787066 28859417))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14700613 14700613) (.lf 15959617 15997313)) (.spT (.lf 14699042 14699042) (.lf 15959617 15989520))) (.lf 21127433 21127433)) (.spT (.spC (.spT (.lf 14697493 14697493) (.lf 15959613 15989520)) (.spT (.lf 14695966 14695966) (.lf 15951824 15989520))) (.lf 21122981 21122981))) (.spC (.spT (.lf 26269520 26269520) (.lf 28787073 28847872)) (.spT (.lf 26263984 26263984) (.lf 28787073 28847872)))) (.spT (.spC (.spT (.spC (.spT (.lf 14694463 14694463) (.lf 15951824 15981735)) (.spT (.lf 14692981 14692981) (.lf 15951824 15981735))) (.lf 21118658 21118658)) (.spT (.spC (.spT (.lf 14691522 14691522) (.lf 15951820 15981735)) (.spT (.lf 14690086 14690086) (.lf 15951820 15981735))) (.lf 21114464 21114464))) (.spC (.spT (.lf 26258609 26258609) (.lf 28773017 28833809)) (.spT (.lf 26253395 26253395) (.lf 28773017 28833809)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244495132271095507642283458560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244340389766184835107921068032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244263018513729498840739872768, 0, true⟩) (by decide +kernel) c4_B0c_sub_200_p0 c4_B0c_sub_200_p1) c4_B0c_sub_200_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244417761018640171375102263296, 0, true⟩) (by decide +kernel) c4_B0c_sub_200_p3 c4_B0c_sub_200_p4) c4_B0c_sub_200_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244649874776006180176645849088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244572503523550843909464653824, 0, true⟩) (by decide +kernel) c4_B0c_sub_200_p6 c4_B0c_sub_200_p7) c4_B0c_sub_200_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244727246028461516443827044352, 0, true⟩) (by decide +kernel) c4_B0c_sub_200_p9 c4_B0c_sub_200_p10) c4_B0c_sub_200_p11)))

private theorem c4_B0c_sub_201_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14688672 14688672) (.lf 15951851 15981758)) (.spT (.lf 14687280 14687280) (.lf 15944065 15973973))) (.lf 21110399 21110399)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14685911 14685911) (.lf 15944065 15973973)) (.spT (.lf 14684564 14684564) (.lf 15944065 15973973))) (.lf 21106463 21106463)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26248341 26248341) (.lf 28773065 28833839)) (.spT (.lf 26243446 26243446) (.lf 28759022 28819796))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14683239 14683239) (.lf 15944062 15971471)) (.spT (.lf 14681937 14681937) (.lf 15944062 15971471))) (.lf 21102656 21102656)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14680657 14680657) (.lf 15944062 15971471)) (.spT (.lf 14679399 14679399) (.lf 15936280 15963690))) (.lf 21098977 21098977)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩ ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26238712 26238712) (.lf 28759022 28808256)) (.spT (.lf 26234138 26234138) (.lf 28759022 28808256))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14678164 14678164) (.lf 15936284 15964947)) (.spT (.lf 14676951 14676951) (.lf 15936284 15964947))) (.lf 21095426 21095426)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14675760 14675760) (.lf 15936284 15964947)) (.spT (.lf 14674592 14674592) (.lf 15936284 15964947))) (.lf 21092003 21092003)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩ ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26229723 26229723) (.lf 28759022 28805754)) (.spT (.lf 26225467 26225467) (.lf 28744986 28791718))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14673446 14673446) (.lf 15936284 15962447)) (.spT (.lf 14672322 14672322) (.lf 15936284 15962447))) (.lf 21088708 21088708)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14671220 14671220) (.lf 15928503 15954665)) (.spT (.lf 14670141 14670141) (.lf 15928503 15954665))) (.lf 21085542 21085542)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_201_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26221370 26221370) (.lf 28744986 28794219)) (.spT (.lf 26217433 26217433) (.lf 28744986 28794219))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_201 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14688672 14688672) (.lf 15951851 15981758)) (.spT (.lf 14687280 14687280) (.lf 15944065 15973973))) (.lf 21110399 21110399)) (.spT (.spC (.spT (.lf 14685911 14685911) (.lf 15944065 15973973)) (.spT (.lf 14684564 14684564) (.lf 15944065 15973973))) (.lf 21106463 21106463))) (.spC (.spT (.lf 26248341 26248341) (.lf 28773065 28833839)) (.spT (.lf 26243446 26243446) (.lf 28759022 28819796)))) (.spT (.spC (.spT (.spC (.spT (.lf 14683239 14683239) (.lf 15944062 15971471)) (.spT (.lf 14681937 14681937) (.lf 15944062 15971471))) (.lf 21102656 21102656)) (.spT (.spC (.spT (.lf 14680657 14680657) (.lf 15944062 15971471)) (.spT (.lf 14679399 14679399) (.lf 15936280 15963690))) (.lf 21098977 21098977))) (.spC (.spT (.lf 26238712 26238712) (.lf 28759022 28808256)) (.spT (.lf 26234138 26234138) (.lf 28759022 28808256))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14678164 14678164) (.lf 15936284 15964947)) (.spT (.lf 14676951 14676951) (.lf 15936284 15964947))) (.lf 21095426 21095426)) (.spT (.spC (.spT (.lf 14675760 14675760) (.lf 15936284 15964947)) (.spT (.lf 14674592 14674592) (.lf 15936284 15964947))) (.lf 21092003 21092003))) (.spC (.spT (.lf 26229723 26229723) (.lf 28759022 28805754)) (.spT (.lf 26225467 26225467) (.lf 28744986 28791718)))) (.spT (.spC (.spT (.spC (.spT (.lf 14673446 14673446) (.lf 15936284 15962447)) (.spT (.lf 14672322 14672322) (.lf 15936284 15962447))) (.lf 21088708 21088708)) (.spT (.spC (.spT (.lf 14671220 14671220) (.lf 15928503 15954665)) (.spT (.lf 14670141 14670141) (.lf 15928503 15954665))) (.lf 21085542 21085542))) (.spC (.spT (.lf 26221370 26221370) (.lf 28744986 28794219)) (.spT (.lf 26217433 26217433) (.lf 28744986 28794219)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245114102290738197779733020672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244959359785827525245370630144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244881988533372188978189434880, 0, true⟩) (by decide +kernel) c4_B0c_sub_201_p0 c4_B0c_sub_201_p1) c4_B0c_sub_201_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245036731038282861512551825408, 0, true⟩) (by decide +kernel) c4_B0c_sub_201_p3 c4_B0c_sub_201_p4) c4_B0c_sub_201_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245268844795648870314095411200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245191473543193534046914215936, 0, true⟩) (by decide +kernel) c4_B0c_sub_201_p6 c4_B0c_sub_201_p7) c4_B0c_sub_201_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245346216048104206581276606464, 0, true⟩) (by decide +kernel) c4_B0c_sub_201_p9 c4_B0c_sub_201_p10) c4_B0c_sub_201_p11)))

private theorem c4_B0c_sub_202_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14669083 14669083) (.lf 15928507 15954679)) (.spT (.lf 14668048 14668048) (.lf 15928507 15954679))) (.lf 21082503 21082503)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14667036 14667036) (.lf 15928507 15946901)) (.spT (.lf 14666045 14666045) (.lf 15928507 15946901))) (.lf 21079591 21079591)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26213654 26213654) (.lf 28744986 28780189)) (.spT (.lf 26210034 26210034) (.lf 28730958 28780189))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14665076 14665076) (.lf 15928507 15952180)) (.spT (.lf 14664130 14664130) (.lf 15928507 15944402))) (.lf 21076807 21076807)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14663206 14663206) (.lf 15928503 15944402)) (.spT (.lf 14662304 14662304) (.lf 15928503 15944402))) (.lf 21074150 21074150)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩ ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26206572 26206572) (.lf 28730958 28768660)) (.spT (.lf 26203269 26203269) (.lf 28730958 28768660))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14661424 14661424) (.lf 15928499 15944398)) (.spT (.lf 14660566 14660566) (.lf 15928499 15944398))) (.lf 21071621 21071621)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14659730 14659730) (.lf 15920725 15936624)) (.spT (.lf 14658916 14658916) (.lf 15920725 15936624))) (.lf 21069218 21069218)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩ ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26200124 26200124) (.lf 28730951 28768653)) (.spT (.lf 26197137 26197137) (.lf 28716922 28754624))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14658125 14658125) (.lf 15920729 15935377)) (.spT (.lf 14657355 14657355) (.lf 15920729 15935377))) (.lf 21066943 21066943)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14656608 14656608) (.lf 15920729 15935377)) (.spT (.lf 14655883 14655883) (.lf 15920729 15935377))) (.lf 21064795 21064795)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_202_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26194308 26194308) (.lf 28716929 28754624)) (.spT (.lf 26191637 26191637) (.lf 28716929 28754624))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_202 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14669083 14669083) (.lf 15928507 15954679)) (.spT (.lf 14668048 14668048) (.lf 15928507 15954679))) (.lf 21082503 21082503)) (.spT (.spC (.spT (.lf 14667036 14667036) (.lf 15928507 15946901)) (.spT (.lf 14666045 14666045) (.lf 15928507 15946901))) (.lf 21079591 21079591))) (.spC (.spT (.lf 26213654 26213654) (.lf 28744986 28780189)) (.spT (.lf 26210034 26210034) (.lf 28730958 28780189)))) (.spT (.spC (.spT (.spC (.spT (.lf 14665076 14665076) (.lf 15928507 15952180)) (.spT (.lf 14664130 14664130) (.lf 15928507 15944402))) (.lf 21076807 21076807)) (.spT (.spC (.spT (.lf 14663206 14663206) (.lf 15928503 15944402)) (.spT (.lf 14662304 14662304) (.lf 15928503 15944402))) (.lf 21074150 21074150))) (.spC (.spT (.lf 26206572 26206572) (.lf 28730958 28768660)) (.spT (.lf 26203269 26203269) (.lf 28730958 28768660))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14661424 14661424) (.lf 15928499 15944398)) (.spT (.lf 14660566 14660566) (.lf 15928499 15944398))) (.lf 21071621 21071621)) (.spT (.spC (.spT (.lf 14659730 14659730) (.lf 15920725 15936624)) (.spT (.lf 14658916 14658916) (.lf 15920725 15936624))) (.lf 21069218 21069218))) (.spC (.spT (.lf 26200124 26200124) (.lf 28730951 28768653)) (.spT (.lf 26197137 26197137) (.lf 28716922 28754624)))) (.spT (.spC (.spT (.spC (.spT (.lf 14658125 14658125) (.lf 15920729 15935377)) (.spT (.lf 14657355 14657355) (.lf 15920729 15935377))) (.lf 21066943 21066943)) (.spT (.spC (.spT (.lf 14656608 14656608) (.lf 15920729 15935377)) (.spT (.lf 14655883 14655883) (.lf 15920729 15935377))) (.lf 21064795 21064795))) (.spC (.spT (.lf 26194308 26194308) (.lf 28716929 28754624)) (.spT (.lf 26191637 26191637) (.lf 28716929 28754624)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245733072310380887917182582784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245578329805470215382820192256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245500958553014879115638996992, 0, true⟩) (by decide +kernel) c4_B0c_sub_202_p0 c4_B0c_sub_202_p1) c4_B0c_sub_202_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245655701057925551650001387520, 0, true⟩) (by decide +kernel) c4_B0c_sub_202_p3 c4_B0c_sub_202_p4) c4_B0c_sub_202_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245887814815291560451544973312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245810443562836224184363778048, 0, true⟩) (by decide +kernel) c4_B0c_sub_202_p6 c4_B0c_sub_202_p7) c4_B0c_sub_202_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245965186067746896718726168576, 0, true⟩) (by decide +kernel) c4_B0c_sub_202_p9 c4_B0c_sub_202_p10) c4_B0c_sub_202_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14745128 14745128) (.lf 16006438 16050357)) (.spT (.lf 14743011 14743011) (.lf 15998627 16042545))) (.lf 21191020 21191020)) (.spT (.spC (.spT (.lf 14740916 14740916) (.lf 15998627 16042545)) (.spT (.lf 14738845 14738845) (.lf 15998627 16042545))) (.lf 21185000 21185000))) (.spC (.spT (.lf 26348584 26348584) (.lf 28871527 28955487)) (.spT (.lf 26341098 26341098) (.lf 28857437 28941396)))) (.spT (.spC (.spT (.spC (.spT (.lf 14736797 14736797) (.lf 15990819 16034750)) (.spT (.lf 14734771 14734771) (.lf 15990819 16034750))) (.lf 21179112 21179112)) (.spT (.spC (.spT (.lf 14732768 14732768) (.lf 15990819 16033492)) (.spT (.lf 14730789 14730789) (.lf 15990819 16033492))) (.lf 21173355 21173355))) (.spC (.spT (.lf 26333777 26333777) (.lf 28843353 28927306)) (.spT (.lf 26326619 26326619) (.lf 28843353 28927306))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14728832 14728832) (.lf 15983011 16026949)) (.spT (.lf 14726898 14726898) (.lf 15983011 16026949))) (.lf 21167730 21167730)) (.spT (.spC (.spT (.lf 14724986 14724986) (.lf 15983011 16025692)) (.spT (.lf 14723098 14723098) (.lf 15983011 16025692))) (.lf 21162236 21162236))) (.spC (.spT (.lf 26319625 26319625) (.lf 28829269 28913209)) (.spT (.lf 26312794 26312794) (.lf 28829269 28913209)))) (.spT (.spC (.spT (.spC (.spT (.lf 14721232 14721232) (.lf 15975206 16016644)) (.spT (.lf 14719389 14719389) (.lf 15975206 16016644))) (.lf 21156873 21156873)) (.spT (.spC (.spT (.lf 14717569 14717569) (.lf 15975206 16015389)) (.spT (.lf 14715772 14715772) (.lf 15975206 16015389))) (.lf 21151641 21151641))) (.spC (.spT (.lf 26306125 26306125) (.lf 28829262 28901627)) (.spT (.lf 26299620 26299620) (.lf 28815192 28887557)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14713997 14713997) (.lf 15975206 16008856)) (.spT (.lf 14712245 14712245) (.lf 15967410 16008856))) (.lf 21146539 21146539)) (.spT (.spC (.spT (.lf 14710515 14710515) (.lf 15967410 16007601)) (.spT (.lf 14708808 14708808) (.lf 15967410 16007601))) (.lf 21141568 21141568))) (.spC (.spT (.lf 26293276 26293276) (.lf 28815192 28887550)) (.spT (.lf 26287095 26287095) (.lf 28801129 28873487)))) (.spT (.spC (.spT (.spC (.spT (.lf 14707124 14707124) (.lf 15967406 15999813)) (.spT (.lf 14705462 14705462) (.lf 15967406 15999813))) (.lf 21136726 21136726)) (.spT (.spC (.spT (.lf 14703823 14703823) (.lf 15959613 15999813)) (.spT (.lf 14702207 14702207) (.lf 15959613 15992020))) (.lf 21132015 21132015))) (.spC (.spT (.lf 26281075 26281075) (.lf 28801122 28873473)) (.spT (.lf 26275217 26275217) (.lf 28787066 28859417))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14700613 14700613) (.lf 15959617 15997313)) (.spT (.lf 14699042 14699042) (.lf 15959617 15989520))) (.lf 21127433 21127433)) (.spT (.spC (.spT (.lf 14697493 14697493) (.lf 15959613 15989520)) (.spT (.lf 14695966 14695966) (.lf 15951824 15989520))) (.lf 21122981 21122981))) (.spC (.spT (.lf 26269520 26269520) (.lf 28787073 28847872)) (.spT (.lf 26263984 26263984) (.lf 28787073 28847872)))) (.spT (.spC (.spT (.spC (.spT (.lf 14694463 14694463) (.lf 15951824 15981735)) (.spT (.lf 14692981 14692981) (.lf 15951824 15981735))) (.lf 21118658 21118658)) (.spT (.spC (.spT (.lf 14691522 14691522) (.lf 15951820 15981735)) (.spT (.lf 14690086 14690086) (.lf 15951820 15981735))) (.lf 21114464 21114464))) (.spC (.spT (.lf 26258609 26258609) (.lf 28773017 28833809)) (.spT (.lf 26253395 26253395) (.lf 28773017 28833809)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14688672 14688672) (.lf 15951851 15981758)) (.spT (.lf 14687280 14687280) (.lf 15944065 15973973))) (.lf 21110399 21110399)) (.spT (.spC (.spT (.lf 14685911 14685911) (.lf 15944065 15973973)) (.spT (.lf 14684564 14684564) (.lf 15944065 15973973))) (.lf 21106463 21106463))) (.spC (.spT (.lf 26248341 26248341) (.lf 28773065 28833839)) (.spT (.lf 26243446 26243446) (.lf 28759022 28819796)))) (.spT (.spC (.spT (.spC (.spT (.lf 14683239 14683239) (.lf 15944062 15971471)) (.spT (.lf 14681937 14681937) (.lf 15944062 15971471))) (.lf 21102656 21102656)) (.spT (.spC (.spT (.lf 14680657 14680657) (.lf 15944062 15971471)) (.spT (.lf 14679399 14679399) (.lf 15936280 15963690))) (.lf 21098977 21098977))) (.spC (.spT (.lf 26238712 26238712) (.lf 28759022 28808256)) (.spT (.lf 26234138 26234138) (.lf 28759022 28808256))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14678164 14678164) (.lf 15936284 15964947)) (.spT (.lf 14676951 14676951) (.lf 15936284 15964947))) (.lf 21095426 21095426)) (.spT (.spC (.spT (.lf 14675760 14675760) (.lf 15936284 15964947)) (.spT (.lf 14674592 14674592) (.lf 15936284 15964947))) (.lf 21092003 21092003))) (.spC (.spT (.lf 26229723 26229723) (.lf 28759022 28805754)) (.spT (.lf 26225467 26225467) (.lf 28744986 28791718)))) (.spT (.spC (.spT (.spC (.spT (.lf 14673446 14673446) (.lf 15936284 15962447)) (.spT (.lf 14672322 14672322) (.lf 15936284 15962447))) (.lf 21088708 21088708)) (.spT (.spC (.spT (.lf 14671220 14671220) (.lf 15928503 15954665)) (.spT (.lf 14670141 14670141) (.lf 15928503 15954665))) (.lf 21085542 21085542))) (.spC (.spT (.lf 26221370 26221370) (.lf 28744986 28794219)) (.spT (.lf 26217433 26217433) (.lf 28744986 28794219)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14669083 14669083) (.lf 15928507 15954679)) (.spT (.lf 14668048 14668048) (.lf 15928507 15954679))) (.lf 21082503 21082503)) (.spT (.spC (.spT (.lf 14667036 14667036) (.lf 15928507 15946901)) (.spT (.lf 14666045 14666045) (.lf 15928507 15946901))) (.lf 21079591 21079591))) (.spC (.spT (.lf 26213654 26213654) (.lf 28744986 28780189)) (.spT (.lf 26210034 26210034) (.lf 28730958 28780189)))) (.spT (.spC (.spT (.spC (.spT (.lf 14665076 14665076) (.lf 15928507 15952180)) (.spT (.lf 14664130 14664130) (.lf 15928507 15944402))) (.lf 21076807 21076807)) (.spT (.spC (.spT (.lf 14663206 14663206) (.lf 15928503 15944402)) (.spT (.lf 14662304 14662304) (.lf 15928503 15944402))) (.lf 21074150 21074150))) (.spC (.spT (.lf 26206572 26206572) (.lf 28730958 28768660)) (.spT (.lf 26203269 26203269) (.lf 28730958 28768660))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14661424 14661424) (.lf 15928499 15944398)) (.spT (.lf 14660566 14660566) (.lf 15928499 15944398))) (.lf 21071621 21071621)) (.spT (.spC (.spT (.lf 14659730 14659730) (.lf 15920725 15936624)) (.spT (.lf 14658916 14658916) (.lf 15920725 15936624))) (.lf 21069218 21069218))) (.spC (.spT (.lf 26200124 26200124) (.lf 28730951 28768653)) (.spT (.lf 26197137 26197137) (.lf 28716922 28754624)))) (.spT (.spC (.spT (.spC (.spT (.lf 14658125 14658125) (.lf 15920729 15935377)) (.spT (.lf 14657355 14657355) (.lf 15920729 15935377))) (.lf 21066943 21066943)) (.spT (.spC (.spT (.lf 14656608 14656608) (.lf 15920729 15935377)) (.spT (.lf 14655883 14655883) (.lf 15920729 15935377))) (.lf 21064795 21064795))) (.spC (.spT (.lf 26194308 26194308) (.lf 28716929 28754624)) (.spT (.lf 26191637 26191637) (.lf 28716929 28754624)))))) = true) :=
  ⟨c4_B0c_sub_199, c4_B0c_sub_200, c4_B0c_sub_201, c4_B0c_sub_202⟩
