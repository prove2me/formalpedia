-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P06_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:38.576658+00:00
-- url     : https://prove2.me/submissions/3d1c8248-4c6e-4c3a-be6a-ed7d3d11a366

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

private theorem c4_B1a_sub_108_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13665562 13665562) (.lf 14540639 15252976)) (.spT (.lf 13652448 13652448) (.lf 14526453 15238790))) (.lf 19946014 19946014)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13639376 13639376) (.lf 14512246 15224767)) (.spT (.lf 13626347 13626347) (.lf 14498081 15210602))) (.lf 19920831 19920831)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24975625 24975625) (.lf 26747471 28123702)) (.spT (.lf 24951210 24951210) (.lf 26734423 28084559))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13613360 13613360) (.lf 14483944 15194766)) (.spT (.lf 13600415 13600415) (.lf 14476871 15187693))) (.lf 19895840 19895840)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13587512 13587512) (.lf 14462696 15172484)) (.spT (.lf 13574650 13574650) (.lf 14448572 15158360))) (.lf 19871039 19871039)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24927005 24927005) (.lf 26702187 28060466)) (.spT (.lf 24903009 24903009) (.lf 26702187 28034339))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13561830 13561830) (.lf 14439286 15145476)) (.spT (.lf 13549052 13549052) (.lf 14432232 15131369))) (.lf 19846427 19846427)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13536314 13536314) (.lf 14411167 15117600)) (.spT (.lf 13523617 13523617) (.lf 14404127 15103520))) (.lf 19822003 19822003)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24879220 24879220) (.lf 26676161 28007828)) (.spT (.lf 24855636 24855636) (.lf 26650085 27981752))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13510961 13510961) (.lf 14394350 15093508)) (.spT (.lf 13498346 13498346) (.lf 14380348 15079505))) (.lf 19797763 19797763)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13485771 13485771) (.lf 14366291 15065686)) (.spT (.lf 13473236 13473236) (.lf 14352316 15051711))) (.lf 19773708 19773708)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_108_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24832255 24832255) (.lf 26624110 27970698)) (.spT (.lf 24809076 24809076) (.lf 26598085 27944673))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_108 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13665562 13665562) (.lf 14540639 15252976)) (.spT (.lf 13652448 13652448) (.lf 14526453 15238790))) (.lf 19946014 19946014)) (.spT (.spC (.spT (.lf 13639376 13639376) (.lf 14512246 15224767)) (.spT (.lf 13626347 13626347) (.lf 14498081 15210602))) (.lf 19920831 19920831))) (.spC (.spT (.lf 24975625 24975625) (.lf 26747471 28123702)) (.spT (.lf 24951210 24951210) (.lf 26734423 28084559)))) (.spT (.spC (.spT (.spC (.spT (.lf 13613360 13613360) (.lf 14483944 15194766)) (.spT (.lf 13600415 13600415) (.lf 14476871 15187693))) (.lf 19895840 19895840)) (.spT (.spC (.spT (.lf 13587512 13587512) (.lf 14462696 15172484)) (.spT (.lf 13574650 13574650) (.lf 14448572 15158360))) (.lf 19871039 19871039))) (.spC (.spT (.lf 24927005 24927005) (.lf 26702187 28060466)) (.spT (.lf 24903009 24903009) (.lf 26702187 28034339))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13561830 13561830) (.lf 14439286 15145476)) (.spT (.lf 13549052 13549052) (.lf 14432232 15131369))) (.lf 19846427 19846427)) (.spT (.spC (.spT (.lf 13536314 13536314) (.lf 14411167 15117600)) (.spT (.lf 13523617 13523617) (.lf 14404127 15103520))) (.lf 19822003 19822003))) (.spC (.spT (.lf 24879220 24879220) (.lf 26676161 28007828)) (.spT (.lf 24855636 24855636) (.lf 26650085 27981752)))) (.spT (.spC (.spT (.spC (.spT (.lf 13510961 13510961) (.lf 14394350 15093508)) (.spT (.lf 13498346 13498346) (.lf 14380348 15079505))) (.lf 19797763 19797763)) (.spT (.spC (.spT (.lf 13485771 13485771) (.lf 14366291 15065686)) (.spT (.lf 13473236 13473236) (.lf 14352316 15051711))) (.lf 19773708 19773708))) (.spC (.spT (.lf 24832255 24832255) (.lf 26624110 27970698)) (.spT (.lf 24809076 24809076) (.lf 26598085 27944673)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩) (by decide +kernel) c4_B1a_sub_108_p0 c4_B1a_sub_108_p1) c4_B1a_sub_108_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩) (by decide +kernel) c4_B1a_sub_108_p3 c4_B1a_sub_108_p4) c4_B1a_sub_108_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩) (by decide +kernel) c4_B1a_sub_108_p6 c4_B1a_sub_108_p7) c4_B1a_sub_108_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩) (by decide +kernel) c4_B1a_sub_108_p9 c4_B1a_sub_108_p10) c4_B1a_sub_108_p11)))

private theorem c4_B1a_sub_109_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13460741 13460741) (.lf 14344497 15035918)) (.spT (.lf 13448286 13448286) (.lf 14330475 15028907))) (.lf 19749835 19749835)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13435870 13435870) (.lf 14320843 15012752)) (.spT (.lf 13423494 13423494) (.lf 14306899 14998807))) (.lf 19726143 19726143)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24786096 24786096) (.lf 26578712 27916394)) (.spT (.lf 24763315 24763315) (.lf 26565728 27877441))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13411158 13411158) (.lf 14306858 14984049)) (.spT (.lf 13398860 13398860) (.lf 14278997 14970118))) (.lf 19702629 19702629)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13386601 13386601) (.lf 14274606 14959035)) (.spT (.lf 13374382 13374382) (.lf 14260638 14952052))) (.lf 19679293 19679293)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24740729 24740729) (.lf 26539810 27864000)) (.spT (.lf 24718338 24718338) (.lf 26539810 27851041))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13362200 13362200) (.lf 14251122 14932531)) (.spT (.lf 13350058 13350058) (.lf 14237232 14918641))) (.lf 19656133 19656133)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13337953 13337953) (.lf 14223328 14904851)) (.spT (.lf 13325887 13325887) (.lf 14216390 14897913))) (.lf 19633148 19633148)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24696141 24696141) (.lf 26513892 27827597)) (.spT (.lf 24674134 24674134) (.lf 26488025 27788796))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13313859 13313859) (.lf 14202500 14883570)) (.spT (.lf 13301868 13301868) (.lf 14195575 14876645))) (.lf 19610335 19610335)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13289915 13289915) (.lf 14181699 14862889)) (.spT (.lf 13277999 13277999) (.lf 14174781 14849053))) (.lf 19587694 19587694)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_109_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24652317 24652317) (.lf 26462158 27764821)) (.spT (.lf 24630688 24630688) (.lf 26436341 27739005))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_109 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13460741 13460741) (.lf 14344497 15035918)) (.spT (.lf 13448286 13448286) (.lf 14330475 15028907))) (.lf 19749835 19749835)) (.spT (.spC (.spT (.lf 13435870 13435870) (.lf 14320843 15012752)) (.spT (.lf 13423494 13423494) (.lf 14306899 14998807))) (.lf 19726143 19726143))) (.spC (.spT (.lf 24786096 24786096) (.lf 26578712 27916394)) (.spT (.lf 24763315 24763315) (.lf 26565728 27877441)))) (.spT (.spC (.spT (.spC (.spT (.lf 13411158 13411158) (.lf 14306858 14984049)) (.spT (.lf 13398860 13398860) (.lf 14278997 14970118))) (.lf 19702629 19702629)) (.spT (.spC (.spT (.lf 13386601 13386601) (.lf 14274606 14959035)) (.spT (.lf 13374382 13374382) (.lf 14260638 14952052))) (.lf 19679293 19679293))) (.spC (.spT (.lf 24740729 24740729) (.lf 26539810 27864000)) (.spT (.lf 24718338 24718338) (.lf 26539810 27851041))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13362200 13362200) (.lf 14251122 14932531)) (.spT (.lf 13350058 13350058) (.lf 14237232 14918641))) (.lf 19656133 19656133)) (.spT (.spC (.spT (.lf 13337953 13337953) (.lf 14223328 14904851)) (.spT (.lf 13325887 13325887) (.lf 14216390 14897913))) (.lf 19633148 19633148))) (.spC (.spT (.lf 24696141 24696141) (.lf 26513892 27827597)) (.spT (.lf 24674134 24674134) (.lf 26488025 27788796)))) (.spT (.spC (.spT (.spC (.spT (.lf 13313859 13313859) (.lf 14202500 14883570)) (.spT (.lf 13301868 13301868) (.lf 14195575 14876645))) (.lf 19610335 19610335)) (.spT (.spC (.spT (.lf 13289915 13289915) (.lf 14181699 14862889)) (.spT (.lf 13277999 13277999) (.lf 14174781 14849053))) (.lf 19587694 19587694))) (.spC (.spT (.lf 24652317 24652317) (.lf 26462158 27764821)) (.spT (.lf 24630688 24630688) (.lf 26436341 27739005)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩) (by decide +kernel) c4_B1a_sub_109_p0 c4_B1a_sub_109_p1) c4_B1a_sub_109_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩) (by decide +kernel) c4_B1a_sub_109_p3 c4_B1a_sub_109_p4) c4_B1a_sub_109_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩) (by decide +kernel) c4_B1a_sub_109_p6 c4_B1a_sub_109_p7) c4_B1a_sub_109_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩) (by decide +kernel) c4_B1a_sub_109_p9 c4_B1a_sub_109_p10) c4_B1a_sub_109_p11)))

private theorem c4_B1a_sub_110_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13266121 13266121) (.lf 14160918 14835844)) (.spT (.lf 13254280 13254280) (.lf 14147109 14822035))) (.lf 19565223 19565223)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13242476 13242476) (.lf 14140164 14812765)) (.spT (.lf 13230708 13230708) (.lf 14126369 14798969))) (.lf 19542921 19542921)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24609245 24609245) (.lf 26436265 27738355)) (.spT (.lf 24587987 24587987) (.lf 26410498 27712589))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13218978 13218978) (.lf 14116937 14784819)) (.spT (.lf 13207283 13207283) (.lf 14110047 14777929))) (.lf 19520785 19520785)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13195625 13195625) (.lf 14096318 14763202)) (.spT (.lf 13184004 13184004) (.lf 14082559 14749443))) (.lf 19498815 19498815)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24566913 24566913) (.lf 26384707 27675804)) (.spT (.lf 24546020 24546020) (.lf 26358991 27650088))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13172418 13172418) (.lf 14071289 14737279)) (.spT (.lf 13160868 13160868) (.lf 14064418 14730408))) (.lf 19477010 19477010)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13149354 13149354) (.lf 14050643 14714303)) (.spT (.lf 13137876 13137876) (.lf 14043779 14700575))) (.lf 19455368 19455368)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24525307 24525307) (.lf 26358853 27636603)) (.spT (.lf 24504773 24504773) (.lf 26333187 27623770))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13126433 13126433) (.lf 14030071 14693121)) (.spT (.lf 13115025 13115025) (.lf 14023217 14679413))) (.lf 19433887 19433887)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13103652 13103652) (.lf 14011494 14670156)) (.spT (.lf 13092314 13092314) (.lf 13997831 14656493))) (.lf 19412566 19412566)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_110_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24484417 24484417) (.lf 26320260 27600008)) (.spT (.lf 24464236 24464236) (.lf 26294632 27574380))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_110 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13266121 13266121) (.lf 14160918 14835844)) (.spT (.lf 13254280 13254280) (.lf 14147109 14822035))) (.lf 19565223 19565223)) (.spT (.spC (.spT (.lf 13242476 13242476) (.lf 14140164 14812765)) (.spT (.lf 13230708 13230708) (.lf 14126369 14798969))) (.lf 19542921 19542921))) (.spC (.spT (.lf 24609245 24609245) (.lf 26436265 27738355)) (.spT (.lf 24587987 24587987) (.lf 26410498 27712589)))) (.spT (.spC (.spT (.spC (.spT (.lf 13218978 13218978) (.lf 14116937 14784819)) (.spT (.lf 13207283 13207283) (.lf 14110047 14777929))) (.lf 19520785 19520785)) (.spT (.spC (.spT (.lf 13195625 13195625) (.lf 14096318 14763202)) (.spT (.lf 13184004 13184004) (.lf 14082559 14749443))) (.lf 19498815 19498815))) (.spC (.spT (.lf 24566913 24566913) (.lf 26384707 27675804)) (.spT (.lf 24546020 24546020) (.lf 26358991 27650088))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13172418 13172418) (.lf 14071289 14737279)) (.spT (.lf 13160868 13160868) (.lf 14064418 14730408))) (.lf 19477010 19477010)) (.spT (.spC (.spT (.lf 13149354 13149354) (.lf 14050643 14714303)) (.spT (.lf 13137876 13137876) (.lf 14043779 14700575))) (.lf 19455368 19455368))) (.spC (.spT (.lf 24525307 24525307) (.lf 26358853 27636603)) (.spT (.lf 24504773 24504773) (.lf 26333187 27623770)))) (.spT (.spC (.spT (.spC (.spT (.lf 13126433 13126433) (.lf 14030071 14693121)) (.spT (.lf 13115025 13115025) (.lf 14023217 14679413))) (.lf 19433887 19433887)) (.spT (.spC (.spT (.lf 13103652 13103652) (.lf 14011494 14670156)) (.spT (.lf 13092314 13092314) (.lf 13997831 14656493))) (.lf 19412566 19412566))) (.spC (.spT (.lf 24484417 24484417) (.lf 26320260 27600008)) (.spT (.lf 24464236 24464236) (.lf 26294632 27574380)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩) (by decide +kernel) c4_B1a_sub_110_p0 c4_B1a_sub_110_p1) c4_B1a_sub_110_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩) (by decide +kernel) c4_B1a_sub_110_p3 c4_B1a_sub_110_p4) c4_B1a_sub_110_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩) (by decide +kernel) c4_B1a_sub_110_p6 c4_B1a_sub_110_p7) c4_B1a_sub_110_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩) (by decide +kernel) c4_B1a_sub_110_p9 c4_B1a_sub_110_p10) c4_B1a_sub_110_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13665562 13665562) (.lf 14540639 15252976)) (.spT (.lf 13652448 13652448) (.lf 14526453 15238790))) (.lf 19946014 19946014)) (.spT (.spC (.spT (.lf 13639376 13639376) (.lf 14512246 15224767)) (.spT (.lf 13626347 13626347) (.lf 14498081 15210602))) (.lf 19920831 19920831))) (.spC (.spT (.lf 24975625 24975625) (.lf 26747471 28123702)) (.spT (.lf 24951210 24951210) (.lf 26734423 28084559)))) (.spT (.spC (.spT (.spC (.spT (.lf 13613360 13613360) (.lf 14483944 15194766)) (.spT (.lf 13600415 13600415) (.lf 14476871 15187693))) (.lf 19895840 19895840)) (.spT (.spC (.spT (.lf 13587512 13587512) (.lf 14462696 15172484)) (.spT (.lf 13574650 13574650) (.lf 14448572 15158360))) (.lf 19871039 19871039))) (.spC (.spT (.lf 24927005 24927005) (.lf 26702187 28060466)) (.spT (.lf 24903009 24903009) (.lf 26702187 28034339))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13561830 13561830) (.lf 14439286 15145476)) (.spT (.lf 13549052 13549052) (.lf 14432232 15131369))) (.lf 19846427 19846427)) (.spT (.spC (.spT (.lf 13536314 13536314) (.lf 14411167 15117600)) (.spT (.lf 13523617 13523617) (.lf 14404127 15103520))) (.lf 19822003 19822003))) (.spC (.spT (.lf 24879220 24879220) (.lf 26676161 28007828)) (.spT (.lf 24855636 24855636) (.lf 26650085 27981752)))) (.spT (.spC (.spT (.spC (.spT (.lf 13510961 13510961) (.lf 14394350 15093508)) (.spT (.lf 13498346 13498346) (.lf 14380348 15079505))) (.lf 19797763 19797763)) (.spT (.spC (.spT (.lf 13485771 13485771) (.lf 14366291 15065686)) (.spT (.lf 13473236 13473236) (.lf 14352316 15051711))) (.lf 19773708 19773708))) (.spC (.spT (.lf 24832255 24832255) (.lf 26624110 27970698)) (.spT (.lf 24809076 24809076) (.lf 26598085 27944673)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13460741 13460741) (.lf 14344497 15035918)) (.spT (.lf 13448286 13448286) (.lf 14330475 15028907))) (.lf 19749835 19749835)) (.spT (.spC (.spT (.lf 13435870 13435870) (.lf 14320843 15012752)) (.spT (.lf 13423494 13423494) (.lf 14306899 14998807))) (.lf 19726143 19726143))) (.spC (.spT (.lf 24786096 24786096) (.lf 26578712 27916394)) (.spT (.lf 24763315 24763315) (.lf 26565728 27877441)))) (.spT (.spC (.spT (.spC (.spT (.lf 13411158 13411158) (.lf 14306858 14984049)) (.spT (.lf 13398860 13398860) (.lf 14278997 14970118))) (.lf 19702629 19702629)) (.spT (.spC (.spT (.lf 13386601 13386601) (.lf 14274606 14959035)) (.spT (.lf 13374382 13374382) (.lf 14260638 14952052))) (.lf 19679293 19679293))) (.spC (.spT (.lf 24740729 24740729) (.lf 26539810 27864000)) (.spT (.lf 24718338 24718338) (.lf 26539810 27851041))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13362200 13362200) (.lf 14251122 14932531)) (.spT (.lf 13350058 13350058) (.lf 14237232 14918641))) (.lf 19656133 19656133)) (.spT (.spC (.spT (.lf 13337953 13337953) (.lf 14223328 14904851)) (.spT (.lf 13325887 13325887) (.lf 14216390 14897913))) (.lf 19633148 19633148))) (.spC (.spT (.lf 24696141 24696141) (.lf 26513892 27827597)) (.spT (.lf 24674134 24674134) (.lf 26488025 27788796)))) (.spT (.spC (.spT (.spC (.spT (.lf 13313859 13313859) (.lf 14202500 14883570)) (.spT (.lf 13301868 13301868) (.lf 14195575 14876645))) (.lf 19610335 19610335)) (.spT (.spC (.spT (.lf 13289915 13289915) (.lf 14181699 14862889)) (.spT (.lf 13277999 13277999) (.lf 14174781 14849053))) (.lf 19587694 19587694))) (.spC (.spT (.lf 24652317 24652317) (.lf 26462158 27764821)) (.spT (.lf 24630688 24630688) (.lf 26436341 27739005)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13266121 13266121) (.lf 14160918 14835844)) (.spT (.lf 13254280 13254280) (.lf 14147109 14822035))) (.lf 19565223 19565223)) (.spT (.spC (.spT (.lf 13242476 13242476) (.lf 14140164 14812765)) (.spT (.lf 13230708 13230708) (.lf 14126369 14798969))) (.lf 19542921 19542921))) (.spC (.spT (.lf 24609245 24609245) (.lf 26436265 27738355)) (.spT (.lf 24587987 24587987) (.lf 26410498 27712589)))) (.spT (.spC (.spT (.spC (.spT (.lf 13218978 13218978) (.lf 14116937 14784819)) (.spT (.lf 13207283 13207283) (.lf 14110047 14777929))) (.lf 19520785 19520785)) (.spT (.spC (.spT (.lf 13195625 13195625) (.lf 14096318 14763202)) (.spT (.lf 13184004 13184004) (.lf 14082559 14749443))) (.lf 19498815 19498815))) (.spC (.spT (.lf 24566913 24566913) (.lf 26384707 27675804)) (.spT (.lf 24546020 24546020) (.lf 26358991 27650088))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13172418 13172418) (.lf 14071289 14737279)) (.spT (.lf 13160868 13160868) (.lf 14064418 14730408))) (.lf 19477010 19477010)) (.spT (.spC (.spT (.lf 13149354 13149354) (.lf 14050643 14714303)) (.spT (.lf 13137876 13137876) (.lf 14043779 14700575))) (.lf 19455368 19455368))) (.spC (.spT (.lf 24525307 24525307) (.lf 26358853 27636603)) (.spT (.lf 24504773 24504773) (.lf 26333187 27623770)))) (.spT (.spC (.spT (.spC (.spT (.lf 13126433 13126433) (.lf 14030071 14693121)) (.spT (.lf 13115025 13115025) (.lf 14023217 14679413))) (.lf 19433887 19433887)) (.spT (.spC (.spT (.lf 13103652 13103652) (.lf 14011494 14670156)) (.spT (.lf 13092314 13092314) (.lf 13997831 14656493))) (.lf 19412566 19412566))) (.spC (.spT (.lf 24484417 24484417) (.lf 26320260 27600008)) (.spT (.lf 24464236 24464236) (.lf 26294632 27574380)))))) = true) :=
  ⟨c4_B1a_sub_108, c4_B1a_sub_109, c4_B1a_sub_110⟩
