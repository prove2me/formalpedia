-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P08_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:12:08.143314+00:00
-- url     : https://prove2.me/submissions/3aeff242-a0e1-4f55-ab41-519f089b60b4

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_129_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13448616 13448616) (.lf 14573958 14797094)) (.spT (.lf 13435710 13435710) (.lf 14559733 14782869))) (.spC (.lf 19635590 19635590) (.lf 19623150 19623150))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13422846 13422846) (.lf 14552592 14775802)) (.spT (.lf 13410024 13410024) (.lf 14531296 14754506))) (.spC (.lf 19450912 19778497) (.lf 19441414 19750005))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24579129 24579129) (.lf 29528894 29528894)) (.spT (.lf 24555101 24555101) (.lf 29505622 29505622))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13397243 13397243) (.lf 14524225 14742897)) (.spT (.lf 13384504 13384504) (.lf 14510041 14728713))) (.spC (.lf 19431954 19735923) (.lf 19412977 19726435))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13371805 13371805) (.lf 14495830 14714575)) (.spT (.lf 13359148 13359148) (.lf 14488752 14707497))) (.spC (.lf 19393964 19716780) (.lf 19393964 19697840))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24531281 24531281) (.lf 29482575 29482575)) (.spT (.lf 24507666 24507666) (.lf 29459752 29459752))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13346532 13346532) (.lf 15822877 15822877)) (.spT (.lf 13333956 13333956) (.lf 15810506 15810506))) (.spC (.spT (.lf 18299223 18299223) (.lf 19381490 19688352)) (.spT (.lf 18287057 18287057) (.lf 19372031 19678893)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13321420 13321420) (.lf 14455492 14673011)) (.spT (.lf 13308925 13308925) (.lf 15785891 15785891))) (.spC (.lf 19334306 19659956) (.spT (.lf 18262858 18262858) (.lf 19343746 19650516)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24484254 24484254) (.lf 29437150 29437150)) (.spT (.lf 24461045 24461045) (.lf 29414768 29414768))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13296470 13296470) (.lf 15773648 15773648)) (.spT (.lf 13284055 13284055) (.lf 15761446 15761446))) (.spC (.spT (.lf 18250825 18250825) (.lf 19334269 19641153)) (.spT (.lf 18238837 18238837) (.lf 19324838 19622290)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13271679 13271679) (.lf 15749286 15749286)) (.spT (.lf 13259343 13259343) (.lf 15737167 15737167))) (.spC (.lf 19277754 19603373) (.spT (.lf 18214991 18214991) (.lf 19296580 19603373)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_129_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24438035 24438035) (.lf 29392603 29392603)) (.spT (.lf 24415224 24415224) (.lf 29370653 29370653))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_129 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13448616 13448616) (.lf 14573958 14797094)) (.spT (.lf 13435710 13435710) (.lf 14559733 14782869))) (.spC (.lf 19635590 19635590) (.lf 19623150 19623150))) (.spT (.spC (.spT (.lf 13422846 13422846) (.lf 14552592 14775802)) (.spT (.lf 13410024 13410024) (.lf 14531296 14754506))) (.spC (.lf 19450912 19778497) (.lf 19441414 19750005)))) (.spC (.spT (.lf 24579129 24579129) (.lf 29528894 29528894)) (.spT (.lf 24555101 24555101) (.lf 29505622 29505622)))) (.spT (.spC (.spT (.spC (.spT (.lf 13397243 13397243) (.lf 14524225 14742897)) (.spT (.lf 13384504 13384504) (.lf 14510041 14728713))) (.spC (.lf 19431954 19735923) (.lf 19412977 19726435))) (.spT (.spC (.spT (.lf 13371805 13371805) (.lf 14495830 14714575)) (.spT (.lf 13359148 13359148) (.lf 14488752 14707497))) (.spC (.lf 19393964 19716780) (.lf 19393964 19697840)))) (.spC (.spT (.lf 24531281 24531281) (.lf 29482575 29482575)) (.spT (.lf 24507666 24507666) (.lf 29459752 29459752))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13346532 13346532) (.lf 15822877 15822877)) (.spT (.lf 13333956 13333956) (.lf 15810506 15810506))) (.spC (.spT (.lf 18299223 18299223) (.lf 19381490 19688352)) (.spT (.lf 18287057 18287057) (.lf 19372031 19678893)))) (.spT (.spC (.spT (.lf 13321420 13321420) (.lf 14455492 14673011)) (.spT (.lf 13308925 13308925) (.lf 15785891 15785891))) (.spC (.lf 19334306 19659956) (.spT (.lf 18262858 18262858) (.lf 19343746 19650516))))) (.spC (.spT (.lf 24484254 24484254) (.lf 29437150 29437150)) (.spT (.lf 24461045 24461045) (.lf 29414768 29414768)))) (.spT (.spC (.spT (.spC (.spT (.lf 13296470 13296470) (.lf 15773648 15773648)) (.spT (.lf 13284055 13284055) (.lf 15761446 15761446))) (.spC (.spT (.lf 18250825 18250825) (.lf 19334269 19641153)) (.spT (.lf 18238837 18238837) (.lf 19324838 19622290)))) (.spT (.spC (.spT (.lf 13271679 13271679) (.lf 15749286 15749286)) (.spT (.lf 13259343 13259343) (.lf 15737167 15737167))) (.spC (.lf 19277754 19603373) (.spT (.lf 18214991 18214991) (.lf 19296580 19603373))))) (.spC (.spT (.lf 24438035 24438035) (.lf 29392603 29392603)) (.spT (.lf 24415224 24415224) (.lf 29370653 29370653)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219813702737843238411482169344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219775017111615570277891571712, 0, true⟩) (by decide +kernel) c4_B0b_sub_129_p0 c4_B0b_sub_129_p1) c4_B0b_sub_129_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219852388364070906545072766976, 0, true⟩) (by decide +kernel) c4_B0b_sub_129_p3 c4_B0b_sub_129_p4) c4_B0b_sub_129_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219968445242753910945844559872, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219929759616526242812253962240, 0, true⟩) (by decide +kernel) c4_B0b_sub_129_p6 c4_B0b_sub_129_p7) c4_B0b_sub_129_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220007130868981579079435157504, 0, true⟩) (by decide +kernel) c4_B0b_sub_129_p9 c4_B0b_sub_129_p10) c4_B0b_sub_129_p11)))

private theorem c4_B0b_sub_130_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13247047 13247047) (.lf 15725091 15725091)) (.spT (.lf 13234790 13234790) (.lf 15713055 15713055))) (.spC (.lf 19256118 19581739) (.spT (.lf 18191321 18191321) (.lf 19274923 19572337)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13222571 13222571) (.lf 15701061 15701061)) (.spT (.lf 13210392 13210392) (.lf 15689108 15689108))) (.spC (.spT (.lf 18179551 18179551) (.lf 19265512 19562889)) (.spT (.lf 18167824 18167824) (.lf 19256118 19553495)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24392609 24392609) (.lf 29348918 29348918)) (.spT (.lf 24370189 24370189) (.lf 29327394 29327394))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13198251 13198251) (.lf 15677195 15677195)) (.spT (.lf 13186149 13186149) (.lf 15665323 15665323))) (.spC (.spT (.lf 18156140 18156140) (.lf 19246670 19538569)) (.spT (.lf 18144498 18144498) (.lf 19227911 19529189)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13174085 13174085) (.lf 15653492 15653492)) (.spT (.lf 13162059 13162059) (.lf 15641701 15641701))) (.spC (.spT (.lf 18132899 18132899) (.lf 19218317 19510366)) (.spT (.lf 18121343 18121343) (.lf 19218317 19510366)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩ ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24347962 24347962) (.lf 29306080 29306080)) (.spT (.lf 24325926 24325926) (.lf 29284975 29284975))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13150071 13150071) (.lf 15629950 15629950)) (.spT (.lf 13138121 13138121) (.lf 15618238 15618238))) (.spC (.spT (.lf 18109828 18109828) (.lf 19199599 19491783)) (.spT (.lf 18098356 18098356) (.lf 19190215 19482399)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13126209 13126209) (.lf 15606567 15606567)) (.spT (.lf 13114334 13114334) (.lf 15594935 15594935))) (.spC (.spT (.lf 18086925 18086925) (.lf 19171666 19472933)) (.spT (.lf 18075536 18075536) (.lf 19162323 19463590)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩ ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24304081 24304081) (.lf 29264076 29264076)) (.spT (.lf 24282424 24282424) (.lf 29243382 29243382))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13102496 13102496) (.lf 15583342 15583342)) (.spT (.lf 13090696 13090696) (.lf 15571789 15571789))) (.spC (.spT (.lf 18064188 18064188) (.lf 19152780 19449543)) (.spT (.lf 18052882 18052882) (.lf 19143424 19440187)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13078933 13078933) (.lf 15560275 15560275)) (.spT (.lf 13067207 13067207) (.lf 15548799 15548799))) (.spC (.spT (.lf 18041617 18041617) (.lf 19134058 19430780)) (.spT (.lf 18030392 18030392) (.lf 19124711 19412085)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_130_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24260953 24260953) (.lf 29222891 29222891)) (.spT (.lf 24239667 24239667) (.lf 29202601 29202601))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_130 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13247047 13247047) (.lf 15725091 15725091)) (.spT (.lf 13234790 13234790) (.lf 15713055 15713055))) (.spC (.lf 19256118 19581739) (.spT (.lf 18191321 18191321) (.lf 19274923 19572337)))) (.spT (.spC (.spT (.lf 13222571 13222571) (.lf 15701061 15701061)) (.spT (.lf 13210392 13210392) (.lf 15689108 15689108))) (.spC (.spT (.lf 18179551 18179551) (.lf 19265512 19562889)) (.spT (.lf 18167824 18167824) (.lf 19256118 19553495))))) (.spC (.spT (.lf 24392609 24392609) (.lf 29348918 29348918)) (.spT (.lf 24370189 24370189) (.lf 29327394 29327394)))) (.spT (.spC (.spT (.spC (.spT (.lf 13198251 13198251) (.lf 15677195 15677195)) (.spT (.lf 13186149 13186149) (.lf 15665323 15665323))) (.spC (.spT (.lf 18156140 18156140) (.lf 19246670 19538569)) (.spT (.lf 18144498 18144498) (.lf 19227911 19529189)))) (.spT (.spC (.spT (.lf 13174085 13174085) (.lf 15653492 15653492)) (.spT (.lf 13162059 13162059) (.lf 15641701 15641701))) (.spC (.spT (.lf 18132899 18132899) (.lf 19218317 19510366)) (.spT (.lf 18121343 18121343) (.lf 19218317 19510366))))) (.spC (.spT (.lf 24347962 24347962) (.lf 29306080 29306080)) (.spT (.lf 24325926 24325926) (.lf 29284975 29284975))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13150071 13150071) (.lf 15629950 15629950)) (.spT (.lf 13138121 13138121) (.lf 15618238 15618238))) (.spC (.spT (.lf 18109828 18109828) (.lf 19199599 19491783)) (.spT (.lf 18098356 18098356) (.lf 19190215 19482399)))) (.spT (.spC (.spT (.lf 13126209 13126209) (.lf 15606567 15606567)) (.spT (.lf 13114334 13114334) (.lf 15594935 15594935))) (.spC (.spT (.lf 18086925 18086925) (.lf 19171666 19472933)) (.spT (.lf 18075536 18075536) (.lf 19162323 19463590))))) (.spC (.spT (.lf 24304081 24304081) (.lf 29264076 29264076)) (.spT (.lf 24282424 24282424) (.lf 29243382 29243382)))) (.spT (.spC (.spT (.spC (.spT (.lf 13102496 13102496) (.lf 15583342 15583342)) (.spT (.lf 13090696 13090696) (.lf 15571789 15571789))) (.spC (.spT (.lf 18064188 18064188) (.lf 19152780 19449543)) (.spT (.lf 18052882 18052882) (.lf 19143424 19440187)))) (.spT (.spC (.spT (.lf 13078933 13078933) (.lf 15560275 15560275)) (.spT (.lf 13067207 13067207) (.lf 15548799 15548799))) (.spC (.spT (.lf 18041617 18041617) (.lf 19134058 19430780)) (.spT (.lf 18030392 18030392) (.lf 19124711 19412085))))) (.spC (.spT (.lf 24260953 24260953) (.lf 29222891 29222891)) (.spT (.lf 24239667 24239667) (.lf 29202601 29202601)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220200559000119919747388145664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220123187747664583480206950400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220084502121436915346616352768, 0, true⟩) (by decide +kernel) c4_B0b_sub_130_p0 c4_B0b_sub_130_p1) c4_B0b_sub_130_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220161873373892251613797548032, 0, true⟩) (by decide +kernel) c4_B0b_sub_130_p3 c4_B0b_sub_130_p4) c4_B0b_sub_130_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220277930252575256014569340928, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220239244626347587880978743296, 0, true⟩) (by decide +kernel) c4_B0b_sub_130_p6 c4_B0b_sub_130_p7) c4_B0b_sub_130_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220316615878802924148159938560, 0, true⟩) (by decide +kernel) c4_B0b_sub_130_p9 c4_B0b_sub_130_p10) c4_B0b_sub_130_p11)))

private theorem c4_B0b_sub_131_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13055517 13055517) (.lf 15537363 15537363)) (.spT (.lf 13043864 13043864) (.lf 15525965 15525965))) (.spC (.spT (.lf 18019209 18019209) (.lf 19115408 19405299)) (.spT (.lf 18008065 18008065) (.lf 19096732 19386622)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13032247 13032247) (.lf 15514605 15514605)) (.spT (.lf 13020666 13020666) (.lf 15503283 15503283))) (.spC (.spT (.lf 17996963 17996963) (.lf 19087357 19384106)) (.spT (.lf 17985900 17985900) (.lf 19078037 19365466)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24218565 24218565) (.lf 29182511 29182511)) (.spT (.lf 24197644 24197644) (.lf 29162619 29162619))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13009122 13009122) (.lf 15492000 15492000)) (.spT (.lf 12997613 12997613) (.lf 15480754 15480754))) (.spC (.spT (.lf 17974878 17974878) (.lf 19068772 19355136)) (.spT (.lf 17963895 17963895) (.lf 19059461 19345825)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12986140 12986140) (.lf 15469546 15469546)) (.spT (.lf 12974703 12974703) (.lf 15458376 15458376))) (.spC (.spT (.lf 17952952 17952952) (.lf 19050113 19336437)) (.spT (.lf 17942049 17942049) (.lf 19040812 19327135)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩ ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24176904 24176904) (.lf 29142923 29142923)) (.spT (.lf 24156343 24156343) (.lf 29123421 29123421))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12963301 12963301) (.lf 15447243 15447243)) (.spT (.lf 12951935 12951935) (.lf 15436147 15436147))) (.spC (.spT (.lf 17931185 17931185) (.lf 19022226 19313122)) (.spT (.lf 17920360 17920360) (.lf 19012942 19303838)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12940604 12940604) (.lf 15425089 15425089)) (.spT (.lf 12929307 12929307) (.lf 15414067 15414067))) (.spC (.spT (.lf 17909574 17909574) (.lf 19003595 19289966)) (.spT (.lf 17898827 17898827) (.lf 18994321 19280692)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩ ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24135960 24135960) (.lf 29104113 29104113)) (.spT (.lf 24115752 24115752) (.lf 29084996 29084996))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12918046 12918046) (.lf 15403082 15403082)) (.spT (.lf 12906819 12906819) (.lf 15392134 15392134))) (.spC (.spT (.lf 17888119 17888119) (.lf 18980226 19266701)) (.spT (.lf 17877449 17877449) (.lf 18970954 19257429)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12895627 12895627) (.lf 15381222 15381222)) (.spT (.lf 12884469 12884469) (.lf 15370347 15370347))) (.spC (.spT (.lf 17866818 17866818) (.lf 18961618 19248052)) (.spT (.lf 17856225 17856225) (.lf 18952355 19238789)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_131_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24095718 24095718) (.lf 29066069 29066069)) (.spT (.lf 24075858 24075858) (.lf 29047331 29047331))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_131 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13055517 13055517) (.lf 15537363 15537363)) (.spT (.lf 13043864 13043864) (.lf 15525965 15525965))) (.spC (.spT (.lf 18019209 18019209) (.lf 19115408 19405299)) (.spT (.lf 18008065 18008065) (.lf 19096732 19386622)))) (.spT (.spC (.spT (.lf 13032247 13032247) (.lf 15514605 15514605)) (.spT (.lf 13020666 13020666) (.lf 15503283 15503283))) (.spC (.spT (.lf 17996963 17996963) (.lf 19087357 19384106)) (.spT (.lf 17985900 17985900) (.lf 19078037 19365466))))) (.spC (.spT (.lf 24218565 24218565) (.lf 29182511 29182511)) (.spT (.lf 24197644 24197644) (.lf 29162619 29162619)))) (.spT (.spC (.spT (.spC (.spT (.lf 13009122 13009122) (.lf 15492000 15492000)) (.spT (.lf 12997613 12997613) (.lf 15480754 15480754))) (.spC (.spT (.lf 17974878 17974878) (.lf 19068772 19355136)) (.spT (.lf 17963895 17963895) (.lf 19059461 19345825)))) (.spT (.spC (.spT (.lf 12986140 12986140) (.lf 15469546 15469546)) (.spT (.lf 12974703 12974703) (.lf 15458376 15458376))) (.spC (.spT (.lf 17952952 17952952) (.lf 19050113 19336437)) (.spT (.lf 17942049 17942049) (.lf 19040812 19327135))))) (.spC (.spT (.lf 24176904 24176904) (.lf 29142923 29142923)) (.spT (.lf 24156343 24156343) (.lf 29123421 29123421))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12963301 12963301) (.lf 15447243 15447243)) (.spT (.lf 12951935 12951935) (.lf 15436147 15436147))) (.spC (.spT (.lf 17931185 17931185) (.lf 19022226 19313122)) (.spT (.lf 17920360 17920360) (.lf 19012942 19303838)))) (.spT (.spC (.spT (.lf 12940604 12940604) (.lf 15425089 15425089)) (.spT (.lf 12929307 12929307) (.lf 15414067 15414067))) (.spC (.spT (.lf 17909574 17909574) (.lf 19003595 19289966)) (.spT (.lf 17898827 17898827) (.lf 18994321 19280692))))) (.spC (.spT (.lf 24135960 24135960) (.lf 29104113 29104113)) (.spT (.lf 24115752 24115752) (.lf 29084996 29084996)))) (.spT (.spC (.spT (.spC (.spT (.lf 12918046 12918046) (.lf 15403082 15403082)) (.spT (.lf 12906819 12906819) (.lf 15392134 15392134))) (.spC (.spT (.lf 17888119 17888119) (.lf 18980226 19266701)) (.spT (.lf 17877449 17877449) (.lf 18970954 19257429)))) (.spT (.spC (.spT (.lf 12895627 12895627) (.lf 15381222 15381222)) (.spT (.lf 12884469 12884469) (.lf 15370347 15370347))) (.spC (.spT (.lf 17866818 17866818) (.lf 18961618 19248052)) (.spT (.lf 17856225 17856225) (.lf 18952355 19238789))))) (.spC (.spT (.lf 24095718 24095718) (.lf 29066069 29066069)) (.spT (.lf 24075858 24075858) (.lf 29047331 29047331)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220510044009941264816112926720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220432672757485928548931731456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220393987131258260415341133824, 0, true⟩) (by decide +kernel) c4_B0b_sub_131_p0 c4_B0b_sub_131_p1) c4_B0b_sub_131_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220471358383713596682522329088, 0, true⟩) (by decide +kernel) c4_B0b_sub_131_p3 c4_B0b_sub_131_p4) c4_B0b_sub_131_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220587415262396601083294121984, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220548729636168932949703524352, 0, true⟩) (by decide +kernel) c4_B0b_sub_131_p6 c4_B0b_sub_131_p7) c4_B0b_sub_131_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220626100888624269216884719616, 0, true⟩) (by decide +kernel) c4_B0b_sub_131_p9 c4_B0b_sub_131_p10) c4_B0b_sub_131_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13448616 13448616) (.lf 14573958 14797094)) (.spT (.lf 13435710 13435710) (.lf 14559733 14782869))) (.spC (.lf 19635590 19635590) (.lf 19623150 19623150))) (.spT (.spC (.spT (.lf 13422846 13422846) (.lf 14552592 14775802)) (.spT (.lf 13410024 13410024) (.lf 14531296 14754506))) (.spC (.lf 19450912 19778497) (.lf 19441414 19750005)))) (.spC (.spT (.lf 24579129 24579129) (.lf 29528894 29528894)) (.spT (.lf 24555101 24555101) (.lf 29505622 29505622)))) (.spT (.spC (.spT (.spC (.spT (.lf 13397243 13397243) (.lf 14524225 14742897)) (.spT (.lf 13384504 13384504) (.lf 14510041 14728713))) (.spC (.lf 19431954 19735923) (.lf 19412977 19726435))) (.spT (.spC (.spT (.lf 13371805 13371805) (.lf 14495830 14714575)) (.spT (.lf 13359148 13359148) (.lf 14488752 14707497))) (.spC (.lf 19393964 19716780) (.lf 19393964 19697840)))) (.spC (.spT (.lf 24531281 24531281) (.lf 29482575 29482575)) (.spT (.lf 24507666 24507666) (.lf 29459752 29459752))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13346532 13346532) (.lf 15822877 15822877)) (.spT (.lf 13333956 13333956) (.lf 15810506 15810506))) (.spC (.spT (.lf 18299223 18299223) (.lf 19381490 19688352)) (.spT (.lf 18287057 18287057) (.lf 19372031 19678893)))) (.spT (.spC (.spT (.lf 13321420 13321420) (.lf 14455492 14673011)) (.spT (.lf 13308925 13308925) (.lf 15785891 15785891))) (.spC (.lf 19334306 19659956) (.spT (.lf 18262858 18262858) (.lf 19343746 19650516))))) (.spC (.spT (.lf 24484254 24484254) (.lf 29437150 29437150)) (.spT (.lf 24461045 24461045) (.lf 29414768 29414768)))) (.spT (.spC (.spT (.spC (.spT (.lf 13296470 13296470) (.lf 15773648 15773648)) (.spT (.lf 13284055 13284055) (.lf 15761446 15761446))) (.spC (.spT (.lf 18250825 18250825) (.lf 19334269 19641153)) (.spT (.lf 18238837 18238837) (.lf 19324838 19622290)))) (.spT (.spC (.spT (.lf 13271679 13271679) (.lf 15749286 15749286)) (.spT (.lf 13259343 13259343) (.lf 15737167 15737167))) (.spC (.lf 19277754 19603373) (.spT (.lf 18214991 18214991) (.lf 19296580 19603373))))) (.spC (.spT (.lf 24438035 24438035) (.lf 29392603 29392603)) (.spT (.lf 24415224 24415224) (.lf 29370653 29370653)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13247047 13247047) (.lf 15725091 15725091)) (.spT (.lf 13234790 13234790) (.lf 15713055 15713055))) (.spC (.lf 19256118 19581739) (.spT (.lf 18191321 18191321) (.lf 19274923 19572337)))) (.spT (.spC (.spT (.lf 13222571 13222571) (.lf 15701061 15701061)) (.spT (.lf 13210392 13210392) (.lf 15689108 15689108))) (.spC (.spT (.lf 18179551 18179551) (.lf 19265512 19562889)) (.spT (.lf 18167824 18167824) (.lf 19256118 19553495))))) (.spC (.spT (.lf 24392609 24392609) (.lf 29348918 29348918)) (.spT (.lf 24370189 24370189) (.lf 29327394 29327394)))) (.spT (.spC (.spT (.spC (.spT (.lf 13198251 13198251) (.lf 15677195 15677195)) (.spT (.lf 13186149 13186149) (.lf 15665323 15665323))) (.spC (.spT (.lf 18156140 18156140) (.lf 19246670 19538569)) (.spT (.lf 18144498 18144498) (.lf 19227911 19529189)))) (.spT (.spC (.spT (.lf 13174085 13174085) (.lf 15653492 15653492)) (.spT (.lf 13162059 13162059) (.lf 15641701 15641701))) (.spC (.spT (.lf 18132899 18132899) (.lf 19218317 19510366)) (.spT (.lf 18121343 18121343) (.lf 19218317 19510366))))) (.spC (.spT (.lf 24347962 24347962) (.lf 29306080 29306080)) (.spT (.lf 24325926 24325926) (.lf 29284975 29284975))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13150071 13150071) (.lf 15629950 15629950)) (.spT (.lf 13138121 13138121) (.lf 15618238 15618238))) (.spC (.spT (.lf 18109828 18109828) (.lf 19199599 19491783)) (.spT (.lf 18098356 18098356) (.lf 19190215 19482399)))) (.spT (.spC (.spT (.lf 13126209 13126209) (.lf 15606567 15606567)) (.spT (.lf 13114334 13114334) (.lf 15594935 15594935))) (.spC (.spT (.lf 18086925 18086925) (.lf 19171666 19472933)) (.spT (.lf 18075536 18075536) (.lf 19162323 19463590))))) (.spC (.spT (.lf 24304081 24304081) (.lf 29264076 29264076)) (.spT (.lf 24282424 24282424) (.lf 29243382 29243382)))) (.spT (.spC (.spT (.spC (.spT (.lf 13102496 13102496) (.lf 15583342 15583342)) (.spT (.lf 13090696 13090696) (.lf 15571789 15571789))) (.spC (.spT (.lf 18064188 18064188) (.lf 19152780 19449543)) (.spT (.lf 18052882 18052882) (.lf 19143424 19440187)))) (.spT (.spC (.spT (.lf 13078933 13078933) (.lf 15560275 15560275)) (.spT (.lf 13067207 13067207) (.lf 15548799 15548799))) (.spC (.spT (.lf 18041617 18041617) (.lf 19134058 19430780)) (.spT (.lf 18030392 18030392) (.lf 19124711 19412085))))) (.spC (.spT (.lf 24260953 24260953) (.lf 29222891 29222891)) (.spT (.lf 24239667 24239667) (.lf 29202601 29202601)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13055517 13055517) (.lf 15537363 15537363)) (.spT (.lf 13043864 13043864) (.lf 15525965 15525965))) (.spC (.spT (.lf 18019209 18019209) (.lf 19115408 19405299)) (.spT (.lf 18008065 18008065) (.lf 19096732 19386622)))) (.spT (.spC (.spT (.lf 13032247 13032247) (.lf 15514605 15514605)) (.spT (.lf 13020666 13020666) (.lf 15503283 15503283))) (.spC (.spT (.lf 17996963 17996963) (.lf 19087357 19384106)) (.spT (.lf 17985900 17985900) (.lf 19078037 19365466))))) (.spC (.spT (.lf 24218565 24218565) (.lf 29182511 29182511)) (.spT (.lf 24197644 24197644) (.lf 29162619 29162619)))) (.spT (.spC (.spT (.spC (.spT (.lf 13009122 13009122) (.lf 15492000 15492000)) (.spT (.lf 12997613 12997613) (.lf 15480754 15480754))) (.spC (.spT (.lf 17974878 17974878) (.lf 19068772 19355136)) (.spT (.lf 17963895 17963895) (.lf 19059461 19345825)))) (.spT (.spC (.spT (.lf 12986140 12986140) (.lf 15469546 15469546)) (.spT (.lf 12974703 12974703) (.lf 15458376 15458376))) (.spC (.spT (.lf 17952952 17952952) (.lf 19050113 19336437)) (.spT (.lf 17942049 17942049) (.lf 19040812 19327135))))) (.spC (.spT (.lf 24176904 24176904) (.lf 29142923 29142923)) (.spT (.lf 24156343 24156343) (.lf 29123421 29123421))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12963301 12963301) (.lf 15447243 15447243)) (.spT (.lf 12951935 12951935) (.lf 15436147 15436147))) (.spC (.spT (.lf 17931185 17931185) (.lf 19022226 19313122)) (.spT (.lf 17920360 17920360) (.lf 19012942 19303838)))) (.spT (.spC (.spT (.lf 12940604 12940604) (.lf 15425089 15425089)) (.spT (.lf 12929307 12929307) (.lf 15414067 15414067))) (.spC (.spT (.lf 17909574 17909574) (.lf 19003595 19289966)) (.spT (.lf 17898827 17898827) (.lf 18994321 19280692))))) (.spC (.spT (.lf 24135960 24135960) (.lf 29104113 29104113)) (.spT (.lf 24115752 24115752) (.lf 29084996 29084996)))) (.spT (.spC (.spT (.spC (.spT (.lf 12918046 12918046) (.lf 15403082 15403082)) (.spT (.lf 12906819 12906819) (.lf 15392134 15392134))) (.spC (.spT (.lf 17888119 17888119) (.lf 18980226 19266701)) (.spT (.lf 17877449 17877449) (.lf 18970954 19257429)))) (.spT (.spC (.spT (.lf 12895627 12895627) (.lf 15381222 15381222)) (.spT (.lf 12884469 12884469) (.lf 15370347 15370347))) (.spC (.spT (.lf 17866818 17866818) (.lf 18961618 19248052)) (.spT (.lf 17856225 17856225) (.lf 18952355 19238789))))) (.spC (.spT (.lf 24095718 24095718) (.lf 29066069 29066069)) (.spT (.lf 24075858 24075858) (.lf 29047331 29047331)))))) = true) :=
  ⟨c4_B0b_sub_129, c4_B0b_sub_130, c4_B0b_sub_131⟩
