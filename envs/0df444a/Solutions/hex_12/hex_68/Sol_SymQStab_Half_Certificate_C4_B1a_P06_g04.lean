-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P06_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:29:19.248551+00:00
-- url     : https://prove2.me/submissions/40a17e13-d1df-4dd2-bc62-c1b704f5351a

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

private theorem c4_B1a_sub_117_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39283153 39283153) (.lf 49325983 49325983)) (.spT (.lf 39200885 39200885) (.lf 49241512 49241512))) (.spC (.spT (.lf 39120373 39120373) (.lf 49159043 49159043)) (.spT (.lf 39041579 39041579) (.lf 49078533 49078533)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_117_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38964465 38964465) (.lf 48999941 48999941)) (.spT (.lf 38888996 38888996) (.lf 48923224 48923224))) (.spC (.spT (.lf 38815138 38815138) (.lf 48848345 48848345)) (.spT (.lf 38742855 38742855) (.lf 48775264 48775264)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_117_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38672116 38672116) (.lf 48703944 48703944)) (.spT (.lf 38602889 38602889) (.lf 48634349 48634349))) (.spC (.spT (.lf 38535143 38535143) (.lf 48566444 48566444)) (.spT (.lf 38468847 38468847) (.lf 48500194 48500194)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_117_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38403973 38403973) (.lf 48435567 48435567)) (.spT (.lf 38340492 38340492) (.lf 48372530 48372530))) (.spC (.spT (.lf 38278377 38278377) (.lf 48311052 48311052)) (.spT (.lf 38217601 38217601) (.lf 48251101 48251101)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_117_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38158137 38158137) (.lf 48192650 48192650)) (.spT (.lf 38099961 38099961) (.lf 48135668 48135668))) (.spC (.spT (.lf 38043047 38043047) (.lf 48080128 48080128)) (.spT (.lf 37987372 37987372) (.lf 48026003 48026003)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_117_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37932912 37932912) (.lf 47973265 47973265)) (.spT (.lf 37879645 37879645) (.lf 47921889 47921889))) (.spC (.spT (.lf 37827548 37827548) (.lf 47871850 47871850)) (.spT (.lf 37776600 37776600) (.lf 47823123 47823123)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_117_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37726780 37726780) (.lf 47775685 47775685)) (.spT (.lf 37678067 37678067) (.lf 47729512 47729512))) (.spC (.spT (.lf 37630441 37630441) (.lf 47684582 47684582)) (.spT (.lf 37583883 37583883) (.lf 47640872 47640872)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_117_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37538375 37538375) (.lf 47598361 47598361)) (.spT (.lf 37493896 37493896) (.lf 47557028 47557028))) (.spC (.spT (.lf 37450431 37450431) (.lf 47516853 47516853)) (.spT (.lf 37407960 37407960) (.lf 47477816 47477816)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_117 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39283153 39283153) (.lf 49325983 49325983)) (.spT (.lf 39200885 39200885) (.lf 49241512 49241512))) (.spC (.spT (.lf 39120373 39120373) (.lf 49159043 49159043)) (.spT (.lf 39041579 39041579) (.lf 49078533 49078533)))) (.spC (.spC (.spT (.lf 38964465 38964465) (.lf 48999941 48999941)) (.spT (.lf 38888996 38888996) (.lf 48923224 48923224))) (.spC (.spT (.lf 38815138 38815138) (.lf 48848345 48848345)) (.spT (.lf 38742855 38742855) (.lf 48775264 48775264))))) (.spC (.spC (.spC (.spT (.lf 38672116 38672116) (.lf 48703944 48703944)) (.spT (.lf 38602889 38602889) (.lf 48634349 48634349))) (.spC (.spT (.lf 38535143 38535143) (.lf 48566444 48566444)) (.spT (.lf 38468847 38468847) (.lf 48500194 48500194)))) (.spC (.spC (.spT (.lf 38403973 38403973) (.lf 48435567 48435567)) (.spT (.lf 38340492 38340492) (.lf 48372530 48372530))) (.spC (.spT (.lf 38278377 38278377) (.lf 48311052 48311052)) (.spT (.lf 38217601 38217601) (.lf 48251101 48251101)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38158137 38158137) (.lf 48192650 48192650)) (.spT (.lf 38099961 38099961) (.lf 48135668 48135668))) (.spC (.spT (.lf 38043047 38043047) (.lf 48080128 48080128)) (.spT (.lf 37987372 37987372) (.lf 48026003 48026003)))) (.spC (.spC (.spT (.lf 37932912 37932912) (.lf 47973265 47973265)) (.spT (.lf 37879645 37879645) (.lf 47921889 47921889))) (.spC (.spT (.lf 37827548 37827548) (.lf 47871850 47871850)) (.spT (.lf 37776600 37776600) (.lf 47823123 47823123))))) (.spC (.spC (.spC (.spT (.lf 37726780 37726780) (.lf 47775685 47775685)) (.spT (.lf 37678067 37678067) (.lf 47729512 47729512))) (.spC (.spT (.lf 37630441 37630441) (.lf 47684582 47684582)) (.spT (.lf 37583883 37583883) (.lf 47640872 47640872)))) (.spC (.spC (.spT (.lf 37538375 37538375) (.lf 47598361 47598361)) (.spT (.lf 37493896 37493896) (.lf 47557028 47557028))) (.spC (.spT (.lf 37450431 37450431) (.lf 47516853 47516853)) (.spT (.lf 37407960 37407960) (.lf 47477816 47477816))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B1a_sub_117_p0 c4_B1a_sub_117_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B1a_sub_117_p2 c4_B1a_sub_117_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B1a_sub_117_p4 c4_B1a_sub_117_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B1a_sub_117_p6 c4_B1a_sub_117_p7)))

private theorem c4_B1a_sub_118_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37366468 37366468) (.lf 47439897 47439897)) (.spT (.lf 37325936 37325936) (.lf 47403077 47403077))) (.spC (.spT (.lf 37286350 37286350) (.lf 47367339 47367339)) (.spT (.lf 37247692 37247692) (.lf 47332663 47332663)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_118_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37209948 37209948) (.lf 47299033 47299033)) (.spT (.lf 37173103 37173103) (.lf 47266431 47266431))) (.spC (.spT (.lf 37137142 37137142) (.lf 47234840 47234840)) (.spT (.lf 37102049 37102049) (.lf 47204245 47204245)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_118_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37067812 37067812) (.lf 47174629 47174629)) (.spT (.lf 37034417 37034417) (.lf 47145977 47145977))) (.spC (.spT (.lf 37001850 37001850) (.lf 47118274 47118274)) (.spT (.lf 36970097 36970097) (.lf 47091504 47091504)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_118_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36939147 36939147) (.lf 47065653 47065653)) (.spT (.lf 36908987 36908987) (.lf 47040708 47040708))) (.spC (.spT (.lf 36879605 36879605) (.lf 47016654 47016654)) (.spT (.lf 36850988 36850988) (.lf 46993477 46993477)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_118_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36823125 36823125) (.lf 46971165 46971165)) (.spT (.lf 36796004 36796004) (.lf 46949706 46949706))) (.spC (.spT (.lf 36769616 36769616) (.lf 46929085 46929085)) (.spT (.lf 36743948 36743948) (.lf 46909291 46909291)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_118_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36718989 36718989) (.lf 46890312 46890312)) (.spT (.lf 36694731 36694731) (.lf 46872136 46872136))) (.spC (.spT (.lf 36671162 36671162) (.lf 46854751 46854751)) (.spT (.lf 36648272 36648272) (.lf 46838147 46838147)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_118_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36626052 36626052) (.lf 46822313 46822313)) (.spT (.lf 36604493 36604493) (.lf 46807236 46807236))) (.spC (.spT (.lf 36583584 36583584) (.lf 46792908 46792908)) (.spT (.lf 36563317 36563317) (.lf 46779318 46779318)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_118_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36543683 36543683) (.lf 46766456 46766456)) (.spT (.lf 36524673 36524673) (.lf 46754311 46754311))) (.spC (.spT (.lf 36506279 36506279) (.lf 46742875 46742875)) (.spT (.lf 36488493 36488493) (.lf 46732137 46732137)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_118 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37366468 37366468) (.lf 47439897 47439897)) (.spT (.lf 37325936 37325936) (.lf 47403077 47403077))) (.spC (.spT (.lf 37286350 37286350) (.lf 47367339 47367339)) (.spT (.lf 37247692 37247692) (.lf 47332663 47332663)))) (.spC (.spC (.spT (.lf 37209948 37209948) (.lf 47299033 47299033)) (.spT (.lf 37173103 37173103) (.lf 47266431 47266431))) (.spC (.spT (.lf 37137142 37137142) (.lf 47234840 47234840)) (.spT (.lf 37102049 37102049) (.lf 47204245 47204245))))) (.spC (.spC (.spC (.spT (.lf 37067812 37067812) (.lf 47174629 47174629)) (.spT (.lf 37034417 37034417) (.lf 47145977 47145977))) (.spC (.spT (.lf 37001850 37001850) (.lf 47118274 47118274)) (.spT (.lf 36970097 36970097) (.lf 47091504 47091504)))) (.spC (.spC (.spT (.lf 36939147 36939147) (.lf 47065653 47065653)) (.spT (.lf 36908987 36908987) (.lf 47040708 47040708))) (.spC (.spT (.lf 36879605 36879605) (.lf 47016654 47016654)) (.spT (.lf 36850988 36850988) (.lf 46993477 46993477)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36823125 36823125) (.lf 46971165 46971165)) (.spT (.lf 36796004 36796004) (.lf 46949706 46949706))) (.spC (.spT (.lf 36769616 36769616) (.lf 46929085 46929085)) (.spT (.lf 36743948 36743948) (.lf 46909291 46909291)))) (.spC (.spC (.spT (.lf 36718989 36718989) (.lf 46890312 46890312)) (.spT (.lf 36694731 36694731) (.lf 46872136 46872136))) (.spC (.spT (.lf 36671162 36671162) (.lf 46854751 46854751)) (.spT (.lf 36648272 36648272) (.lf 46838147 46838147))))) (.spC (.spC (.spC (.spT (.lf 36626052 36626052) (.lf 46822313 46822313)) (.spT (.lf 36604493 36604493) (.lf 46807236 46807236))) (.spC (.spT (.lf 36583584 36583584) (.lf 46792908 46792908)) (.spT (.lf 36563317 36563317) (.lf 46779318 46779318)))) (.spC (.spC (.spT (.lf 36543683 36543683) (.lf 46766456 46766456)) (.spT (.lf 36524673 36524673) (.lf 46754311 46754311))) (.spC (.spT (.lf 36506279 36506279) (.lf 46742875 46742875)) (.spT (.lf 36488493 36488493) (.lf 46732137 46732137))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220355301505030592281750536192, 0, true⟩) (by decide +kernel) c4_B1a_sub_118_p0 c4_B1a_sub_118_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩) (by decide +kernel) c4_B1a_sub_118_p2 c4_B1a_sub_118_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩) (by decide +kernel) c4_B1a_sub_118_p4 c4_B1a_sub_118_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩) (by decide +kernel) c4_B1a_sub_118_p6 c4_B1a_sub_118_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39283153 39283153) (.lf 49325983 49325983)) (.spT (.lf 39200885 39200885) (.lf 49241512 49241512))) (.spC (.spT (.lf 39120373 39120373) (.lf 49159043 49159043)) (.spT (.lf 39041579 39041579) (.lf 49078533 49078533)))) (.spC (.spC (.spT (.lf 38964465 38964465) (.lf 48999941 48999941)) (.spT (.lf 38888996 38888996) (.lf 48923224 48923224))) (.spC (.spT (.lf 38815138 38815138) (.lf 48848345 48848345)) (.spT (.lf 38742855 38742855) (.lf 48775264 48775264))))) (.spC (.spC (.spC (.spT (.lf 38672116 38672116) (.lf 48703944 48703944)) (.spT (.lf 38602889 38602889) (.lf 48634349 48634349))) (.spC (.spT (.lf 38535143 38535143) (.lf 48566444 48566444)) (.spT (.lf 38468847 38468847) (.lf 48500194 48500194)))) (.spC (.spC (.spT (.lf 38403973 38403973) (.lf 48435567 48435567)) (.spT (.lf 38340492 38340492) (.lf 48372530 48372530))) (.spC (.spT (.lf 38278377 38278377) (.lf 48311052 48311052)) (.spT (.lf 38217601 38217601) (.lf 48251101 48251101)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38158137 38158137) (.lf 48192650 48192650)) (.spT (.lf 38099961 38099961) (.lf 48135668 48135668))) (.spC (.spT (.lf 38043047 38043047) (.lf 48080128 48080128)) (.spT (.lf 37987372 37987372) (.lf 48026003 48026003)))) (.spC (.spC (.spT (.lf 37932912 37932912) (.lf 47973265 47973265)) (.spT (.lf 37879645 37879645) (.lf 47921889 47921889))) (.spC (.spT (.lf 37827548 37827548) (.lf 47871850 47871850)) (.spT (.lf 37776600 37776600) (.lf 47823123 47823123))))) (.spC (.spC (.spC (.spT (.lf 37726780 37726780) (.lf 47775685 47775685)) (.spT (.lf 37678067 37678067) (.lf 47729512 47729512))) (.spC (.spT (.lf 37630441 37630441) (.lf 47684582 47684582)) (.spT (.lf 37583883 37583883) (.lf 47640872 47640872)))) (.spC (.spC (.spT (.lf 37538375 37538375) (.lf 47598361 47598361)) (.spT (.lf 37493896 37493896) (.lf 47557028 47557028))) (.spC (.spT (.lf 37450431 37450431) (.lf 47516853 47516853)) (.spT (.lf 37407960 37407960) (.lf 47477816 47477816))))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 37366468 37366468) (.lf 47439897 47439897)) (.spT (.lf 37325936 37325936) (.lf 47403077 47403077))) (.spC (.spT (.lf 37286350 37286350) (.lf 47367339 47367339)) (.spT (.lf 37247692 37247692) (.lf 47332663 47332663)))) (.spC (.spC (.spT (.lf 37209948 37209948) (.lf 47299033 47299033)) (.spT (.lf 37173103 37173103) (.lf 47266431 47266431))) (.spC (.spT (.lf 37137142 37137142) (.lf 47234840 47234840)) (.spT (.lf 37102049 37102049) (.lf 47204245 47204245))))) (.spC (.spC (.spC (.spT (.lf 37067812 37067812) (.lf 47174629 47174629)) (.spT (.lf 37034417 37034417) (.lf 47145977 47145977))) (.spC (.spT (.lf 37001850 37001850) (.lf 47118274 47118274)) (.spT (.lf 36970097 36970097) (.lf 47091504 47091504)))) (.spC (.spC (.spT (.lf 36939147 36939147) (.lf 47065653 47065653)) (.spT (.lf 36908987 36908987) (.lf 47040708 47040708))) (.spC (.spT (.lf 36879605 36879605) (.lf 47016654 47016654)) (.spT (.lf 36850988 36850988) (.lf 46993477 46993477)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36823125 36823125) (.lf 46971165 46971165)) (.spT (.lf 36796004 36796004) (.lf 46949706 46949706))) (.spC (.spT (.lf 36769616 36769616) (.lf 46929085 46929085)) (.spT (.lf 36743948 36743948) (.lf 46909291 46909291)))) (.spC (.spC (.spT (.lf 36718989 36718989) (.lf 46890312 46890312)) (.spT (.lf 36694731 36694731) (.lf 46872136 46872136))) (.spC (.spT (.lf 36671162 36671162) (.lf 46854751 46854751)) (.spT (.lf 36648272 36648272) (.lf 46838147 46838147))))) (.spC (.spC (.spC (.spT (.lf 36626052 36626052) (.lf 46822313 46822313)) (.spT (.lf 36604493 36604493) (.lf 46807236 46807236))) (.spC (.spT (.lf 36583584 36583584) (.lf 46792908 46792908)) (.spT (.lf 36563317 36563317) (.lf 46779318 46779318)))) (.spC (.spC (.spT (.lf 36543683 36543683) (.lf 46766456 46766456)) (.spT (.lf 36524673 36524673) (.lf 46754311 46754311))) (.spC (.spT (.lf 36506279 36506279) (.lf 46742875 46742875)) (.spT (.lf 36488493 36488493) (.lf 46732137 46732137))))))) = true) :=
  ⟨c4_B1a_sub_117, c4_B1a_sub_118⟩
