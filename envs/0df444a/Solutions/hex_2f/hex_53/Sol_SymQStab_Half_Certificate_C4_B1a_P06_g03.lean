-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P06_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:39.061372+00:00
-- url     : https://prove2.me/submissions/8f1eee99-3508-4099-a69d-11188468264f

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

private theorem c4_B1a_sub_114_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12576730 12576730) (.lf 13519037 14119829)) (.spT (.lf 12566969 12566969) (.lf 13512446 14113238))) (.lf 18927982 18927982)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12557236 12557236) (.lf 13499292 14100249)) (.spT (.lf 12547532 12547532) (.lf 13492710 14093668))) (.lf 18910401 18910401)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24012891 24012891) (.lf 25907536 27100027)) (.spT (.lf 23996818 23996818) (.lf 25894874 27074702))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12537856 12537856) (.lf 13486122 14084986)) (.spT (.lf 12528208 12528208) (.lf 13479546 14071835))) (.lf 18892950 18892950)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12518588 12518588) (.lf 13466402 14064112)) (.spT (.lf 12508996 12508996) (.lf 13459830 14050967))) (.lf 18875627 18875627)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩ ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23980887 23980887) (.lf 25879327 27064279)) (.spT (.lf 23965098 23965098) (.lf 25866697 27039019))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12499431 12499431) (.lf 13446676 14046014)) (.spT (.lf 12489895 12489895) (.lf 13440117 14032896))) (.lf 18858431 18858431)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12480385 12480385) (.lf 13433560 14025187)) (.spT (.lf 12470904 12470904) (.lf 13420448 14012074))) (.lf 18841361 18841361)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩ ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23949448 23949448) (.lf 25856991 27028844)) (.spT (.lf 23933937 23933937) (.lf 25844366 27016218))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12461449 12461449) (.lf 13413889 14003535)) (.spT (.lf 12452022 12452022) (.lf 13400789 13990435))) (.lf 18824416 18824416)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12442622 12442622) (.lf 13394259 13984067)) (.spT (.lf 12433249 12433249) (.lf 13387718 13970987))) (.lf 18807596 18807596)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_114_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23918564 23918564) (.lf 25831740 26993062)) (.spT (.lf 23903327 23903327) (.lf 25819133 26980455))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_114 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12576730 12576730) (.lf 13519037 14119829)) (.spT (.lf 12566969 12566969) (.lf 13512446 14113238))) (.lf 18927982 18927982)) (.spT (.spC (.spT (.lf 12557236 12557236) (.lf 13499292 14100249)) (.spT (.lf 12547532 12547532) (.lf 13492710 14093668))) (.lf 18910401 18910401))) (.spC (.spT (.lf 24012891 24012891) (.lf 25907536 27100027)) (.spT (.lf 23996818 23996818) (.lf 25894874 27074702)))) (.spT (.spC (.spT (.spC (.spT (.lf 12537856 12537856) (.lf 13486122 14084986)) (.spT (.lf 12528208 12528208) (.lf 13479546 14071835))) (.lf 18892950 18892950)) (.spT (.spC (.spT (.lf 12518588 12518588) (.lf 13466402 14064112)) (.spT (.lf 12508996 12508996) (.lf 13459830 14050967))) (.lf 18875627 18875627))) (.spC (.spT (.lf 23980887 23980887) (.lf 25879327 27064279)) (.spT (.lf 23965098 23965098) (.lf 25866697 27039019))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12499431 12499431) (.lf 13446676 14046014)) (.spT (.lf 12489895 12489895) (.lf 13440117 14032896))) (.lf 18858431 18858431)) (.spT (.spC (.spT (.lf 12480385 12480385) (.lf 13433560 14025187)) (.spT (.lf 12470904 12470904) (.lf 13420448 14012074))) (.lf 18841361 18841361))) (.spC (.spT (.lf 23949448 23949448) (.lf 25856991 27028844)) (.spT (.lf 23933937 23933937) (.lf 25844366 27016218)))) (.spT (.spC (.spT (.spC (.spT (.lf 12461449 12461449) (.lf 13413889 14003535)) (.spT (.lf 12452022 12452022) (.lf 13400789 13990435))) (.lf 18824416 18824416)) (.spT (.spC (.spT (.lf 12442622 12442622) (.lf 13394259 13984067)) (.spT (.lf 12433249 12433249) (.lf 13387718 13970987))) (.lf 18807596 18807596))) (.spC (.spT (.lf 23918564 23918564) (.lf 25831740 26993062)) (.spT (.lf 23903327 23903327) (.lf 25819133 26980455)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221747984049226645091012050944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221670612796771308823830855680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221631927170543640690240258048, 0, true⟩) (by decide +kernel) c4_B1a_sub_114_p0 c4_B1a_sub_114_p1) c4_B1a_sub_114_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221709298422998976957421453312, 0, true⟩) (by decide +kernel) c4_B1a_sub_114_p3 c4_B1a_sub_114_p4) c4_B1a_sub_114_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221825355301681981358193246208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221786669675454313224602648576, 0, true⟩) (by decide +kernel) c4_B1a_sub_114_p6 c4_B1a_sub_114_p7) c4_B1a_sub_114_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221864040927909649491783843840, 0, true⟩) (by decide +kernel) c4_B1a_sub_114_p9 c4_B1a_sub_114_p10) c4_B1a_sub_114_p11)))

private theorem c4_B1a_sub_115_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12423903 12423903) (.lf 13381151 13964849)) (.spT (.lf 12414584 12414584) (.lf 13368083 13951782))) (.lf 18790899 18790899)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12405291 12405291) (.lf 13361556 13944153)) (.spT (.lf 12396025 12396025) (.lf 13355029 13937625))) (.lf 18774325 18774325)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23888227 23888227) (.lf 25806449 26967410)) (.spT (.lf 23873261 23873261) (.lf 25793860 26954822))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12386786 12386786) (.lf 13341993 13922503)) (.spT (.lf 12377573 12377573) (.lf 13335472 13915982))) (.lf 18757872 18757872)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12368386 12368386) (.lf 13328951 13909569)) (.spT (.lf 12359226 12359226) (.lf 13315922 13896540))) (.lf 18741540 18741540)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23858429 23858429) (.lf 25781259 26931834)) (.spT (.lf 23843730 23843730) (.lf 25768683 26919258))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12350091 12350091) (.lf 13309448 13890577)) (.spT (.lf 12340983 12340983) (.lf 13302943 13877567))) (.lf 18725328 18725328)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12331901 12331901) (.lf 13296425 13871164)) (.spT (.lf 12322844 12322844) (.lf 13289927 13858166))) (.lf 18709234 18709234)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23829163 23829163) (.lf 25743537 26906346)) (.spT (.lf 23814727 23814727) (.lf 25743537 26893788))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12313813 12313813) (.lf 13276970 13850881)) (.spT (.lf 12304808 12304808) (.lf 13263979 13837890))) (.lf 18693259 18693259)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12295828 12295828) (.lf 13263979 13830284)) (.spT (.lf 12286874 12286874) (.lf 13251001 13817306))) (.lf 18677401 18677401)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_115_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23800421 23800421) (.lf 25730924 26868298)) (.spT (.lf 23786243 23786243) (.lf 25705845 26855758))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_115 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12423903 12423903) (.lf 13381151 13964849)) (.spT (.lf 12414584 12414584) (.lf 13368083 13951782))) (.lf 18790899 18790899)) (.spT (.spC (.spT (.lf 12405291 12405291) (.lf 13361556 13944153)) (.spT (.lf 12396025 12396025) (.lf 13355029 13937625))) (.lf 18774325 18774325))) (.spC (.spT (.lf 23888227 23888227) (.lf 25806449 26967410)) (.spT (.lf 23873261 23873261) (.lf 25793860 26954822)))) (.spT (.spC (.spT (.spC (.spT (.lf 12386786 12386786) (.lf 13341993 13922503)) (.spT (.lf 12377573 12377573) (.lf 13335472 13915982))) (.lf 18757872 18757872)) (.spT (.spC (.spT (.lf 12368386 12368386) (.lf 13328951 13909569)) (.spT (.lf 12359226 12359226) (.lf 13315922 13896540))) (.lf 18741540 18741540))) (.spC (.spT (.lf 23858429 23858429) (.lf 25781259 26931834)) (.spT (.lf 23843730 23843730) (.lf 25768683 26919258))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12350091 12350091) (.lf 13309448 13890577)) (.spT (.lf 12340983 12340983) (.lf 13302943 13877567))) (.lf 18725328 18725328)) (.spT (.spC (.spT (.lf 12331901 12331901) (.lf 13296425 13871164)) (.spT (.lf 12322844 12322844) (.lf 13289927 13858166))) (.lf 18709234 18709234))) (.spC (.spT (.lf 23829163 23829163) (.lf 25743537 26906346)) (.spT (.lf 23814727 23814727) (.lf 25743537 26893788)))) (.spT (.spC (.spT (.spC (.spT (.lf 12313813 12313813) (.lf 13276970 13850881)) (.spT (.lf 12304808 12304808) (.lf 13263979 13837890))) (.lf 18693259 18693259)) (.spT (.spC (.spT (.lf 12295828 12295828) (.lf 13263979 13830284)) (.spT (.lf 12286874 12286874) (.lf 13251001 13817306))) (.lf 18677401 18677401))) (.spC (.spT (.lf 23800421 23800421) (.lf 25730924 26868298)) (.spT (.lf 23786243 23786243) (.lf 25705845 26855758)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩) (by decide +kernel) c4_B1a_sub_115_p0 c4_B1a_sub_115_p1) c4_B1a_sub_115_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩) (by decide +kernel) c4_B1a_sub_115_p3 c4_B1a_sub_115_p4) c4_B1a_sub_115_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩) (by decide +kernel) c4_B1a_sub_115_p6 c4_B1a_sub_115_p7) c4_B1a_sub_115_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩) (by decide +kernel) c4_B1a_sub_115_p9 c4_B1a_sub_115_p10) c4_B1a_sub_115_p11)))

private theorem c4_B1a_sub_116_p0 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12277945 12277945) (.lf 13241144 13813075)) (.spT (.lf 12269041 12269041) (.lf 13228175 13800106))) (.lf 18661659 18661659)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p1 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12260163 12260163) (.lf 13225042 13797020)) (.spT (.lf 12251309 12251309) (.lf 13218594 13790572))) (.lf 18646033 18646033)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p2 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23772194 23772194) (.lf 25699018 26850979)) (.spT (.lf 23758273 23758273) (.lf 25699018 26825858))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p3 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12242481 12242481) (.lf 13215339 13777600)) (.spT (.lf 12233677 12233677) (.lf 13202396 13764656))) (.lf 18630521 18630521)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p4 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12224898 12224898) (.lf 13192817 13756402)) (.spT (.lf 12216144 12216144) (.lf 13186385 13743537))) (.lf 18615123 18615123)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p5 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23744477 23744477) (.lf 25686481 26815551)) (.spT (.lf 23730807 23730807) (.lf 25673933 26790454))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p6 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12207414 12207414) (.lf 13183125 13745981)) (.spT (.lf 12198709 12198709) (.lf 13170213 13733069))) (.lf 18599838 18599838)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p7 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12190028 12190028) (.lf 13160649 13723552)) (.spT (.lf 12181372 12181372) (.lf 13147809 13710713))) (.lf 18584665 18584665)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p8 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23717262 23717262) (.lf 25661397 26790125)) (.spT (.lf 23703840 23703840) (.lf 25661397 26777595))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p9 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12172740 12172740) (.lf 13147803 13708589)) (.spT (.lf 12164132 12164132) (.lf 13141390 13695762))) (.lf 18569604 18569604)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p10 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12155548 12155548) (.lf 13128562 13688176)) (.spT (.lf 12146988 12146988) (.lf 13122152 13675355))) (.lf 18554653 18554653)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_116_p11 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23690541 23690541) (.lf 25636349 26754771)) (.spT (.lf 23677364 23677364) (.lf 25623831 26742253))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_116 :
    evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12277945 12277945) (.lf 13241144 13813075)) (.spT (.lf 12269041 12269041) (.lf 13228175 13800106))) (.lf 18661659 18661659)) (.spT (.spC (.spT (.lf 12260163 12260163) (.lf 13225042 13797020)) (.spT (.lf 12251309 12251309) (.lf 13218594 13790572))) (.lf 18646033 18646033))) (.spC (.spT (.lf 23772194 23772194) (.lf 25699018 26850979)) (.spT (.lf 23758273 23758273) (.lf 25699018 26825858)))) (.spT (.spC (.spT (.spC (.spT (.lf 12242481 12242481) (.lf 13215339 13777600)) (.spT (.lf 12233677 12233677) (.lf 13202396 13764656))) (.lf 18630521 18630521)) (.spT (.spC (.spT (.lf 12224898 12224898) (.lf 13192817 13756402)) (.spT (.lf 12216144 12216144) (.lf 13186385 13743537))) (.lf 18615123 18615123))) (.spC (.spT (.lf 23744477 23744477) (.lf 25686481 26815551)) (.spT (.lf 23730807 23730807) (.lf 25673933 26790454))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12207414 12207414) (.lf 13183125 13745981)) (.spT (.lf 12198709 12198709) (.lf 13170213 13733069))) (.lf 18599838 18599838)) (.spT (.spC (.spT (.lf 12190028 12190028) (.lf 13160649 13723552)) (.spT (.lf 12181372 12181372) (.lf 13147809 13710713))) (.lf 18584665 18584665))) (.spC (.spT (.lf 23717262 23717262) (.lf 25661397 26790125)) (.spT (.lf 23703840 23703840) (.lf 25661397 26777595)))) (.spT (.spC (.spT (.spC (.spT (.lf 12172740 12172740) (.lf 13147803 13708589)) (.spT (.lf 12164132 12164132) (.lf 13141390 13695762))) (.lf 18569604 18569604)) (.spT (.spC (.spT (.lf 12155548 12155548) (.lf 13128562 13688176)) (.spT (.lf 12146988 12146988) (.lf 13122152 13675355))) (.lf 18554653 18554653))) (.spC (.spT (.lf 23690541 23690541) (.lf 25636349 26754771)) (.spT (.lf 23677364 23677364) (.lf 25623831 26742253)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B1a_sub_116_p0 c4_B1a_sub_116_p1) c4_B1a_sub_116_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B1a_sub_116_p3 c4_B1a_sub_116_p4) c4_B1a_sub_116_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B1a_sub_116_p6 c4_B1a_sub_116_p7) c4_B1a_sub_116_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩) (by decide +kernel) c4_B1a_sub_116_p9 c4_B1a_sub_116_p10) c4_B1a_sub_116_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12576730 12576730) (.lf 13519037 14119829)) (.spT (.lf 12566969 12566969) (.lf 13512446 14113238))) (.lf 18927982 18927982)) (.spT (.spC (.spT (.lf 12557236 12557236) (.lf 13499292 14100249)) (.spT (.lf 12547532 12547532) (.lf 13492710 14093668))) (.lf 18910401 18910401))) (.spC (.spT (.lf 24012891 24012891) (.lf 25907536 27100027)) (.spT (.lf 23996818 23996818) (.lf 25894874 27074702)))) (.spT (.spC (.spT (.spC (.spT (.lf 12537856 12537856) (.lf 13486122 14084986)) (.spT (.lf 12528208 12528208) (.lf 13479546 14071835))) (.lf 18892950 18892950)) (.spT (.spC (.spT (.lf 12518588 12518588) (.lf 13466402 14064112)) (.spT (.lf 12508996 12508996) (.lf 13459830 14050967))) (.lf 18875627 18875627))) (.spC (.spT (.lf 23980887 23980887) (.lf 25879327 27064279)) (.spT (.lf 23965098 23965098) (.lf 25866697 27039019))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12499431 12499431) (.lf 13446676 14046014)) (.spT (.lf 12489895 12489895) (.lf 13440117 14032896))) (.lf 18858431 18858431)) (.spT (.spC (.spT (.lf 12480385 12480385) (.lf 13433560 14025187)) (.spT (.lf 12470904 12470904) (.lf 13420448 14012074))) (.lf 18841361 18841361))) (.spC (.spT (.lf 23949448 23949448) (.lf 25856991 27028844)) (.spT (.lf 23933937 23933937) (.lf 25844366 27016218)))) (.spT (.spC (.spT (.spC (.spT (.lf 12461449 12461449) (.lf 13413889 14003535)) (.spT (.lf 12452022 12452022) (.lf 13400789 13990435))) (.lf 18824416 18824416)) (.spT (.spC (.spT (.lf 12442622 12442622) (.lf 13394259 13984067)) (.spT (.lf 12433249 12433249) (.lf 13387718 13970987))) (.lf 18807596 18807596))) (.spC (.spT (.lf 23918564 23918564) (.lf 25831740 26993062)) (.spT (.lf 23903327 23903327) (.lf 25819133 26980455)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12423903 12423903) (.lf 13381151 13964849)) (.spT (.lf 12414584 12414584) (.lf 13368083 13951782))) (.lf 18790899 18790899)) (.spT (.spC (.spT (.lf 12405291 12405291) (.lf 13361556 13944153)) (.spT (.lf 12396025 12396025) (.lf 13355029 13937625))) (.lf 18774325 18774325))) (.spC (.spT (.lf 23888227 23888227) (.lf 25806449 26967410)) (.spT (.lf 23873261 23873261) (.lf 25793860 26954822)))) (.spT (.spC (.spT (.spC (.spT (.lf 12386786 12386786) (.lf 13341993 13922503)) (.spT (.lf 12377573 12377573) (.lf 13335472 13915982))) (.lf 18757872 18757872)) (.spT (.spC (.spT (.lf 12368386 12368386) (.lf 13328951 13909569)) (.spT (.lf 12359226 12359226) (.lf 13315922 13896540))) (.lf 18741540 18741540))) (.spC (.spT (.lf 23858429 23858429) (.lf 25781259 26931834)) (.spT (.lf 23843730 23843730) (.lf 25768683 26919258))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12350091 12350091) (.lf 13309448 13890577)) (.spT (.lf 12340983 12340983) (.lf 13302943 13877567))) (.lf 18725328 18725328)) (.spT (.spC (.spT (.lf 12331901 12331901) (.lf 13296425 13871164)) (.spT (.lf 12322844 12322844) (.lf 13289927 13858166))) (.lf 18709234 18709234))) (.spC (.spT (.lf 23829163 23829163) (.lf 25743537 26906346)) (.spT (.lf 23814727 23814727) (.lf 25743537 26893788)))) (.spT (.spC (.spT (.spC (.spT (.lf 12313813 12313813) (.lf 13276970 13850881)) (.spT (.lf 12304808 12304808) (.lf 13263979 13837890))) (.lf 18693259 18693259)) (.spT (.spC (.spT (.lf 12295828 12295828) (.lf 13263979 13830284)) (.spT (.lf 12286874 12286874) (.lf 13251001 13817306))) (.lf 18677401 18677401))) (.spC (.spT (.lf 23800421 23800421) (.lf 25730924 26868298)) (.spT (.lf 23786243 23786243) (.lf 25705845 26855758)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12277945 12277945) (.lf 13241144 13813075)) (.spT (.lf 12269041 12269041) (.lf 13228175 13800106))) (.lf 18661659 18661659)) (.spT (.spC (.spT (.lf 12260163 12260163) (.lf 13225042 13797020)) (.spT (.lf 12251309 12251309) (.lf 13218594 13790572))) (.lf 18646033 18646033))) (.spC (.spT (.lf 23772194 23772194) (.lf 25699018 26850979)) (.spT (.lf 23758273 23758273) (.lf 25699018 26825858)))) (.spT (.spC (.spT (.spC (.spT (.lf 12242481 12242481) (.lf 13215339 13777600)) (.spT (.lf 12233677 12233677) (.lf 13202396 13764656))) (.lf 18630521 18630521)) (.spT (.spC (.spT (.lf 12224898 12224898) (.lf 13192817 13756402)) (.spT (.lf 12216144 12216144) (.lf 13186385 13743537))) (.lf 18615123 18615123))) (.spC (.spT (.lf 23744477 23744477) (.lf 25686481 26815551)) (.spT (.lf 23730807 23730807) (.lf 25673933 26790454))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12207414 12207414) (.lf 13183125 13745981)) (.spT (.lf 12198709 12198709) (.lf 13170213 13733069))) (.lf 18599838 18599838)) (.spT (.spC (.spT (.lf 12190028 12190028) (.lf 13160649 13723552)) (.spT (.lf 12181372 12181372) (.lf 13147809 13710713))) (.lf 18584665 18584665))) (.spC (.spT (.lf 23717262 23717262) (.lf 25661397 26790125)) (.spT (.lf 23703840 23703840) (.lf 25661397 26777595)))) (.spT (.spC (.spT (.spC (.spT (.lf 12172740 12172740) (.lf 13147803 13708589)) (.spT (.lf 12164132 12164132) (.lf 13141390 13695762))) (.lf 18569604 18569604)) (.spT (.spC (.spT (.lf 12155548 12155548) (.lf 13128562 13688176)) (.spT (.lf 12146988 12146988) (.lf 13122152 13675355))) (.lf 18554653 18554653))) (.spC (.spT (.lf 23690541 23690541) (.lf 25636349 26754771)) (.spT (.lf 23677364 23677364) (.lf 25623831 26742253)))))) = true) :=
  ⟨c4_B1a_sub_114, c4_B1a_sub_115, c4_B1a_sub_116⟩
