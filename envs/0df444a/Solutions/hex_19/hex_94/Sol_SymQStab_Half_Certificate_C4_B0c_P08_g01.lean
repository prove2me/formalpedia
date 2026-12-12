-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P08_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:24:54.915024+00:00
-- url     : https://prove2.me/submissions/834fa7d3-0e83-4113-a1cc-76836528086c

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

private theorem c4_B0c_sub_127_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12288132 12288132) (.lf 14808746 14808746)) (.spT (.lf 12278915 12278915) (.lf 14799924 14799924))) (.spC (.lf 18354901 18778820) (.spT (.lf 17320934 17320934) (.lf 18363863 18787782)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12269724 12269724) (.lf 14791131 14791131)) (.spT (.lf 12260559 12260559) (.lf 14782366 14782366))) (.spC (.lf 18336976 18753083) (.spT (.lf 17304172 17304172) (.lf 18345930 18762037)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23627171 23627171) (.lf 28668794 28668794)) (.spT (.lf 23612369 23612369) (.lf 28655583 28655583))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12251421 12251421) (.lf 14773628 14773628)) (.spT (.lf 12242308 12242308) (.lf 14764918 14764918))) (.spC (.lf 18319078 18740570) (.spT (.lf 17287528 17287528) (.lf 18328022 18749514)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12233222 12233222) (.lf 14756236 14756236)) (.spT (.lf 12224162 12224162) (.lf 14747581 14747581))) (.spC (.spT (.lf 17279249 17279249) (.lf 18319043 18740474)) (.spT (.lf 17270999 17270999) (.lf 18310106 18731538)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩ ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23597699 23597699) (.lf 28642516 28642516)) (.spT (.lf 23583161 23583161) (.lf 28629593 28629593))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12215127 12215127) (.lf 14738953 14738953)) (.spT (.lf 12206118 12206118) (.lf 14730352 14730352))) (.spC (.lf 18274375 18695901) (.spT (.lf 17254586 17254586) (.lf 18292221 18713747)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12197135 12197135) (.lf 14721779 14721779)) (.spT (.lf 12188177 12188177) (.lf 14713233 14713233))) (.spC (.lf 18256494 18677960) (.spT (.lf 17238288 17238288) (.lf 18274323 18695788)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩ ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23568753 23568753) (.lf 28616812 28616812)) (.spT (.lf 23554475 23554475) (.lf 28604173 28604173))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12179245 12179245) (.lf 14704713 14704713)) (.spT (.lf 12170338 12170338) (.lf 14696220 14696220))) (.spC (.spT (.lf 17230181 17230181) (.lf 18286627 18696892)) (.spT (.lf 17222102 17222102) (.lf 18268751 18679016)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12161457 12161457) (.lf 14687754 14687754)) (.spT (.lf 12152600 12152600) (.lf 14679315 14679315))) (.spC (.spT (.lf 17214052 17214052) (.lf 18268821 18679026)) (.spT (.lf 17206030 17206030) (.lf 18250963 18661168)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_127_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23540325 23540325) (.lf 28591674 28591674)) (.spT (.lf 23526302 23526302) (.lf 28579314 28579314))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_127 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12288132 12288132) (.lf 14808746 14808746)) (.spT (.lf 12278915 12278915) (.lf 14799924 14799924))) (.spC (.lf 18354901 18778820) (.spT (.lf 17320934 17320934) (.lf 18363863 18787782)))) (.spT (.spC (.spT (.lf 12269724 12269724) (.lf 14791131 14791131)) (.spT (.lf 12260559 12260559) (.lf 14782366 14782366))) (.spC (.lf 18336976 18753083) (.spT (.lf 17304172 17304172) (.lf 18345930 18762037))))) (.spC (.spT (.lf 23627171 23627171) (.lf 28668794 28668794)) (.spT (.lf 23612369 23612369) (.lf 28655583 28655583)))) (.spT (.spC (.spT (.spC (.spT (.lf 12251421 12251421) (.lf 14773628 14773628)) (.spT (.lf 12242308 12242308) (.lf 14764918 14764918))) (.spC (.lf 18319078 18740570) (.spT (.lf 17287528 17287528) (.lf 18328022 18749514)))) (.spT (.spC (.spT (.lf 12233222 12233222) (.lf 14756236 14756236)) (.spT (.lf 12224162 12224162) (.lf 14747581 14747581))) (.spC (.spT (.lf 17279249 17279249) (.lf 18319043 18740474)) (.spT (.lf 17270999 17270999) (.lf 18310106 18731538))))) (.spC (.spT (.lf 23597699 23597699) (.lf 28642516 28642516)) (.spT (.lf 23583161 23583161) (.lf 28629593 28629593))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12215127 12215127) (.lf 14738953 14738953)) (.spT (.lf 12206118 12206118) (.lf 14730352 14730352))) (.spC (.lf 18274375 18695901) (.spT (.lf 17254586 17254586) (.lf 18292221 18713747)))) (.spT (.spC (.spT (.lf 12197135 12197135) (.lf 14721779 14721779)) (.spT (.lf 12188177 12188177) (.lf 14713233 14713233))) (.spC (.lf 18256494 18677960) (.spT (.lf 17238288 17238288) (.lf 18274323 18695788))))) (.spC (.spT (.lf 23568753 23568753) (.lf 28616812 28616812)) (.spT (.lf 23554475 23554475) (.lf 28604173 28604173)))) (.spT (.spC (.spT (.spC (.spT (.lf 12179245 12179245) (.lf 14704713 14704713)) (.spT (.lf 12170338 12170338) (.lf 14696220 14696220))) (.spC (.spT (.lf 17230181 17230181) (.lf 18286627 18696892)) (.spT (.lf 17222102 17222102) (.lf 18268751 18679016)))) (.spT (.spC (.spT (.lf 12161457 12161457) (.lf 14687754 14687754)) (.spT (.lf 12152600 12152600) (.lf 14679315 14679315))) (.spC (.spT (.lf 17214052 17214052) (.lf 18268821 18679026)) (.spT (.lf 17206030 17206030) (.lf 18250963 18661168))))) (.spC (.spT (.lf 23540325 23540325) (.lf 28591674 28591674)) (.spT (.lf 23526302 23526302) (.lf 28579314 28579314)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222057469059047990159736832000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221980097806592653892555636736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221941412180364985758965039104, 0, true⟩) (by decide +kernel) c4_B0c_sub_127_p0 c4_B0c_sub_127_p1) c4_B0c_sub_127_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222018783432820322026146234368, 0, true⟩) (by decide +kernel) c4_B0c_sub_127_p3 c4_B0c_sub_127_p4) c4_B0c_sub_127_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222134840311503326426918027264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222096154685275658293327429632, 0, true⟩) (by decide +kernel) c4_B0c_sub_127_p6 c4_B0c_sub_127_p7) c4_B0c_sub_127_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222173525937730994560508624896, 0, true⟩) (by decide +kernel) c4_B0c_sub_127_p9 c4_B0c_sub_127_p10) c4_B0c_sub_127_p11)))

private theorem c4_B0c_sub_128_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12143769 12143769) (.lf 14670902 14670902)) (.spT (.lf 12134963 12134963) (.lf 14662516 14662516))) (.spC (.spT (.lf 17198036 17198036) (.lf 18242836 18653217)) (.spT (.lf 17190069 17190069) (.lf 18242836 18653217)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12126181 12126181) (.lf 14654156 14654156)) (.spT (.lf 12117424 12117424) (.lf 14645822 14645822))) (.spC (.spT (.lf 17182131 17182131) (.lf 18233174 18643465)) (.spT (.lf 17174220 17174220) (.lf 18224262 18634553)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23512407 23512407) (.lf 28567093 28567093)) (.spT (.lf 23498637 23498637) (.lf 28555010 28555010))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12108692 12108692) (.lf 14637514 14637514)) (.spT (.lf 12099985 12099985) (.lf 14629233 14629233))) (.spC (.spT (.lf 17166337 17166337) (.lf 18215355 18625772)) (.spT (.lf 17158481 17158481) (.lf 18215355 18616869)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12091302 12091302) (.lf 14620977 14620977)) (.spT (.lf 12082643 12082643) (.lf 14612747 14612747))) (.spC (.spT (.lf 17150652 17150652) (.lf 18197601 18607958)) (.spT (.lf 17142851 17142851) (.lf 18197601 18599064)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23484993 23484993) (.lf 28543063 28543063)) (.spT (.lf 23471472 23471472) (.lf 28531251 28531251))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12074009 12074009) (.lf 14604543 14604543)) (.spT (.lf 12065399 12065399) (.lf 14596365 14596365))) (.spC (.spT (.lf 17135077 17135077) (.lf 18188751 18594586)) (.spT (.lf 17127330 17127330) (.lf 18179865 18585701)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12056813 12056813) (.lf 14588212 14588212)) (.spT (.lf 12048252 12048252) (.lf 14580084 14580084))) (.spC (.spT (.lf 17119610 17119610) (.lf 18171005 18576781)) (.spT (.lf 17111917 17111917) (.lf 18162129 18567905)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23458075 23458075) (.lf 28519574 28519574)) (.spT (.lf 23444799 23444799) (.lf 28508031 28508031))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12039714 12039714) (.lf 14571982 14571982)) (.spT (.lf 12031200 12031200) (.lf 14563906 14563906))) (.spC (.spT (.lf 17104251 17104251) (.lf 18162142 18568035)) (.spT (.lf 17096612 17096612) (.lf 18153273 18559167)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12022710 12022710) (.lf 14555854 14555854)) (.spT (.lf 12014243 12014243) (.lf 14547828 14547828))) (.spC (.spT (.lf 17088999 17088999) (.lf 18144414 18550248)) (.spT (.lf 17081412 17081412) (.lf 18135554 18541388)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_128_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23431646 23431646) (.lf 28496620 28496620)) (.spT (.lf 23418613 23418613) (.lf 28485341 28485341))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_128 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12143769 12143769) (.lf 14670902 14670902)) (.spT (.lf 12134963 12134963) (.lf 14662516 14662516))) (.spC (.spT (.lf 17198036 17198036) (.lf 18242836 18653217)) (.spT (.lf 17190069 17190069) (.lf 18242836 18653217)))) (.spT (.spC (.spT (.lf 12126181 12126181) (.lf 14654156 14654156)) (.spT (.lf 12117424 12117424) (.lf 14645822 14645822))) (.spC (.spT (.lf 17182131 17182131) (.lf 18233174 18643465)) (.spT (.lf 17174220 17174220) (.lf 18224262 18634553))))) (.spC (.spT (.lf 23512407 23512407) (.lf 28567093 28567093)) (.spT (.lf 23498637 23498637) (.lf 28555010 28555010)))) (.spT (.spC (.spT (.spC (.spT (.lf 12108692 12108692) (.lf 14637514 14637514)) (.spT (.lf 12099985 12099985) (.lf 14629233 14629233))) (.spC (.spT (.lf 17166337 17166337) (.lf 18215355 18625772)) (.spT (.lf 17158481 17158481) (.lf 18215355 18616869)))) (.spT (.spC (.spT (.lf 12091302 12091302) (.lf 14620977 14620977)) (.spT (.lf 12082643 12082643) (.lf 14612747 14612747))) (.spC (.spT (.lf 17150652 17150652) (.lf 18197601 18607958)) (.spT (.lf 17142851 17142851) (.lf 18197601 18599064))))) (.spC (.spT (.lf 23484993 23484993) (.lf 28543063 28543063)) (.spT (.lf 23471472 23471472) (.lf 28531251 28531251))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12074009 12074009) (.lf 14604543 14604543)) (.spT (.lf 12065399 12065399) (.lf 14596365 14596365))) (.spC (.spT (.lf 17135077 17135077) (.lf 18188751 18594586)) (.spT (.lf 17127330 17127330) (.lf 18179865 18585701)))) (.spT (.spC (.spT (.lf 12056813 12056813) (.lf 14588212 14588212)) (.spT (.lf 12048252 12048252) (.lf 14580084 14580084))) (.spC (.spT (.lf 17119610 17119610) (.lf 18171005 18576781)) (.spT (.lf 17111917 17111917) (.lf 18162129 18567905))))) (.spC (.spT (.lf 23458075 23458075) (.lf 28519574 28519574)) (.spT (.lf 23444799 23444799) (.lf 28508031 28508031)))) (.spT (.spC (.spT (.spC (.spT (.lf 12039714 12039714) (.lf 14571982 14571982)) (.spT (.lf 12031200 12031200) (.lf 14563906 14563906))) (.spC (.spT (.lf 17104251 17104251) (.lf 18162142 18568035)) (.spT (.lf 17096612 17096612) (.lf 18153273 18559167)))) (.spT (.spC (.spT (.lf 12022710 12022710) (.lf 14555854 14555854)) (.spT (.lf 12014243 12014243) (.lf 14547828 14547828))) (.spC (.spT (.lf 17088999 17088999) (.lf 18144414 18550248)) (.spT (.lf 17081412 17081412) (.lf 18135554 18541388))))) (.spC (.spT (.lf 23431646 23431646) (.lf 28496620 28496620)) (.spT (.lf 23418613 23418613) (.lf 28485341 28485341)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B0c_sub_128_p0 c4_B0c_sub_128_p1) c4_B0c_sub_128_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B0c_sub_128_p3 c4_B0c_sub_128_p4) c4_B0c_sub_128_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B0c_sub_128_p6 c4_B0c_sub_128_p7) c4_B0c_sub_128_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩) (by decide +kernel) c4_B0c_sub_128_p9 c4_B0c_sub_128_p10) c4_B0c_sub_128_p11)))

private theorem c4_B0c_sub_129_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38853858 38853858) (.lf 48786938 48786938)) (.spT (.lf 38772490 38772490) (.lf 48703390 48703390))) (.spC (.spT (.lf 38692858 38692858) (.lf 48621823 48621823)) (.spT (.lf 38614925 38614925) (.lf 48542193 48542193)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38538654 38538654) (.lf 48464459 48464459)) (.spT (.lf 38464009 38464009) (.lf 48388581 48388581))) (.spC (.spT (.lf 38390958 38390958) (.lf 48314520 48314520)) (.spT (.lf 38319465 38319465) (.lf 48242238 48242238)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38249499 38249499) (.lf 48171697 48171697)) (.spT (.lf 38181029 38181029) (.lf 48102863 48102863))) (.spC (.spT (.lf 38114023 38114023) (.lf 48035700 48035700)) (.spT (.lf 38048452 38048452) (.lf 47970174 47970174)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37984286 37984286) (.lf 47906253 47906253)) (.spT (.lf 37921499 37921499) (.lf 47843905 47843905))) (.spC (.spT (.lf 37860063 37860063) (.lf 47783098 47783098)) (.spT (.lf 37799951 37799951) (.lf 47723803 47723803)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37741137 37741137) (.lf 47665991 47665991)) (.spT (.lf 37683596 37683596) (.lf 47609632 47609632))) (.spC (.spT (.lf 37627305 37627305) (.lf 47554699 47554699)) (.spT (.lf 37572238 37572238) (.lf 47501164 47501164)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37518373 37518373) (.lf 47449003 47449003)) (.spT (.lf 37465688 37465688) (.lf 47398189 47398189))) (.spC (.spT (.lf 37414161 37414161) (.lf 47348697 47348697)) (.spT (.lf 37363769 37363769) (.lf 47300502 47300502)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36778084 37823070) (.lf 47253583 47253583)) (.spT (.lf 36742203 37767026) (.lf 47207914 47207914))) (.spC (.spT (.lf 36706348 37731350) (.lf 47163475 47163475)) (.spT (.lf 36629955 37655115) (.lf 47120243 47120243)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩ ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 36576359 37601786) (.lf 47078196 47078196)) (.spT (.spC (.lf 36598985 37604238) (.lf 36598985 37604238)) (.lf 47037315 47037315))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_129_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 36482369 37487780) (.lf 46997579 46997579)) (.spT (.lf 36446759 37452328) (.lf 46958968 46958968))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_129 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38853858 38853858) (.lf 48786938 48786938)) (.spT (.lf 38772490 38772490) (.lf 48703390 48703390))) (.spC (.spT (.lf 38692858 38692858) (.lf 48621823 48621823)) (.spT (.lf 38614925 38614925) (.lf 48542193 48542193)))) (.spC (.spC (.spT (.lf 38538654 38538654) (.lf 48464459 48464459)) (.spT (.lf 38464009 38464009) (.lf 48388581 48388581))) (.spC (.spT (.lf 38390958 38390958) (.lf 48314520 48314520)) (.spT (.lf 38319465 38319465) (.lf 48242238 48242238))))) (.spC (.spC (.spC (.spT (.lf 38249499 38249499) (.lf 48171697 48171697)) (.spT (.lf 38181029 38181029) (.lf 48102863 48102863))) (.spC (.spT (.lf 38114023 38114023) (.lf 48035700 48035700)) (.spT (.lf 38048452 38048452) (.lf 47970174 47970174)))) (.spC (.spC (.spT (.lf 37984286 37984286) (.lf 47906253 47906253)) (.spT (.lf 37921499 37921499) (.lf 47843905 47843905))) (.spC (.spT (.lf 37860063 37860063) (.lf 47783098 47783098)) (.spT (.lf 37799951 37799951) (.lf 47723803 47723803)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37741137 37741137) (.lf 47665991 47665991)) (.spT (.lf 37683596 37683596) (.lf 47609632 47609632))) (.spC (.spT (.lf 37627305 37627305) (.lf 47554699 47554699)) (.spT (.lf 37572238 37572238) (.lf 47501164 47501164)))) (.spC (.spC (.spT (.lf 37518373 37518373) (.lf 47449003 47449003)) (.spT (.lf 37465688 37465688) (.lf 47398189 47398189))) (.spC (.spT (.lf 37414161 37414161) (.lf 47348697 47348697)) (.spT (.lf 37363769 37363769) (.lf 47300502 47300502))))) (.spC (.spC (.spC (.spT (.lf 36778084 37823070) (.lf 47253583 47253583)) (.spT (.lf 36742203 37767026) (.lf 47207914 47207914))) (.spC (.spT (.lf 36706348 37731350) (.lf 47163475 47163475)) (.spT (.lf 36629955 37655115) (.lf 47120243 47120243)))) (.spC (.spC (.spT (.lf 36576359 37601786) (.lf 47078196 47078196)) (.spT (.spC (.lf 36598985 37604238) (.lf 36598985 37604238)) (.lf 47037315 47037315))) (.spC (.spT (.lf 36482369 37487780) (.lf 46997579 46997579)) (.spT (.lf 36446759 37452328) (.lf 46958968 46958968))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217879421426459831731952287744, 0, true⟩) (by decide +kernel) c4_B0c_sub_129_p0 c4_B0c_sub_129_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩) (by decide +kernel) c4_B0c_sub_129_p2 c4_B0c_sub_129_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩) (by decide +kernel) c4_B0c_sub_129_p4 c4_B0c_sub_129_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219736331485387902144300974080, 0, true⟩) (by decide +kernel) c4_B0c_sub_129_p6 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219891073990298574678663364608, 0, true⟩) (by decide +kernel) c4_B0c_sub_129_p7 c4_B0c_sub_129_p8))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12288132 12288132) (.lf 14808746 14808746)) (.spT (.lf 12278915 12278915) (.lf 14799924 14799924))) (.spC (.lf 18354901 18778820) (.spT (.lf 17320934 17320934) (.lf 18363863 18787782)))) (.spT (.spC (.spT (.lf 12269724 12269724) (.lf 14791131 14791131)) (.spT (.lf 12260559 12260559) (.lf 14782366 14782366))) (.spC (.lf 18336976 18753083) (.spT (.lf 17304172 17304172) (.lf 18345930 18762037))))) (.spC (.spT (.lf 23627171 23627171) (.lf 28668794 28668794)) (.spT (.lf 23612369 23612369) (.lf 28655583 28655583)))) (.spT (.spC (.spT (.spC (.spT (.lf 12251421 12251421) (.lf 14773628 14773628)) (.spT (.lf 12242308 12242308) (.lf 14764918 14764918))) (.spC (.lf 18319078 18740570) (.spT (.lf 17287528 17287528) (.lf 18328022 18749514)))) (.spT (.spC (.spT (.lf 12233222 12233222) (.lf 14756236 14756236)) (.spT (.lf 12224162 12224162) (.lf 14747581 14747581))) (.spC (.spT (.lf 17279249 17279249) (.lf 18319043 18740474)) (.spT (.lf 17270999 17270999) (.lf 18310106 18731538))))) (.spC (.spT (.lf 23597699 23597699) (.lf 28642516 28642516)) (.spT (.lf 23583161 23583161) (.lf 28629593 28629593))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12215127 12215127) (.lf 14738953 14738953)) (.spT (.lf 12206118 12206118) (.lf 14730352 14730352))) (.spC (.lf 18274375 18695901) (.spT (.lf 17254586 17254586) (.lf 18292221 18713747)))) (.spT (.spC (.spT (.lf 12197135 12197135) (.lf 14721779 14721779)) (.spT (.lf 12188177 12188177) (.lf 14713233 14713233))) (.spC (.lf 18256494 18677960) (.spT (.lf 17238288 17238288) (.lf 18274323 18695788))))) (.spC (.spT (.lf 23568753 23568753) (.lf 28616812 28616812)) (.spT (.lf 23554475 23554475) (.lf 28604173 28604173)))) (.spT (.spC (.spT (.spC (.spT (.lf 12179245 12179245) (.lf 14704713 14704713)) (.spT (.lf 12170338 12170338) (.lf 14696220 14696220))) (.spC (.spT (.lf 17230181 17230181) (.lf 18286627 18696892)) (.spT (.lf 17222102 17222102) (.lf 18268751 18679016)))) (.spT (.spC (.spT (.lf 12161457 12161457) (.lf 14687754 14687754)) (.spT (.lf 12152600 12152600) (.lf 14679315 14679315))) (.spC (.spT (.lf 17214052 17214052) (.lf 18268821 18679026)) (.spT (.lf 17206030 17206030) (.lf 18250963 18661168))))) (.spC (.spT (.lf 23540325 23540325) (.lf 28591674 28591674)) (.spT (.lf 23526302 23526302) (.lf 28579314 28579314)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12143769 12143769) (.lf 14670902 14670902)) (.spT (.lf 12134963 12134963) (.lf 14662516 14662516))) (.spC (.spT (.lf 17198036 17198036) (.lf 18242836 18653217)) (.spT (.lf 17190069 17190069) (.lf 18242836 18653217)))) (.spT (.spC (.spT (.lf 12126181 12126181) (.lf 14654156 14654156)) (.spT (.lf 12117424 12117424) (.lf 14645822 14645822))) (.spC (.spT (.lf 17182131 17182131) (.lf 18233174 18643465)) (.spT (.lf 17174220 17174220) (.lf 18224262 18634553))))) (.spC (.spT (.lf 23512407 23512407) (.lf 28567093 28567093)) (.spT (.lf 23498637 23498637) (.lf 28555010 28555010)))) (.spT (.spC (.spT (.spC (.spT (.lf 12108692 12108692) (.lf 14637514 14637514)) (.spT (.lf 12099985 12099985) (.lf 14629233 14629233))) (.spC (.spT (.lf 17166337 17166337) (.lf 18215355 18625772)) (.spT (.lf 17158481 17158481) (.lf 18215355 18616869)))) (.spT (.spC (.spT (.lf 12091302 12091302) (.lf 14620977 14620977)) (.spT (.lf 12082643 12082643) (.lf 14612747 14612747))) (.spC (.spT (.lf 17150652 17150652) (.lf 18197601 18607958)) (.spT (.lf 17142851 17142851) (.lf 18197601 18599064))))) (.spC (.spT (.lf 23484993 23484993) (.lf 28543063 28543063)) (.spT (.lf 23471472 23471472) (.lf 28531251 28531251))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12074009 12074009) (.lf 14604543 14604543)) (.spT (.lf 12065399 12065399) (.lf 14596365 14596365))) (.spC (.spT (.lf 17135077 17135077) (.lf 18188751 18594586)) (.spT (.lf 17127330 17127330) (.lf 18179865 18585701)))) (.spT (.spC (.spT (.lf 12056813 12056813) (.lf 14588212 14588212)) (.spT (.lf 12048252 12048252) (.lf 14580084 14580084))) (.spC (.spT (.lf 17119610 17119610) (.lf 18171005 18576781)) (.spT (.lf 17111917 17111917) (.lf 18162129 18567905))))) (.spC (.spT (.lf 23458075 23458075) (.lf 28519574 28519574)) (.spT (.lf 23444799 23444799) (.lf 28508031 28508031)))) (.spT (.spC (.spT (.spC (.spT (.lf 12039714 12039714) (.lf 14571982 14571982)) (.spT (.lf 12031200 12031200) (.lf 14563906 14563906))) (.spC (.spT (.lf 17104251 17104251) (.lf 18162142 18568035)) (.spT (.lf 17096612 17096612) (.lf 18153273 18559167)))) (.spT (.spC (.spT (.lf 12022710 12022710) (.lf 14555854 14555854)) (.spT (.lf 12014243 12014243) (.lf 14547828 14547828))) (.spC (.spT (.lf 17088999 17088999) (.lf 18144414 18550248)) (.spT (.lf 17081412 17081412) (.lf 18135554 18541388))))) (.spC (.spT (.lf 23431646 23431646) (.lf 28496620 28496620)) (.spT (.lf 23418613 23418613) (.lf 28485341 28485341)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38853858 38853858) (.lf 48786938 48786938)) (.spT (.lf 38772490 38772490) (.lf 48703390 48703390))) (.spC (.spT (.lf 38692858 38692858) (.lf 48621823 48621823)) (.spT (.lf 38614925 38614925) (.lf 48542193 48542193)))) (.spC (.spC (.spT (.lf 38538654 38538654) (.lf 48464459 48464459)) (.spT (.lf 38464009 38464009) (.lf 48388581 48388581))) (.spC (.spT (.lf 38390958 38390958) (.lf 48314520 48314520)) (.spT (.lf 38319465 38319465) (.lf 48242238 48242238))))) (.spC (.spC (.spC (.spT (.lf 38249499 38249499) (.lf 48171697 48171697)) (.spT (.lf 38181029 38181029) (.lf 48102863 48102863))) (.spC (.spT (.lf 38114023 38114023) (.lf 48035700 48035700)) (.spT (.lf 38048452 38048452) (.lf 47970174 47970174)))) (.spC (.spC (.spT (.lf 37984286 37984286) (.lf 47906253 47906253)) (.spT (.lf 37921499 37921499) (.lf 47843905 47843905))) (.spC (.spT (.lf 37860063 37860063) (.lf 47783098 47783098)) (.spT (.lf 37799951 37799951) (.lf 47723803 47723803)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37741137 37741137) (.lf 47665991 47665991)) (.spT (.lf 37683596 37683596) (.lf 47609632 47609632))) (.spC (.spT (.lf 37627305 37627305) (.lf 47554699 47554699)) (.spT (.lf 37572238 37572238) (.lf 47501164 47501164)))) (.spC (.spC (.spT (.lf 37518373 37518373) (.lf 47449003 47449003)) (.spT (.lf 37465688 37465688) (.lf 47398189 47398189))) (.spC (.spT (.lf 37414161 37414161) (.lf 47348697 47348697)) (.spT (.lf 37363769 37363769) (.lf 47300502 47300502))))) (.spC (.spC (.spC (.spT (.lf 36778084 37823070) (.lf 47253583 47253583)) (.spT (.lf 36742203 37767026) (.lf 47207914 47207914))) (.spC (.spT (.lf 36706348 37731350) (.lf 47163475 47163475)) (.spT (.lf 36629955 37655115) (.lf 47120243 47120243)))) (.spC (.spC (.spT (.lf 36576359 37601786) (.lf 47078196 47078196)) (.spT (.spC (.lf 36598985 37604238) (.lf 36598985 37604238)) (.lf 47037315 47037315))) (.spC (.spT (.lf 36482369 37487780) (.lf 46997579 46997579)) (.spT (.lf 36446759 37452328) (.lf 46958968 46958968))))))) = true) :=
  ⟨c4_B0c_sub_127, c4_B0c_sub_128, c4_B0c_sub_129⟩
