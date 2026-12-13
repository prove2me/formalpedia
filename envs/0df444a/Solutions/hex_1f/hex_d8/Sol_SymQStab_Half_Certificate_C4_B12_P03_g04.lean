-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:46:55.224609+00:00
-- url     : https://prove2.me/submissions/33caecba-caf7-4788-9584-ca355d8198db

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_105_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39193095 41651218) (.lf 44297714 47101913)) (.spT (.lf 39212241 41561994) (.lf 44319355 47015352))) (.spC (.spT (.lf 39212232 41475445) (.lf 44319344 46928801)) (.spT (.lf 39231388 41407828) (.lf 44340995 46863849)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_105_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39231407 41321095) (.lf 44341016 46777118)) (.spT (.lf 39250572 41340091) (.lf 44362677 46712134))) (.spC (.spT (.lf 39250535 41253492) (.lf 44362635 46625530)) (.spT (.lf 39288903 41183193) (.lf 44406000 46560482)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_105_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39288940 41095949) (.lf 44406043 46473243)) (.spT (.lf 39283901 41025649) (.lf 44449408 46408195))) (.spC (.spT (.lf 39327336 40960502) (.lf 44449440 46343052)) (.spT (.lf 39346549 40892730) (.lf 44471154 46277908)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_105_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39365751 40824947) (.lf 44492858 46212754)) (.spT (.lf 39360702 40798003) (.lf 44536308 46147579))) (.spC (.spT (.lf 39404195 40776236) (.lf 44536308 46082319)) (.spT (.lf 39423454 40708340) (.lf 44558076 46017017)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_105_p4 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39461879 40637019) (.lf 44601506 45950870)) (.spT (.lf 39481148 40569090) (.lf 44623284 45885536))) (.spC (.spT (.lf 39500416 40501129) (.lf 44645062 45820169)) (.spT (.lf 39451727 40452312) (.lf 44688682 45776549)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_105_p5 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39471057 40384145) (.lf 44710577 45710991)) (.spT (.lf 39534014 40337882) (.lf 44732409 45667329))) (.spC (.spT (.lf 39616367 40354591) (.lf 44776114 45601792)) (.spT (.lf 39655073 40305716) (.lf 44819862 45558044)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_105_p6 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39674163 40237885) (.lf 44841438 45492741)) (.spT (.lf 39712907 40188963) (.lf 44885228 45448951))) (.spC (.spT (.lf 39732317 40120621) (.lf 44907166 45383180)) (.spT (.lf 39771137 40071603) (.lf 44951042 45339304)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_105_p7 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39809995 40022516) (.lf 44994961 45295363)) (.spT (.lf 39804908 40017386) (.lf 45038923 45251401))) (.spC (.spT (.lf 39843799 39968267) (.lf 45082928 45207396)) (.spT (.lf 39926797 39963170) (.lf 45126976 45163348)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_105 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39193095 41651218) (.lf 44297714 47101913)) (.spT (.lf 39212241 41561994) (.lf 44319355 47015352))) (.spC (.spT (.lf 39212232 41475445) (.lf 44319344 46928801)) (.spT (.lf 39231388 41407828) (.lf 44340995 46863849)))) (.spC (.spC (.spT (.lf 39231407 41321095) (.lf 44341016 46777118)) (.spT (.lf 39250572 41340091) (.lf 44362677 46712134))) (.spC (.spT (.lf 39250535 41253492) (.lf 44362635 46625530)) (.spT (.lf 39288903 41183193) (.lf 44406000 46560482))))) (.spC (.spC (.spC (.spT (.lf 39288940 41095949) (.lf 44406043 46473243)) (.spT (.lf 39283901 41025649) (.lf 44449408 46408195))) (.spC (.spT (.lf 39327336 40960502) (.lf 44449440 46343052)) (.spT (.lf 39346549 40892730) (.lf 44471154 46277908)))) (.spC (.spC (.spT (.lf 39365751 40824947) (.lf 44492858 46212754)) (.spT (.lf 39360702 40798003) (.lf 44536308 46147579))) (.spC (.spT (.lf 39404195 40776236) (.lf 44536308 46082319)) (.spT (.lf 39423454 40708340) (.lf 44558076 46017017)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39461879 40637019) (.lf 44601506 45950870)) (.spT (.lf 39481148 40569090) (.lf 44623284 45885536))) (.spC (.spT (.lf 39500416 40501129) (.lf 44645062 45820169)) (.spT (.lf 39451727 40452312) (.lf 44688682 45776549)))) (.spC (.spC (.spT (.lf 39471057 40384145) (.lf 44710577 45710991)) (.spT (.lf 39534014 40337882) (.lf 44732409 45667329))) (.spC (.spT (.lf 39616367 40354591) (.lf 44776114 45601792)) (.spT (.lf 39655073 40305716) (.lf 44819862 45558044))))) (.spC (.spC (.spC (.spT (.lf 39674163 40237885) (.lf 44841438 45492741)) (.spT (.lf 39712907 40188963) (.lf 44885228 45448951))) (.spC (.spT (.lf 39732317 40120621) (.lf 44907166 45383180)) (.spT (.lf 39771137 40071603) (.lf 44951042 45339304)))) (.spC (.spC (.spT (.lf 39809995 40022516) (.lf 44994961 45295363)) (.spT (.lf 39804908 40017386) (.lf 45038923 45251401))) (.spC (.spT (.lf 39843799 39968267) (.lf 45082928 45207396)) (.spT (.lf 39926797 39963170) (.lf 45126976 45163348))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩) (by decide +kernel) c4_B12_sub_105_p0 c4_B12_sub_105_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244185647261274162573558677504, 0, true⟩) (by decide +kernel) c4_B12_sub_105_p2 c4_B12_sub_105_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423245423587300559542848457801728, 0, true⟩) (by decide +kernel) c4_B12_sub_105_p4 c4_B12_sub_105_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246661527339844923123356925952, 0, true⟩) (by decide +kernel) c4_B12_sub_105_p6 c4_B12_sub_105_p7)))

private theorem c4_B12_sub_106_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65169467 73758728) (.lf 75490424 85554107)) (.spT (.lf 65137646 73432671) (.lf 75453563 85074920))) (.spC (.spT (.lf 65042431 73045516) (.lf 75343269 84670747)) (.spT (.lf 64978913 72762415) (.lf 75269692 84229283)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_106_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64915457 72333870) (.lf 75196186 83789539)) (.spT (.lf 64915457 71966342) (.lf 75196186 83422011))) (.spC (.spT (.lf 64852249 71611115) (.lf 75122967 83055630)) (.spT (.lf 64820583 71249892) (.lf 75086286 82688818)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_106_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64789102 71184374) (.lf 75049819 82324582)) (.spT (.lf 64789102 70817920) (.lf 75049819 81958128))) (.spC (.spT (.lf 64789102 70524757) (.lf 75049819 81664964)) (.spT (.lf 64757467 70163742) (.lf 75013174 81298510)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_106_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64757467 69833933) (.lf 75013174 80968701)) (.spT (.lf 64789102 69498685) (.lf 75049819 80638893))) (.spC (.spT (.lf 64789102 69498685) (.lf 75049819 80345729)) (.spT (.lf 64820737 69236871) (.lf 75086465 80089211)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_106_p4 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64849784 68948153) (.lf 75120111 79805356)) (.spT (.lf 64881449 68649413) (.lf 75156791 79511918))) (.spC (.spT (.lf 64913175 68386985) (.lf 75193543 79254802)) (.spT (.lf 64976567 68156078) (.lf 75266974 79034508)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_106_p5 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 64976629 67861481) (.lf 75267046 78739921)) (.spT (.lf 65071903 67919248) (.lf 75377408 78519196))) (.spC (.spT (.lf 65103661 67693135) (.lf 75414195 78298256)) (.spT (.lf 65230941 67451246) (.lf 75561633 78077100)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_106_p6 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65262638 67223261) (.lf 75598350 77854279)) (.spT (.lf 65358285 66986093) (.lf 75709144 77632691))) (.spC (.spT (.lf 65422236 66753582) (.lf 75783224 77410598)) (.spT (.lf 65550139 66732892) (.lf 75931382 77262439)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_106_p7 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spT (.lf 65762163 66537805) (.lf 76005028 77077565)) (.spT (.lf 65741993 66368607) (.lf 76153621 76928973))) (.spC (.spT (.lf 65870521 66236372) (.lf 76302504 76742869)) (.spT (.lf 65999300 66141317) (.lf 76451678 76593695)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_106 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65169467 73758728) (.lf 75490424 85554107)) (.spT (.lf 65137646 73432671) (.lf 75453563 85074920))) (.spC (.spT (.lf 65042431 73045516) (.lf 75343269 84670747)) (.spT (.lf 64978913 72762415) (.lf 75269692 84229283)))) (.spC (.spC (.spT (.lf 64915457 72333870) (.lf 75196186 83789539)) (.spT (.lf 64915457 71966342) (.lf 75196186 83422011))) (.spC (.spT (.lf 64852249 71611115) (.lf 75122967 83055630)) (.spT (.lf 64820583 71249892) (.lf 75086286 82688818))))) (.spC (.spC (.spC (.spT (.lf 64789102 71184374) (.lf 75049819 82324582)) (.spT (.lf 64789102 70817920) (.lf 75049819 81958128))) (.spC (.spT (.lf 64789102 70524757) (.lf 75049819 81664964)) (.spT (.lf 64757467 70163742) (.lf 75013174 81298510)))) (.spC (.spC (.spT (.lf 64757467 69833933) (.lf 75013174 80968701)) (.spT (.lf 64789102 69498685) (.lf 75049819 80638893))) (.spC (.spT (.lf 64789102 69498685) (.lf 75049819 80345729)) (.spT (.lf 64820737 69236871) (.lf 75086465 80089211)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64849784 68948153) (.lf 75120111 79805356)) (.spT (.lf 64881449 68649413) (.lf 75156791 79511918))) (.spC (.spT (.lf 64913175 68386985) (.lf 75193543 79254802)) (.spT (.lf 64976567 68156078) (.lf 75266974 79034508)))) (.spC (.spC (.spT (.lf 64976629 67861481) (.lf 75267046 78739921)) (.spT (.lf 65071903 67919248) (.lf 75377408 78519196))) (.spC (.spT (.lf 65103661 67693135) (.lf 75414195 78298256)) (.spT (.lf 65230941 67451246) (.lf 75561633 78077100))))) (.spC (.spC (.spC (.spT (.lf 65262638 67223261) (.lf 75598350 77854279)) (.spT (.lf 65358285 66986093) (.lf 75709144 77632691))) (.spC (.spT (.lf 65422236 66753582) (.lf 75783224 77410598)) (.spT (.lf 65550139 66732892) (.lf 75931382 77262439)))) (.spC (.spC (.spT (.lf 65762163 66537805) (.lf 76005028 77077565)) (.spT (.lf 65741993 66368607) (.lf 76153621 76928973))) (.spC (.spT (.lf 65870521 66236372) (.lf 76302504 76742869)) (.spT (.lf 65999300 66141317) (.lf 76451678 76593695))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B12_sub_106_p0 c4_B12_sub_106_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B12_sub_106_p2 c4_B12_sub_106_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B12_sub_106_p4 c4_B12_sub_106_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B12_sub_106_p6 c4_B12_sub_106_p7)))

private theorem c4_B12_sub_107_p0 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116769309 131597010) (.lf 137123593 155165127)) (.spT (.lf 116541689 131108356) (.lf 136856295 153561342))) (.spC (.spT (.lf 116428211 129132646) (.lf 136723037 152097843)) (.spT (.lf 116201256 128244604) (.lf 136456520 150632002)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_107_p1 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116087556 126997626) (.lf 136323002 149363118)) (.spT (.lf 116087556 125732911) (.lf 136323002 148098403))) (.spC (.spT (.lf 116087556 125136173) (.lf 136323002 146969154)) (.spT (.lf 116144239 123993925) (.lf 136389566 145837566)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_107_p2 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116255062 122916675) (.lf 156784349 166645643)) (.spT (.lf 116158410 122217966) (.lf 157014126 165209929))) (.spC (.spT (.lf 116271735 121529873) (.lf 157434602 164296488)) (.spT (.lf 116612708 120932582) (.lf 157628212 163288462)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_107_p3 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 116839584 120088971) (.lf 157934886 162527257)) (.spT (.lf 117451943 119623263) (.lf 158398492 161647353))) (.spC (.spT (.lf 117525838 118887949) (.lf 158862513 160764972)) (.spT (.lf 117928127 118478130) (.lf 159677395 160227398)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_107 :
    evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 116769309 131597010) (.lf 137123593 155165127)) (.spT (.lf 116541689 131108356) (.lf 136856295 153561342))) (.spC (.spT (.lf 116428211 129132646) (.lf 136723037 152097843)) (.spT (.lf 116201256 128244604) (.lf 136456520 150632002)))) (.spC (.spC (.spT (.lf 116087556 126997626) (.lf 136323002 149363118)) (.spT (.lf 116087556 125732911) (.lf 136323002 148098403))) (.spC (.spT (.lf 116087556 125136173) (.lf 136323002 146969154)) (.spT (.lf 116144239 123993925) (.lf 136389566 145837566))))) (.spC (.spC (.spC (.spT (.lf 116255062 122916675) (.lf 156784349 166645643)) (.spT (.lf 116158410 122217966) (.lf 157014126 165209929))) (.spC (.spT (.lf 116271735 121529873) (.lf 157434602 164296488)) (.spT (.lf 116612708 120932582) (.lf 157628212 163288462)))) (.spC (.spC (.spT (.lf 116839584 120088971) (.lf 157934886 162527257)) (.spT (.lf 117451943 119623263) (.lf 158398492 161647353))) (.spC (.spT (.lf 117525838 118887949) (.lf 158862513 160764972)) (.spT (.lf 117928127 118478130) (.lf 159677395 160227398)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B12_sub_107_p0 c4_B12_sub_107_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B12_sub_107_p2 c4_B12_sub_107_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 39193095 41651218) (.lf 44297714 47101913)) (.spT (.lf 39212241 41561994) (.lf 44319355 47015352))) (.spC (.spT (.lf 39212232 41475445) (.lf 44319344 46928801)) (.spT (.lf 39231388 41407828) (.lf 44340995 46863849)))) (.spC (.spC (.spT (.lf 39231407 41321095) (.lf 44341016 46777118)) (.spT (.lf 39250572 41340091) (.lf 44362677 46712134))) (.spC (.spT (.lf 39250535 41253492) (.lf 44362635 46625530)) (.spT (.lf 39288903 41183193) (.lf 44406000 46560482))))) (.spC (.spC (.spC (.spT (.lf 39288940 41095949) (.lf 44406043 46473243)) (.spT (.lf 39283901 41025649) (.lf 44449408 46408195))) (.spC (.spT (.lf 39327336 40960502) (.lf 44449440 46343052)) (.spT (.lf 39346549 40892730) (.lf 44471154 46277908)))) (.spC (.spC (.spT (.lf 39365751 40824947) (.lf 44492858 46212754)) (.spT (.lf 39360702 40798003) (.lf 44536308 46147579))) (.spC (.spT (.lf 39404195 40776236) (.lf 44536308 46082319)) (.spT (.lf 39423454 40708340) (.lf 44558076 46017017)))))) (.spC (.spC (.spC (.spC (.spT (.lf 39461879 40637019) (.lf 44601506 45950870)) (.spT (.lf 39481148 40569090) (.lf 44623284 45885536))) (.spC (.spT (.lf 39500416 40501129) (.lf 44645062 45820169)) (.spT (.lf 39451727 40452312) (.lf 44688682 45776549)))) (.spC (.spC (.spT (.lf 39471057 40384145) (.lf 44710577 45710991)) (.spT (.lf 39534014 40337882) (.lf 44732409 45667329))) (.spC (.spT (.lf 39616367 40354591) (.lf 44776114 45601792)) (.spT (.lf 39655073 40305716) (.lf 44819862 45558044))))) (.spC (.spC (.spC (.spT (.lf 39674163 40237885) (.lf 44841438 45492741)) (.spT (.lf 39712907 40188963) (.lf 44885228 45448951))) (.spC (.spT (.lf 39732317 40120621) (.lf 44907166 45383180)) (.spT (.lf 39771137 40071603) (.lf 44951042 45339304)))) (.spC (.spC (.spT (.lf 39809995 40022516) (.lf 44994961 45295363)) (.spT (.lf 39804908 40017386) (.lf 45038923 45251401))) (.spC (.spT (.lf 39843799 39968267) (.lf 45082928 45207396)) (.spT (.lf 39926797 39963170) (.lf 45126976 45163348))))))) = true) ∧
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 65169467 73758728) (.lf 75490424 85554107)) (.spT (.lf 65137646 73432671) (.lf 75453563 85074920))) (.spC (.spT (.lf 65042431 73045516) (.lf 75343269 84670747)) (.spT (.lf 64978913 72762415) (.lf 75269692 84229283)))) (.spC (.spC (.spT (.lf 64915457 72333870) (.lf 75196186 83789539)) (.spT (.lf 64915457 71966342) (.lf 75196186 83422011))) (.spC (.spT (.lf 64852249 71611115) (.lf 75122967 83055630)) (.spT (.lf 64820583 71249892) (.lf 75086286 82688818))))) (.spC (.spC (.spC (.spT (.lf 64789102 71184374) (.lf 75049819 82324582)) (.spT (.lf 64789102 70817920) (.lf 75049819 81958128))) (.spC (.spT (.lf 64789102 70524757) (.lf 75049819 81664964)) (.spT (.lf 64757467 70163742) (.lf 75013174 81298510)))) (.spC (.spC (.spT (.lf 64757467 69833933) (.lf 75013174 80968701)) (.spT (.lf 64789102 69498685) (.lf 75049819 80638893))) (.spC (.spT (.lf 64789102 69498685) (.lf 75049819 80345729)) (.spT (.lf 64820737 69236871) (.lf 75086465 80089211)))))) (.spC (.spC (.spC (.spC (.spT (.lf 64849784 68948153) (.lf 75120111 79805356)) (.spT (.lf 64881449 68649413) (.lf 75156791 79511918))) (.spC (.spT (.lf 64913175 68386985) (.lf 75193543 79254802)) (.spT (.lf 64976567 68156078) (.lf 75266974 79034508)))) (.spC (.spC (.spT (.lf 64976629 67861481) (.lf 75267046 78739921)) (.spT (.lf 65071903 67919248) (.lf 75377408 78519196))) (.spC (.spT (.lf 65103661 67693135) (.lf 75414195 78298256)) (.spT (.lf 65230941 67451246) (.lf 75561633 78077100))))) (.spC (.spC (.spC (.spT (.lf 65262638 67223261) (.lf 75598350 77854279)) (.spT (.lf 65358285 66986093) (.lf 75709144 77632691))) (.spC (.spT (.lf 65422236 66753582) (.lf 75783224 77410598)) (.spT (.lf 65550139 66732892) (.lf 75931382 77262439)))) (.spC (.spC (.spT (.lf 65762163 66537805) (.lf 76005028 77077565)) (.spT (.lf 65741993 66368607) (.lf 76153621 76928973))) (.spC (.spT (.lf 65870521 66236372) (.lf 76302504 76742869)) (.spT (.lf 65999300 66141317) (.lf 76451678 76593695))))))) = true) ∧
    (evalC4Tree fn4_B12_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 116769309 131597010) (.lf 137123593 155165127)) (.spT (.lf 116541689 131108356) (.lf 136856295 153561342))) (.spC (.spT (.lf 116428211 129132646) (.lf 136723037 152097843)) (.spT (.lf 116201256 128244604) (.lf 136456520 150632002)))) (.spC (.spC (.spT (.lf 116087556 126997626) (.lf 136323002 149363118)) (.spT (.lf 116087556 125732911) (.lf 136323002 148098403))) (.spC (.spT (.lf 116087556 125136173) (.lf 136323002 146969154)) (.spT (.lf 116144239 123993925) (.lf 136389566 145837566))))) (.spC (.spC (.spC (.spT (.lf 116255062 122916675) (.lf 156784349 166645643)) (.spT (.lf 116158410 122217966) (.lf 157014126 165209929))) (.spC (.spT (.lf 116271735 121529873) (.lf 157434602 164296488)) (.spT (.lf 116612708 120932582) (.lf 157628212 163288462)))) (.spC (.spC (.spT (.lf 116839584 120088971) (.lf 157934886 162527257)) (.spT (.lf 117451943 119623263) (.lf 158398492 161647353))) (.spC (.spT (.lf 117525838 118887949) (.lf 158862513 160764972)) (.spT (.lf 117928127 118478130) (.lf 159677395 160227398)))))) = true) :=
  ⟨c4_B12_sub_105, c4_B12_sub_106, c4_B12_sub_107⟩
