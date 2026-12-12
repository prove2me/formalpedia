-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P08_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:12:07.761144+00:00
-- url     : https://prove2.me/submissions/fca04c75-4582-4b6b-918d-ed7d84adb079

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

private theorem c4_B0b_sub_132_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12873346 12873346) (.lf 15359508 15359508)) (.spT (.lf 12862256 12862256) (.lf 15348705 15348705))) (.spC (.spT (.lf 17845670 17845670) (.lf 18940081 19227037)) (.spT (.lf 17835153 17835153) (.lf 18930828 19217784)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12851201 12851201) (.lf 15337937 15337937)) (.spT (.lf 12840179 12840179) (.lf 15327206 15327206))) (.spC (.spT (.lf 17824673 17824673) (.lf 18921589 19208485)) (.spT (.lf 17814232 17814232) (.lf 18912350 19199246)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24056169 24056169) (.lf 29028779 29028779)) (.spT (.lf 24036650 24036650) (.lf 29010412 29010412))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12829192 12829192) (.lf 15316509 15316509)) (.spT (.lf 12818237 12818237) (.lf 15305849 15305849))) (.spC (.spT (.lf 17803827 17803827) (.lf 18903129 19182108)) (.spT (.lf 17793460 17793460) (.lf 18893899 19172878)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12807316 12807316) (.lf 15295223 15295223)) (.spT (.lf 12796429 12796429) (.lf 15284633 15284633))) (.spC (.spT (.lf 17783130 17783130) (.lf 18884669 19163608)) (.spT (.lf 17772837 17772837) (.lf 18875448 19154387)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩ ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24017300 24017300) (.lf 28992229 28992229)) (.spT (.lf 23998118 23998118) (.lf 28974228 28974228))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12785574 12785574) (.lf 15274078 15274078)) (.spT (.lf 12774753 12774753) (.lf 15263557 15263557))) (.spC (.spT (.lf 17762581 17762581) (.lf 18861808 19145273)) (.spT (.lf 17752362 17752362) (.lf 18852616 19136081)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12763964 12763964) (.lf 15253072 15253072)) (.spT (.lf 12753208 12753208) (.lf 15242620 15242620))) (.spC (.spT (.lf 17742179 17742179) (.lf 18838613 19121980)) (.spT (.lf 17732032 17732032) (.lf 18829419 19112786)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩ ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23979101 23979101) (.lf 28956408 28956408)) (.spT (.lf 23960249 23960249) (.lf 28938768 28938768))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12742485 12742485) (.lf 15232203 15232203)) (.spT (.lf 12731794 12731794) (.lf 15221821 15221821))) (.spC (.spT (.lf 17721922 17721922) (.lf 18820234 19099297)) (.spT (.lf 17711847 17711847) (.lf 18811049 19090112)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12721136 12721136) (.lf 15211472 15211472)) (.spT (.lf 12710509 12710509) (.lf 15201158 15201158))) (.spC (.spT (.lf 17701809 17701809) (.lf 18801797 19085174)) (.spT (.lf 17691807 17691807) (.lf 18792625 19076003)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_132_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23941561 23941561) (.lf 28921305 28921305)) (.spT (.lf 23923034 23923034) (.lf 28904019 28904019))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_132 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12873346 12873346) (.lf 15359508 15359508)) (.spT (.lf 12862256 12862256) (.lf 15348705 15348705))) (.spC (.spT (.lf 17845670 17845670) (.lf 18940081 19227037)) (.spT (.lf 17835153 17835153) (.lf 18930828 19217784)))) (.spT (.spC (.spT (.lf 12851201 12851201) (.lf 15337937 15337937)) (.spT (.lf 12840179 12840179) (.lf 15327206 15327206))) (.spC (.spT (.lf 17824673 17824673) (.lf 18921589 19208485)) (.spT (.lf 17814232 17814232) (.lf 18912350 19199246))))) (.spC (.spT (.lf 24056169 24056169) (.lf 29028779 29028779)) (.spT (.lf 24036650 24036650) (.lf 29010412 29010412)))) (.spT (.spC (.spT (.spC (.spT (.lf 12829192 12829192) (.lf 15316509 15316509)) (.spT (.lf 12818237 12818237) (.lf 15305849 15305849))) (.spC (.spT (.lf 17803827 17803827) (.lf 18903129 19182108)) (.spT (.lf 17793460 17793460) (.lf 18893899 19172878)))) (.spT (.spC (.spT (.lf 12807316 12807316) (.lf 15295223 15295223)) (.spT (.lf 12796429 12796429) (.lf 15284633 15284633))) (.spC (.spT (.lf 17783130 17783130) (.lf 18884669 19163608)) (.spT (.lf 17772837 17772837) (.lf 18875448 19154387))))) (.spC (.spT (.lf 24017300 24017300) (.lf 28992229 28992229)) (.spT (.lf 23998118 23998118) (.lf 28974228 28974228))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12785574 12785574) (.lf 15274078 15274078)) (.spT (.lf 12774753 12774753) (.lf 15263557 15263557))) (.spC (.spT (.lf 17762581 17762581) (.lf 18861808 19145273)) (.spT (.lf 17752362 17752362) (.lf 18852616 19136081)))) (.spT (.spC (.spT (.lf 12763964 12763964) (.lf 15253072 15253072)) (.spT (.lf 12753208 12753208) (.lf 15242620 15242620))) (.spC (.spT (.lf 17742179 17742179) (.lf 18838613 19121980)) (.spT (.lf 17732032 17732032) (.lf 18829419 19112786))))) (.spC (.spT (.lf 23979101 23979101) (.lf 28956408 28956408)) (.spT (.lf 23960249 23960249) (.lf 28938768 28938768)))) (.spT (.spC (.spT (.spC (.spT (.lf 12742485 12742485) (.lf 15232203 15232203)) (.spT (.lf 12731794 12731794) (.lf 15221821 15221821))) (.spC (.spT (.lf 17721922 17721922) (.lf 18820234 19099297)) (.spT (.lf 17711847 17711847) (.lf 18811049 19090112)))) (.spT (.spC (.spT (.lf 12721136 12721136) (.lf 15211472 15211472)) (.spT (.lf 12710509 12710509) (.lf 15201158 15201158))) (.spC (.spT (.lf 17701809 17701809) (.lf 18801797 19085174)) (.spT (.lf 17691807 17691807) (.lf 18792625 19076003))))) (.spC (.spT (.lf 23941561 23941561) (.lf 28921305 28921305)) (.spT (.lf 23923034 23923034) (.lf 28904019 28904019)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220819529019762609884837707776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220742157767307273617656512512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220703472141079605484065914880, 0, true⟩) (by decide +kernel) c4_B0b_sub_132_p0 c4_B0b_sub_132_p1) c4_B0b_sub_132_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220780843393534941751247110144, 0, true⟩) (by decide +kernel) c4_B0b_sub_132_p3 c4_B0b_sub_132_p4) c4_B0b_sub_132_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220896900272217946152018903040, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220858214645990278018428305408, 0, true⟩) (by decide +kernel) c4_B0b_sub_132_p6 c4_B0b_sub_132_p7) c4_B0b_sub_132_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220935585898445614285609500672, 0, true⟩) (by decide +kernel) c4_B0b_sub_132_p9 c4_B0b_sub_132_p10) c4_B0b_sub_132_p11)))

private theorem c4_B0b_sub_133_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12699915 12699915) (.lf 15190877 15190877)) (.spT (.lf 12689353 12689353) (.lf 15180630 15180630))) (.spC (.spT (.lf 17681840 17681840) (.lf 18781646 19065102)) (.spT (.lf 17671908 17671908) (.lf 18772485 19055940)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12678822 12678822) (.lf 15170417 15170417)) (.spT (.lf 12668323 12668323) (.lf 15160237 15160237))) (.spC (.spT (.lf 17662012 17662012) (.lf 18767660 19046701)) (.spT (.lf 17652151 17652151) (.lf 18758497 19037537)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23904669 23904669) (.lf 28886908 28886908)) (.spT (.lf 23886462 23886462) (.lf 28869971 28869971))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12657856 12657856) (.lf 15150091 15150091)) (.spT (.lf 12647420 12647420) (.lf 15139977 15139977))) (.spC (.spT (.lf 17642325 17642325) (.lf 18747327 19025792)) (.spT (.lf 17632534 17632534) (.lf 18738173 19016638)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12637015 12637015) (.lf 15129897 15129897)) (.spT (.lf 12626642 12626642) (.lf 15119849 15119849))) (.spC (.spT (.lf 17622778 17622778) (.lf 18729055 18999552)) (.spT (.lf 17613057 17613057) (.lf 18719910 18990407)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23868414 23868414) (.lf 28853206 28853206)) (.spT (.lf 23850523 23850523) (.lf 28836612 28836612))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12616299 12616299) (.lf 15109835 15109835)) (.spT (.lf 12605988 12605988) (.lf 15099852 15099852))) (.spC (.spT (.lf 17603370 17603370) (.lf 18710760 18980793)) (.spT (.lf 17593717 17593717) (.lf 18701629 18971661)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12595707 12595707) (.lf 15089903 15089903)) (.spT (.lf 12585457 12585457) (.lf 15079986 15079986))) (.spC (.spT (.lf 17584099 17584099) (.lf 18692515 18963726)) (.spT (.lf 17574514 17574514) (.lf 18683392 18954604)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23832788 23832788) (.lf 28820187 28820187)) (.spT (.lf 23815207 23815207) (.lf 28803931 28803931))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12575237 12575237) (.lf 15070101 15070101)) (.spT (.lf 12565048 12565048) (.lf 15060248 15060248))) (.spC (.spT (.lf 17564964 17564964) (.lf 18674256 18943132)) (.spT (.lf 17555447 17555447) (.lf 18665142 18934018)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12554889 12554889) (.lf 15050427 15050427)) (.spT (.lf 12544760 12544760) (.lf 15040638 15040638))) (.spC (.spT (.lf 17545965 17545965) (.lf 18653622 18929132)) (.spT (.lf 17536515 17536515) (.lf 18644514 18920024)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_133_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23797780 23797780) (.lf 28787842 28787842)) (.spT (.lf 23780504 23780504) (.lf 28771919 28771919))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_133 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12699915 12699915) (.lf 15190877 15190877)) (.spT (.lf 12689353 12689353) (.lf 15180630 15180630))) (.spC (.spT (.lf 17681840 17681840) (.lf 18781646 19065102)) (.spT (.lf 17671908 17671908) (.lf 18772485 19055940)))) (.spT (.spC (.spT (.lf 12678822 12678822) (.lf 15170417 15170417)) (.spT (.lf 12668323 12668323) (.lf 15160237 15160237))) (.spC (.spT (.lf 17662012 17662012) (.lf 18767660 19046701)) (.spT (.lf 17652151 17652151) (.lf 18758497 19037537))))) (.spC (.spT (.lf 23904669 23904669) (.lf 28886908 28886908)) (.spT (.lf 23886462 23886462) (.lf 28869971 28869971)))) (.spT (.spC (.spT (.spC (.spT (.lf 12657856 12657856) (.lf 15150091 15150091)) (.spT (.lf 12647420 12647420) (.lf 15139977 15139977))) (.spC (.spT (.lf 17642325 17642325) (.lf 18747327 19025792)) (.spT (.lf 17632534 17632534) (.lf 18738173 19016638)))) (.spT (.spC (.spT (.lf 12637015 12637015) (.lf 15129897 15129897)) (.spT (.lf 12626642 12626642) (.lf 15119849 15119849))) (.spC (.spT (.lf 17622778 17622778) (.lf 18729055 18999552)) (.spT (.lf 17613057 17613057) (.lf 18719910 18990407))))) (.spC (.spT (.lf 23868414 23868414) (.lf 28853206 28853206)) (.spT (.lf 23850523 23850523) (.lf 28836612 28836612))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12616299 12616299) (.lf 15109835 15109835)) (.spT (.lf 12605988 12605988) (.lf 15099852 15099852))) (.spC (.spT (.lf 17603370 17603370) (.lf 18710760 18980793)) (.spT (.lf 17593717 17593717) (.lf 18701629 18971661)))) (.spT (.spC (.spT (.lf 12595707 12595707) (.lf 15089903 15089903)) (.spT (.lf 12585457 12585457) (.lf 15079986 15079986))) (.spC (.spT (.lf 17584099 17584099) (.lf 18692515 18963726)) (.spT (.lf 17574514 17574514) (.lf 18683392 18954604))))) (.spC (.spT (.lf 23832788 23832788) (.lf 28820187 28820187)) (.spT (.lf 23815207 23815207) (.lf 28803931 28803931)))) (.spT (.spC (.spT (.spC (.spT (.lf 12575237 12575237) (.lf 15070101 15070101)) (.spT (.lf 12565048 12565048) (.lf 15060248 15060248))) (.spC (.spT (.lf 17564964 17564964) (.lf 18674256 18943132)) (.spT (.lf 17555447 17555447) (.lf 18665142 18934018)))) (.spT (.spC (.spT (.lf 12554889 12554889) (.lf 15050427 15050427)) (.spT (.lf 12544760 12544760) (.lf 15040638 15040638))) (.spC (.spT (.lf 17545965 17545965) (.lf 18653622 18929132)) (.spT (.lf 17536515 17536515) (.lf 18644514 18920024))))) (.spC (.spT (.lf 23797780 23797780) (.lf 28787842 28787842)) (.spT (.lf 23780504 23780504) (.lf 28771919 28771919)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩) (by decide +kernel) c4_B0b_sub_133_p0 c4_B0b_sub_133_p1) c4_B0b_sub_133_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩) (by decide +kernel) c4_B0b_sub_133_p3 c4_B0b_sub_133_p4) c4_B0b_sub_133_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩) (by decide +kernel) c4_B0b_sub_133_p6 c4_B0b_sub_133_p7) c4_B0b_sub_133_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩) (by decide +kernel) c4_B0b_sub_133_p9 c4_B0b_sub_133_p10) c4_B0b_sub_133_p11)))

private theorem c4_B0b_sub_134_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12534661 12534661) (.lf 15030880 15030880)) (.spT (.lf 12524593 12524593) (.lf 15021155 15021155))) (.spC (.spT (.lf 17527099 17527099) (.lf 18636010 18905142)) (.spT (.lf 17517717 17517717) (.lf 18626911 18896042)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12514554 12514554) (.lf 15011460 15011460)) (.spT (.lf 12504544 12504544) (.lf 15001798 15001798))) (.spC (.spT (.lf 17508367 17508367) (.lf 18615387 18884467)) (.spT (.lf 17499051 17499051) (.lf 18606293 18875373)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23763380 23763380) (.lf 28756160 28756160)) (.spT (.lf 23746405 23746405) (.lf 28740565 28740565))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12494564 12494564) (.lf 14992166 14992166)) (.spT (.lf 12484614 12484614) (.lf 14982565 14982565))) (.spC (.spT (.lf 17489767 17489767) (.lf 18597230 18866391)) (.spT (.lf 17480517 17480517) (.lf 18588145 18857306)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12474693 12474693) (.lf 14972996 14972996)) (.spT (.lf 12464801 12464801) (.lf 14963457 14963457))) (.spC (.spT (.lf 17471299 17471299) (.lf 18579060 18848181)) (.spT (.lf 17462113 17462113) (.lf 18569984 18839105)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23729579 23729579) (.lf 28725131 28725131)) (.spT (.lf 23712900 23712900) (.lf 28709858 28709858))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12454938 12454938) (.lf 14953949 14953949)) (.spT (.lf 12445105 12445105) (.lf 14944472 14944472))) (.spC (.spT (.lf 17452960 17452960) (.lf 18560903 18831320)) (.spT (.lf 17443839 17443839) (.lf 18551836 18822252)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12435300 12435300) (.lf 14935025 14935025)) (.spT (.lf 12425523 12425523) (.lf 14925608 14925608))) (.spC (.spT (.lf 17434750 17434750) (.lf 18551765 18818479)) (.spT (.lf 17425693 17425693) (.lf 18542715 18809429)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p8 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23696367 23696367) (.lf 28694745 28694745)) (.spT (.lf 23679980 23679980) (.lf 28679790 28679790))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p9 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12415776 12415776) (.lf 14916222 14916222)) (.spT (.lf 12406057 12406057) (.lf 14906866 14906866))) (.spC (.spT (.lf 17416668 17416668) (.lf 18533715 18800540)) (.spT (.lf 17407675 17407675) (.lf 18524669 18791494)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p10 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12396366 12396366) (.lf 14897540 14897540)) (.spT (.lf 12386704 12386704) (.lf 14888244 14888244))) (.spC (.spT (.lf 17398714 17398714) (.lf 18515580 18778719)) (.spT (.lf 17389784 17389784) (.lf 18506543 18769682)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_134_p11 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23663737 23663737) (.lf 28664992 28664992)) (.spT (.lf 23647636 23647636) (.lf 28650349 28650349))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_134 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12534661 12534661) (.lf 15030880 15030880)) (.spT (.lf 12524593 12524593) (.lf 15021155 15021155))) (.spC (.spT (.lf 17527099 17527099) (.lf 18636010 18905142)) (.spT (.lf 17517717 17517717) (.lf 18626911 18896042)))) (.spT (.spC (.spT (.lf 12514554 12514554) (.lf 15011460 15011460)) (.spT (.lf 12504544 12504544) (.lf 15001798 15001798))) (.spC (.spT (.lf 17508367 17508367) (.lf 18615387 18884467)) (.spT (.lf 17499051 17499051) (.lf 18606293 18875373))))) (.spC (.spT (.lf 23763380 23763380) (.lf 28756160 28756160)) (.spT (.lf 23746405 23746405) (.lf 28740565 28740565)))) (.spT (.spC (.spT (.spC (.spT (.lf 12494564 12494564) (.lf 14992166 14992166)) (.spT (.lf 12484614 12484614) (.lf 14982565 14982565))) (.spC (.spT (.lf 17489767 17489767) (.lf 18597230 18866391)) (.spT (.lf 17480517 17480517) (.lf 18588145 18857306)))) (.spT (.spC (.spT (.lf 12474693 12474693) (.lf 14972996 14972996)) (.spT (.lf 12464801 12464801) (.lf 14963457 14963457))) (.spC (.spT (.lf 17471299 17471299) (.lf 18579060 18848181)) (.spT (.lf 17462113 17462113) (.lf 18569984 18839105))))) (.spC (.spT (.lf 23729579 23729579) (.lf 28725131 28725131)) (.spT (.lf 23712900 23712900) (.lf 28709858 28709858))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12454938 12454938) (.lf 14953949 14953949)) (.spT (.lf 12445105 12445105) (.lf 14944472 14944472))) (.spC (.spT (.lf 17452960 17452960) (.lf 18560903 18831320)) (.spT (.lf 17443839 17443839) (.lf 18551836 18822252)))) (.spT (.spC (.spT (.lf 12435300 12435300) (.lf 14935025 14935025)) (.spT (.lf 12425523 12425523) (.lf 14925608 14925608))) (.spC (.spT (.lf 17434750 17434750) (.lf 18551765 18818479)) (.spT (.lf 17425693 17425693) (.lf 18542715 18809429))))) (.spC (.spT (.lf 23696367 23696367) (.lf 28694745 28694745)) (.spT (.lf 23679980 23679980) (.lf 28679790 28679790)))) (.spT (.spC (.spT (.spC (.spT (.lf 12415776 12415776) (.lf 14916222 14916222)) (.spT (.lf 12406057 12406057) (.lf 14906866 14906866))) (.spC (.spT (.lf 17416668 17416668) (.lf 18533715 18800540)) (.spT (.lf 17407675 17407675) (.lf 18524669 18791494)))) (.spT (.spC (.spT (.lf 12396366 12396366) (.lf 14897540 14897540)) (.spT (.lf 12386704 12386704) (.lf 14888244 14888244))) (.spC (.spT (.lf 17398714 17398714) (.lf 18515580 18778719)) (.spT (.lf 17389784 17389784) (.lf 18506543 18769682))))) (.spC (.spT (.lf 23663737 23663737) (.lf 28664992 28664992)) (.spT (.lf 23647636 23647636) (.lf 28650349 28650349)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩) (by decide +kernel) c4_B0b_sub_134_p0 c4_B0b_sub_134_p1) c4_B0b_sub_134_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩) (by decide +kernel) c4_B0b_sub_134_p3 c4_B0b_sub_134_p4) c4_B0b_sub_134_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩) (by decide +kernel) c4_B0b_sub_134_p6 c4_B0b_sub_134_p7) c4_B0b_sub_134_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩) (by decide +kernel) c4_B0b_sub_134_p9 c4_B0b_sub_134_p10) c4_B0b_sub_134_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12873346 12873346) (.lf 15359508 15359508)) (.spT (.lf 12862256 12862256) (.lf 15348705 15348705))) (.spC (.spT (.lf 17845670 17845670) (.lf 18940081 19227037)) (.spT (.lf 17835153 17835153) (.lf 18930828 19217784)))) (.spT (.spC (.spT (.lf 12851201 12851201) (.lf 15337937 15337937)) (.spT (.lf 12840179 12840179) (.lf 15327206 15327206))) (.spC (.spT (.lf 17824673 17824673) (.lf 18921589 19208485)) (.spT (.lf 17814232 17814232) (.lf 18912350 19199246))))) (.spC (.spT (.lf 24056169 24056169) (.lf 29028779 29028779)) (.spT (.lf 24036650 24036650) (.lf 29010412 29010412)))) (.spT (.spC (.spT (.spC (.spT (.lf 12829192 12829192) (.lf 15316509 15316509)) (.spT (.lf 12818237 12818237) (.lf 15305849 15305849))) (.spC (.spT (.lf 17803827 17803827) (.lf 18903129 19182108)) (.spT (.lf 17793460 17793460) (.lf 18893899 19172878)))) (.spT (.spC (.spT (.lf 12807316 12807316) (.lf 15295223 15295223)) (.spT (.lf 12796429 12796429) (.lf 15284633 15284633))) (.spC (.spT (.lf 17783130 17783130) (.lf 18884669 19163608)) (.spT (.lf 17772837 17772837) (.lf 18875448 19154387))))) (.spC (.spT (.lf 24017300 24017300) (.lf 28992229 28992229)) (.spT (.lf 23998118 23998118) (.lf 28974228 28974228))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12785574 12785574) (.lf 15274078 15274078)) (.spT (.lf 12774753 12774753) (.lf 15263557 15263557))) (.spC (.spT (.lf 17762581 17762581) (.lf 18861808 19145273)) (.spT (.lf 17752362 17752362) (.lf 18852616 19136081)))) (.spT (.spC (.spT (.lf 12763964 12763964) (.lf 15253072 15253072)) (.spT (.lf 12753208 12753208) (.lf 15242620 15242620))) (.spC (.spT (.lf 17742179 17742179) (.lf 18838613 19121980)) (.spT (.lf 17732032 17732032) (.lf 18829419 19112786))))) (.spC (.spT (.lf 23979101 23979101) (.lf 28956408 28956408)) (.spT (.lf 23960249 23960249) (.lf 28938768 28938768)))) (.spT (.spC (.spT (.spC (.spT (.lf 12742485 12742485) (.lf 15232203 15232203)) (.spT (.lf 12731794 12731794) (.lf 15221821 15221821))) (.spC (.spT (.lf 17721922 17721922) (.lf 18820234 19099297)) (.spT (.lf 17711847 17711847) (.lf 18811049 19090112)))) (.spT (.spC (.spT (.lf 12721136 12721136) (.lf 15211472 15211472)) (.spT (.lf 12710509 12710509) (.lf 15201158 15201158))) (.spC (.spT (.lf 17701809 17701809) (.lf 18801797 19085174)) (.spT (.lf 17691807 17691807) (.lf 18792625 19076003))))) (.spC (.spT (.lf 23941561 23941561) (.lf 28921305 28921305)) (.spT (.lf 23923034 23923034) (.lf 28904019 28904019)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12699915 12699915) (.lf 15190877 15190877)) (.spT (.lf 12689353 12689353) (.lf 15180630 15180630))) (.spC (.spT (.lf 17681840 17681840) (.lf 18781646 19065102)) (.spT (.lf 17671908 17671908) (.lf 18772485 19055940)))) (.spT (.spC (.spT (.lf 12678822 12678822) (.lf 15170417 15170417)) (.spT (.lf 12668323 12668323) (.lf 15160237 15160237))) (.spC (.spT (.lf 17662012 17662012) (.lf 18767660 19046701)) (.spT (.lf 17652151 17652151) (.lf 18758497 19037537))))) (.spC (.spT (.lf 23904669 23904669) (.lf 28886908 28886908)) (.spT (.lf 23886462 23886462) (.lf 28869971 28869971)))) (.spT (.spC (.spT (.spC (.spT (.lf 12657856 12657856) (.lf 15150091 15150091)) (.spT (.lf 12647420 12647420) (.lf 15139977 15139977))) (.spC (.spT (.lf 17642325 17642325) (.lf 18747327 19025792)) (.spT (.lf 17632534 17632534) (.lf 18738173 19016638)))) (.spT (.spC (.spT (.lf 12637015 12637015) (.lf 15129897 15129897)) (.spT (.lf 12626642 12626642) (.lf 15119849 15119849))) (.spC (.spT (.lf 17622778 17622778) (.lf 18729055 18999552)) (.spT (.lf 17613057 17613057) (.lf 18719910 18990407))))) (.spC (.spT (.lf 23868414 23868414) (.lf 28853206 28853206)) (.spT (.lf 23850523 23850523) (.lf 28836612 28836612))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12616299 12616299) (.lf 15109835 15109835)) (.spT (.lf 12605988 12605988) (.lf 15099852 15099852))) (.spC (.spT (.lf 17603370 17603370) (.lf 18710760 18980793)) (.spT (.lf 17593717 17593717) (.lf 18701629 18971661)))) (.spT (.spC (.spT (.lf 12595707 12595707) (.lf 15089903 15089903)) (.spT (.lf 12585457 12585457) (.lf 15079986 15079986))) (.spC (.spT (.lf 17584099 17584099) (.lf 18692515 18963726)) (.spT (.lf 17574514 17574514) (.lf 18683392 18954604))))) (.spC (.spT (.lf 23832788 23832788) (.lf 28820187 28820187)) (.spT (.lf 23815207 23815207) (.lf 28803931 28803931)))) (.spT (.spC (.spT (.spC (.spT (.lf 12575237 12575237) (.lf 15070101 15070101)) (.spT (.lf 12565048 12565048) (.lf 15060248 15060248))) (.spC (.spT (.lf 17564964 17564964) (.lf 18674256 18943132)) (.spT (.lf 17555447 17555447) (.lf 18665142 18934018)))) (.spT (.spC (.spT (.lf 12554889 12554889) (.lf 15050427 15050427)) (.spT (.lf 12544760 12544760) (.lf 15040638 15040638))) (.spC (.spT (.lf 17545965 17545965) (.lf 18653622 18929132)) (.spT (.lf 17536515 17536515) (.lf 18644514 18920024))))) (.spC (.spT (.lf 23797780 23797780) (.lf 28787842 28787842)) (.spT (.lf 23780504 23780504) (.lf 28771919 28771919)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12534661 12534661) (.lf 15030880 15030880)) (.spT (.lf 12524593 12524593) (.lf 15021155 15021155))) (.spC (.spT (.lf 17527099 17527099) (.lf 18636010 18905142)) (.spT (.lf 17517717 17517717) (.lf 18626911 18896042)))) (.spT (.spC (.spT (.lf 12514554 12514554) (.lf 15011460 15011460)) (.spT (.lf 12504544 12504544) (.lf 15001798 15001798))) (.spC (.spT (.lf 17508367 17508367) (.lf 18615387 18884467)) (.spT (.lf 17499051 17499051) (.lf 18606293 18875373))))) (.spC (.spT (.lf 23763380 23763380) (.lf 28756160 28756160)) (.spT (.lf 23746405 23746405) (.lf 28740565 28740565)))) (.spT (.spC (.spT (.spC (.spT (.lf 12494564 12494564) (.lf 14992166 14992166)) (.spT (.lf 12484614 12484614) (.lf 14982565 14982565))) (.spC (.spT (.lf 17489767 17489767) (.lf 18597230 18866391)) (.spT (.lf 17480517 17480517) (.lf 18588145 18857306)))) (.spT (.spC (.spT (.lf 12474693 12474693) (.lf 14972996 14972996)) (.spT (.lf 12464801 12464801) (.lf 14963457 14963457))) (.spC (.spT (.lf 17471299 17471299) (.lf 18579060 18848181)) (.spT (.lf 17462113 17462113) (.lf 18569984 18839105))))) (.spC (.spT (.lf 23729579 23729579) (.lf 28725131 28725131)) (.spT (.lf 23712900 23712900) (.lf 28709858 28709858))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12454938 12454938) (.lf 14953949 14953949)) (.spT (.lf 12445105 12445105) (.lf 14944472 14944472))) (.spC (.spT (.lf 17452960 17452960) (.lf 18560903 18831320)) (.spT (.lf 17443839 17443839) (.lf 18551836 18822252)))) (.spT (.spC (.spT (.lf 12435300 12435300) (.lf 14935025 14935025)) (.spT (.lf 12425523 12425523) (.lf 14925608 14925608))) (.spC (.spT (.lf 17434750 17434750) (.lf 18551765 18818479)) (.spT (.lf 17425693 17425693) (.lf 18542715 18809429))))) (.spC (.spT (.lf 23696367 23696367) (.lf 28694745 28694745)) (.spT (.lf 23679980 23679980) (.lf 28679790 28679790)))) (.spT (.spC (.spT (.spC (.spT (.lf 12415776 12415776) (.lf 14916222 14916222)) (.spT (.lf 12406057 12406057) (.lf 14906866 14906866))) (.spC (.spT (.lf 17416668 17416668) (.lf 18533715 18800540)) (.spT (.lf 17407675 17407675) (.lf 18524669 18791494)))) (.spT (.spC (.spT (.lf 12396366 12396366) (.lf 14897540 14897540)) (.spT (.lf 12386704 12386704) (.lf 14888244 14888244))) (.spC (.spT (.lf 17398714 17398714) (.lf 18515580 18778719)) (.spT (.lf 17389784 17389784) (.lf 18506543 18769682))))) (.spC (.spT (.lf 23663737 23663737) (.lf 28664992 28664992)) (.spT (.lf 23647636 23647636) (.lf 28650349 28650349)))))) = true) :=
  ⟨c4_B0b_sub_132, c4_B0b_sub_133, c4_B0b_sub_134⟩
