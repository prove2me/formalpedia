-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P00_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:28:35.304892+00:00
-- url     : https://prove2.me/submissions/125b9f0a-0ea0-47aa-b0df-4b0d3adaf106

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

private theorem c4_B3_sub_15_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14398034 14398034) (.lf 14476931 18710666)) (.spT (.lf 14330491 14330491) (.lf 14420325 18625757))) (.lf 18364936 23761612)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14263791 14263791) (.lf 14370059 18557375)) (.spT (.lf 14197916 14197916) (.lf 14314035 18473340))) (.lf 18266488 23609466)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p2 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14132851 14132851) (.lf 14265078 18407689)) (.spT (.lf 14068583 14068583) (.lf 14209355 18331070))) (.lf 18168458 23475776)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p3 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14005096 14005096) (.lf 14166304 18266350)) (.spT (.lf 13942375 13942375) (.lf 14104292 18190558))) (.lf 18062313 23334249)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p4 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13880408 13880408) (.lf 14056667 18115917)) (.spT (.lf 13819180 13819180) (.lf 14001812 18054205))) (.lf 17974981 23193597)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p5 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13758679 13758679) (.lf 13958934 17984976)) (.spT (.lf 13698891 13698891) (.lf 13904672 17910366))) (.lf 17869966 23053578)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p6 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13639804 13639804) (.lf 13850343 17845060)) (.spT (.lf 13581405 13581405) (.lf 13809845 17777563))) (.lf 17782795 22931401)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p7 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13523684 13523684) (.lf 13753684 17708154)) (.spT (.lf 13466627 13466627) (.lf 13713586 17641323))) (.lf 17696134 22810076)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p8 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13410224 13410224) (.lf 13660297 17582903)) (.spT (.lf 13354463 13354463) (.lf 13620393 17523048))) (.lf 17610205 22680004)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p9 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13299333 13299333) (.lf 13580490 17459159)) (.spT (.lf 13244825 13244825) (.lf 13527544 17392977))) (.lf 17524385 22551274)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p10 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13190926 13190926) (.lf 13488156 17329280)) (.spT (.lf 13137628 13137628) (.lf 13448640 17276591))) (.lf 17439232 22440692)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p11 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13084919 13084919) (.lf 13390648 17217094)) (.spT (.lf 13032791 13032791) (.lf 13364697 17152216))) (.lf 17354246 22330209)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p12 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12981234 12981234) (.lf 13305444 17099546)) (.spT (.lf 12930238 12930238) (.lf 13266690 17034956))) (.lf 17277305 22202910)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p13 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12879794 12879794) (.lf 13227836 16979802)) (.spT (.lf 12829894 12829894) (.lf 13189233 16928332))) (.lf 17209947 22101873)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p14 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12780529 12780529) (.lf 13144387 16867172)) (.spT (.lf 12731689 12731689) (.lf 13105991 16815976))) (.lf 17118029 21993229)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_15_p15 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12683367 12683367) (.lf 13067644 16756073)) (.spT (.lf 12635555 12635555) (.lf 13029397 16705077))) (.lf 17051292 21884782)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_15 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14398034 14398034) (.lf 14476931 18710666)) (.spT (.lf 14330491 14330491) (.lf 14420325 18625757))) (.lf 18364936 23761612)) (.spT (.spC (.spT (.lf 14263791 14263791) (.lf 14370059 18557375)) (.spT (.lf 14197916 14197916) (.lf 14314035 18473340))) (.lf 18266488 23609466))) (.spC (.spT (.spC (.spT (.lf 14132851 14132851) (.lf 14265078 18407689)) (.spT (.lf 14068583 14068583) (.lf 14209355 18331070))) (.lf 18168458 23475776)) (.spT (.spC (.spT (.lf 14005096 14005096) (.lf 14166304 18266350)) (.spT (.lf 13942375 13942375) (.lf 14104292 18190558))) (.lf 18062313 23334249)))) (.spC (.spC (.spT (.spC (.spT (.lf 13880408 13880408) (.lf 14056667 18115917)) (.spT (.lf 13819180 13819180) (.lf 14001812 18054205))) (.lf 17974981 23193597)) (.spT (.spC (.spT (.lf 13758679 13758679) (.lf 13958934 17984976)) (.spT (.lf 13698891 13698891) (.lf 13904672 17910366))) (.lf 17869966 23053578))) (.spC (.spT (.spC (.spT (.lf 13639804 13639804) (.lf 13850343 17845060)) (.spT (.lf 13581405 13581405) (.lf 13809845 17777563))) (.lf 17782795 22931401)) (.spT (.spC (.spT (.lf 13523684 13523684) (.lf 13753684 17708154)) (.spT (.lf 13466627 13466627) (.lf 13713586 17641323))) (.lf 17696134 22810076))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13410224 13410224) (.lf 13660297 17582903)) (.spT (.lf 13354463 13354463) (.lf 13620393 17523048))) (.lf 17610205 22680004)) (.spT (.spC (.spT (.lf 13299333 13299333) (.lf 13580490 17459159)) (.spT (.lf 13244825 13244825) (.lf 13527544 17392977))) (.lf 17524385 22551274))) (.spC (.spT (.spC (.spT (.lf 13190926 13190926) (.lf 13488156 17329280)) (.spT (.lf 13137628 13137628) (.lf 13448640 17276591))) (.lf 17439232 22440692)) (.spT (.spC (.spT (.lf 13084919 13084919) (.lf 13390648 17217094)) (.spT (.lf 13032791 13032791) (.lf 13364697 17152216))) (.lf 17354246 22330209)))) (.spC (.spC (.spT (.spC (.spT (.lf 12981234 12981234) (.lf 13305444 17099546)) (.spT (.lf 12930238 12930238) (.lf 13266690 17034956))) (.lf 17277305 22202910)) (.spT (.spC (.spT (.lf 12879794 12879794) (.lf 13227836 16979802)) (.spT (.lf 12829894 12829894) (.lf 13189233 16928332))) (.lf 17209947 22101873))) (.spC (.spT (.spC (.spT (.lf 12780529 12780529) (.lf 13144387 16867172)) (.spT (.lf 12731689 12731689) (.lf 13105991 16815976))) (.lf 17118029 21993229)) (.spT (.spC (.spT (.lf 12683367 12683367) (.lf 13067644 16756073)) (.spT (.lf 12635555 12635555) (.lf 13029397 16705077))) (.lf 17051292 21884782)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p0 c4_B3_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p2 c4_B3_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p4 c4_B3_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p6 c4_B3_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p8 c4_B3_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p10 c4_B3_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p12 c4_B3_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B3_sub_15_p14 c4_B3_sub_15_p15))))

private theorem c4_B3_sub_16_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12588245 12588245) (.lf 12990331 16651944)) (.spT (.lf 12541428 12541428) (.lf 12952255 16601176))) (.lf 16975252 21779669)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12495097 12495097) (.lf 12917691 16553572)) (.spT (.lf 12449244 12449244) (.lf 12879957 16490681))) (.lf 16909071 21680398)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p2 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12403863 12403863) (.lf 12845162 16445296)) (.spT (.lf 12358945 12358945) (.lf 12794789 16394923))) (.lf 16843149 21589787)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p3 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12314485 12314485) (.lf 12763851 16340695)) (.spT (.lf 12270474 12270474) (.lf 12726603 16297238))) (.lf 16777483 21499497)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p4 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12226906 12226906) (.lf 12701719 16244136)) (.spT (.lf 12183775 12183775) (.lf 12658431 16194665))) (.lf 16712069 21401376)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p5 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12141073 12141073) (.lf 12627560 16146317)) (.spT (.lf 12098795 12098795) (.lf 12590601 16097039))) (.lf 16646915 21303645)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p6 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12056935 12056935) (.lf 12558151 16052879)) (.spT (.lf 12015485 12015485) (.lf 12521431 16003920))) (.lf 16582014 21222519)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p7 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11974441 11974441) (.lf 12489028 15960153)) (.spT (.lf 11933796 11933796) (.lf 12452546 15911510))) (.lf 16517367 21125548)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p8 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11893544 11893544) (.lf 12429432 15869076)) (.spT (.lf 11853680 11853680) (.lf 12393089 15820618))) (.lf 16454570 21039061)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p9 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11814198 11814198) (.lf 12356852 15783907)) (.spT (.lf 11775093 11775093) (.lf 12332694 15735591))) (.lf 16406457 20950854)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p10 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11736359 11736359) (.lf 12292803 15692168)) (.spT (.lf 11697991 11697991) (.lf 12262879 15650274))) (.lf 16342525 20871025)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p11 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11659985 11659985) (.lf 12232955 15606884)) (.spT (.lf 11622334 11622334) (.lf 12203147 15565153))) (.lf 16278812 20791383)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p12 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11585034 11585034) (.lf 12173187 15524645)) (.spT (.lf 11548080 11548080) (.lf 12137523 15477093))) (.lf 16230916 20711722)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p13 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11511468 11511468) (.lf 12109693 15437893)) (.spT (.lf 11475192 11475192) (.lf 12086133 15396663))) (.lf 23152160 23152160)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p14 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11439248 11439248) (.lf 12049000 15353480)) (.spT (.lf 11403632 11403632) (.lf 12025398 15318077))) (.lf 23091855 23091855)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_16_p15 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9930987 12657568) (.lf 11992135 15280847)) (.spT (.lf 9911609 12615888) (.lf 11968735 15234049))) (.lf 23032814 23032814)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_16 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12588245 12588245) (.lf 12990331 16651944)) (.spT (.lf 12541428 12541428) (.lf 12952255 16601176))) (.lf 16975252 21779669)) (.spT (.spC (.spT (.lf 12495097 12495097) (.lf 12917691 16553572)) (.spT (.lf 12449244 12449244) (.lf 12879957 16490681))) (.lf 16909071 21680398))) (.spC (.spT (.spC (.spT (.lf 12403863 12403863) (.lf 12845162 16445296)) (.spT (.lf 12358945 12358945) (.lf 12794789 16394923))) (.lf 16843149 21589787)) (.spT (.spC (.spT (.lf 12314485 12314485) (.lf 12763851 16340695)) (.spT (.lf 12270474 12270474) (.lf 12726603 16297238))) (.lf 16777483 21499497)))) (.spC (.spC (.spT (.spC (.spT (.lf 12226906 12226906) (.lf 12701719 16244136)) (.spT (.lf 12183775 12183775) (.lf 12658431 16194665))) (.lf 16712069 21401376)) (.spT (.spC (.spT (.lf 12141073 12141073) (.lf 12627560 16146317)) (.spT (.lf 12098795 12098795) (.lf 12590601 16097039))) (.lf 16646915 21303645))) (.spC (.spT (.spC (.spT (.lf 12056935 12056935) (.lf 12558151 16052879)) (.spT (.lf 12015485 12015485) (.lf 12521431 16003920))) (.lf 16582014 21222519)) (.spT (.spC (.spT (.lf 11974441 11974441) (.lf 12489028 15960153)) (.spT (.lf 11933796 11933796) (.lf 12452546 15911510))) (.lf 16517367 21125548))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11893544 11893544) (.lf 12429432 15869076)) (.spT (.lf 11853680 11853680) (.lf 12393089 15820618))) (.lf 16454570 21039061)) (.spT (.spC (.spT (.lf 11814198 11814198) (.lf 12356852 15783907)) (.spT (.lf 11775093 11775093) (.lf 12332694 15735591))) (.lf 16406457 20950854))) (.spC (.spT (.spC (.spT (.lf 11736359 11736359) (.lf 12292803 15692168)) (.spT (.lf 11697991 11697991) (.lf 12262879 15650274))) (.lf 16342525 20871025)) (.spT (.spC (.spT (.lf 11659985 11659985) (.lf 12232955 15606884)) (.spT (.lf 11622334 11622334) (.lf 12203147 15565153))) (.lf 16278812 20791383)))) (.spC (.spC (.spT (.spC (.spT (.lf 11585034 11585034) (.lf 12173187 15524645)) (.spT (.lf 11548080 11548080) (.lf 12137523 15477093))) (.lf 16230916 20711722)) (.spT (.spC (.spT (.lf 11511468 11511468) (.lf 12109693 15437893)) (.spT (.lf 11475192 11475192) (.lf 12086133 15396663))) (.lf 23152160 23152160))) (.spC (.spT (.spC (.spT (.lf 11439248 11439248) (.lf 12049000 15353480)) (.spT (.lf 11403632 11403632) (.lf 12025398 15318077))) (.lf 23091855 23091855)) (.spT (.spC (.spT (.lf 9930987 12657568) (.lf 11992135 15280847)) (.spT (.lf 9911609 12615888) (.lf 11968735 15234049))) (.lf 23032814 23032814)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p0 c4_B3_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p2 c4_B3_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p4 c4_B3_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p6 c4_B3_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p8 c4_B3_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p10 c4_B3_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p12 c4_B3_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B3_sub_16_p14 c4_B3_sub_16_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14398034 14398034) (.lf 14476931 18710666)) (.spT (.lf 14330491 14330491) (.lf 14420325 18625757))) (.lf 18364936 23761612)) (.spT (.spC (.spT (.lf 14263791 14263791) (.lf 14370059 18557375)) (.spT (.lf 14197916 14197916) (.lf 14314035 18473340))) (.lf 18266488 23609466))) (.spC (.spT (.spC (.spT (.lf 14132851 14132851) (.lf 14265078 18407689)) (.spT (.lf 14068583 14068583) (.lf 14209355 18331070))) (.lf 18168458 23475776)) (.spT (.spC (.spT (.lf 14005096 14005096) (.lf 14166304 18266350)) (.spT (.lf 13942375 13942375) (.lf 14104292 18190558))) (.lf 18062313 23334249)))) (.spC (.spC (.spT (.spC (.spT (.lf 13880408 13880408) (.lf 14056667 18115917)) (.spT (.lf 13819180 13819180) (.lf 14001812 18054205))) (.lf 17974981 23193597)) (.spT (.spC (.spT (.lf 13758679 13758679) (.lf 13958934 17984976)) (.spT (.lf 13698891 13698891) (.lf 13904672 17910366))) (.lf 17869966 23053578))) (.spC (.spT (.spC (.spT (.lf 13639804 13639804) (.lf 13850343 17845060)) (.spT (.lf 13581405 13581405) (.lf 13809845 17777563))) (.lf 17782795 22931401)) (.spT (.spC (.spT (.lf 13523684 13523684) (.lf 13753684 17708154)) (.spT (.lf 13466627 13466627) (.lf 13713586 17641323))) (.lf 17696134 22810076))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13410224 13410224) (.lf 13660297 17582903)) (.spT (.lf 13354463 13354463) (.lf 13620393 17523048))) (.lf 17610205 22680004)) (.spT (.spC (.spT (.lf 13299333 13299333) (.lf 13580490 17459159)) (.spT (.lf 13244825 13244825) (.lf 13527544 17392977))) (.lf 17524385 22551274))) (.spC (.spT (.spC (.spT (.lf 13190926 13190926) (.lf 13488156 17329280)) (.spT (.lf 13137628 13137628) (.lf 13448640 17276591))) (.lf 17439232 22440692)) (.spT (.spC (.spT (.lf 13084919 13084919) (.lf 13390648 17217094)) (.spT (.lf 13032791 13032791) (.lf 13364697 17152216))) (.lf 17354246 22330209)))) (.spC (.spC (.spT (.spC (.spT (.lf 12981234 12981234) (.lf 13305444 17099546)) (.spT (.lf 12930238 12930238) (.lf 13266690 17034956))) (.lf 17277305 22202910)) (.spT (.spC (.spT (.lf 12879794 12879794) (.lf 13227836 16979802)) (.spT (.lf 12829894 12829894) (.lf 13189233 16928332))) (.lf 17209947 22101873))) (.spC (.spT (.spC (.spT (.lf 12780529 12780529) (.lf 13144387 16867172)) (.spT (.lf 12731689 12731689) (.lf 13105991 16815976))) (.lf 17118029 21993229)) (.spT (.spC (.spT (.lf 12683367 12683367) (.lf 13067644 16756073)) (.spT (.lf 12635555 12635555) (.lf 13029397 16705077))) (.lf 17051292 21884782)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12588245 12588245) (.lf 12990331 16651944)) (.spT (.lf 12541428 12541428) (.lf 12952255 16601176))) (.lf 16975252 21779669)) (.spT (.spC (.spT (.lf 12495097 12495097) (.lf 12917691 16553572)) (.spT (.lf 12449244 12449244) (.lf 12879957 16490681))) (.lf 16909071 21680398))) (.spC (.spT (.spC (.spT (.lf 12403863 12403863) (.lf 12845162 16445296)) (.spT (.lf 12358945 12358945) (.lf 12794789 16394923))) (.lf 16843149 21589787)) (.spT (.spC (.spT (.lf 12314485 12314485) (.lf 12763851 16340695)) (.spT (.lf 12270474 12270474) (.lf 12726603 16297238))) (.lf 16777483 21499497)))) (.spC (.spC (.spT (.spC (.spT (.lf 12226906 12226906) (.lf 12701719 16244136)) (.spT (.lf 12183775 12183775) (.lf 12658431 16194665))) (.lf 16712069 21401376)) (.spT (.spC (.spT (.lf 12141073 12141073) (.lf 12627560 16146317)) (.spT (.lf 12098795 12098795) (.lf 12590601 16097039))) (.lf 16646915 21303645))) (.spC (.spT (.spC (.spT (.lf 12056935 12056935) (.lf 12558151 16052879)) (.spT (.lf 12015485 12015485) (.lf 12521431 16003920))) (.lf 16582014 21222519)) (.spT (.spC (.spT (.lf 11974441 11974441) (.lf 12489028 15960153)) (.spT (.lf 11933796 11933796) (.lf 12452546 15911510))) (.lf 16517367 21125548))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11893544 11893544) (.lf 12429432 15869076)) (.spT (.lf 11853680 11853680) (.lf 12393089 15820618))) (.lf 16454570 21039061)) (.spT (.spC (.spT (.lf 11814198 11814198) (.lf 12356852 15783907)) (.spT (.lf 11775093 11775093) (.lf 12332694 15735591))) (.lf 16406457 20950854))) (.spC (.spT (.spC (.spT (.lf 11736359 11736359) (.lf 12292803 15692168)) (.spT (.lf 11697991 11697991) (.lf 12262879 15650274))) (.lf 16342525 20871025)) (.spT (.spC (.spT (.lf 11659985 11659985) (.lf 12232955 15606884)) (.spT (.lf 11622334 11622334) (.lf 12203147 15565153))) (.lf 16278812 20791383)))) (.spC (.spC (.spT (.spC (.spT (.lf 11585034 11585034) (.lf 12173187 15524645)) (.spT (.lf 11548080 11548080) (.lf 12137523 15477093))) (.lf 16230916 20711722)) (.spT (.spC (.spT (.lf 11511468 11511468) (.lf 12109693 15437893)) (.spT (.lf 11475192 11475192) (.lf 12086133 15396663))) (.lf 23152160 23152160))) (.spC (.spT (.spC (.spT (.lf 11439248 11439248) (.lf 12049000 15353480)) (.spT (.lf 11403632 11403632) (.lf 12025398 15318077))) (.lf 23091855 23091855)) (.spT (.spC (.spT (.lf 9930987 12657568) (.lf 11992135 15280847)) (.spT (.lf 9911609 12615888) (.lf 11968735 15234049))) (.lf 23032814 23032814)))))) = true) :=
  ⟨c4_B3_sub_15, c4_B3_sub_16⟩
