-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P08_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:55.074934+00:00
-- url     : https://prove2.me/submissions/0811ebd8-edd6-4b52-8f8e-3171bd00d144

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_150_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15477909 15477909) (.lf 16615416 16998684)) (.spT (.lf 15464041 15464041) (.lf 16599213 16982482))) (.lf 22210629 22210629)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 16574957 16948921) (.spT (.lf 15436501 15436501) (.lf 16574957 16957014))) (.lf 22190254 22190254)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27602359 27602359) (.lf 29909041 30630650)) (.spT (.lf 27587767 27587767) (.lf 29894458 30616067))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 16529266 16931651) (.spT (.lf 15409218 15409218) (.lf 16553479 16931651))) (.lf 22170170 22170170)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15395672 15395672) (.lf 16537361 16923682)) (.spT (.lf 15382189 15382189) (.lf 16529301 16907563))) (.lf 22150374 22150374)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27573494 27573494) (.lf 29888261 30601272)) (.spT (.lf 27559535 27559535) (.lf 29873653 30586664))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15368770 15368770) (.lf 16513171 16889034)) (.spT (.lf 15355412 15355412) (.lf 16505120 16880982))) (.lf 22130864 22130864)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15342118 15342118) (.lf 16489018 16864970)) (.spT (.lf 15328885 15328885) (.lf 16480978 16848891))) (.lf 22111638 22111638)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27545889 27545889) (.lf 29859094 30574618)) (.spT (.lf 27532553 27532553) (.lf 29859094 30560024))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15315714 15315714) (.lf 16472931 16839753)) (.spT (.lf 15302604 15302604) (.lf 16456860 16823682))) (.lf 22092691 22092691)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15289556 15289556) (.lf 16440804 16810460)) (.spT (.lf 15276568 15276568) (.lf 16432776 16802432))) (.lf 22074023 22074023)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_150_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27519523 27519523) (.lf 29844543 30545268)) (.spT (.lf 27506798 27506798) (.lf 29844543 30530696))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_150 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15477909 15477909) (.lf 16615416 16998684)) (.spT (.lf 15464041 15464041) (.lf 16599213 16982482))) (.lf 22210629 22210629)) (.spT (.spC (.lf 16574957 16948921) (.spT (.lf 15436501 15436501) (.lf 16574957 16957014))) (.lf 22190254 22190254))) (.spC (.spT (.lf 27602359 27602359) (.lf 29909041 30630650)) (.spT (.lf 27587767 27587767) (.lf 29894458 30616067)))) (.spT (.spC (.spT (.spC (.lf 16529266 16931651) (.spT (.lf 15409218 15409218) (.lf 16553479 16931651))) (.lf 22170170 22170170)) (.spT (.spC (.spT (.lf 15395672 15395672) (.lf 16537361 16923682)) (.spT (.lf 15382189 15382189) (.lf 16529301 16907563))) (.lf 22150374 22150374))) (.spC (.spT (.lf 27573494 27573494) (.lf 29888261 30601272)) (.spT (.lf 27559535 27559535) (.lf 29873653 30586664))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15368770 15368770) (.lf 16513171 16889034)) (.spT (.lf 15355412 15355412) (.lf 16505120 16880982))) (.lf 22130864 22130864)) (.spT (.spC (.spT (.lf 15342118 15342118) (.lf 16489018 16864970)) (.spT (.lf 15328885 15328885) (.lf 16480978 16848891))) (.lf 22111638 22111638))) (.spC (.spT (.lf 27545889 27545889) (.lf 29859094 30574618)) (.spT (.lf 27532553 27532553) (.lf 29859094 30560024)))) (.spT (.spC (.spT (.spC (.spT (.lf 15315714 15315714) (.lf 16472931 16839753)) (.spT (.lf 15302604 15302604) (.lf 16456860 16823682))) (.lf 22092691 22092691)) (.spT (.spC (.spT (.lf 15289556 15289556) (.lf 16440804 16810460)) (.spT (.lf 15276568 15276568) (.lf 16432776 16802432))) (.lf 22074023 22074023))) (.spC (.spT (.lf 27519523 27519523) (.lf 29844543 30545268)) (.spT (.lf 27506798 27506798) (.lf 29844543 30530696)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227550827983376865129601695744, 0, true⟩) (by decide +kernel) c4_B0d_sub_150_p0 c4_B0d_sub_150_p1) c4_B0d_sub_150_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227705570488287537663964086272, 0, true⟩) (by decide +kernel) c4_B0d_sub_150_p3 c4_B0d_sub_150_p4) c4_B0d_sub_150_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227860312993198210198326476800, 0, true⟩) (by decide +kernel) c4_B0d_sub_150_p6 c4_B0d_sub_150_p7) c4_B0d_sub_150_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228015055498108882732688867328, 0, true⟩) (by decide +kernel) c4_B0d_sub_150_p9 c4_B0d_sub_150_p10) c4_B0d_sub_150_p11)))

private theorem c4_B0d_sub_151_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15263640 15263640) (.lf 16416736 16784000)) (.spT (.lf 15250773 15250773) (.lf 16408720 16775984))) (.lf 22055630 22055630)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15237966 15237966) (.lf 16400681 16761355)) (.spT (.lf 15225218 15225218) (.lf 16384673 16745346))) (.lf 22037510 22037510)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27494375 27494375) (.lf 29834030 30522750)) (.spT (.lf 27482250 27482250) (.lf 29819449 30508168))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15212530 15212530) (.lf 16374513 16735474)) (.spT (.lf 15199900 15199900) (.lf 16366517 16727478))) (.lf 22019660 22019660)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15187330 15187330) (.lf 16350581 16710326)) (.spT (.lf 15174817 15174817) (.lf 16342594 16702338))) (.lf 22002078 22002078)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27470422 27470422) (.lf 29819477 30497525)) (.spT (.lf 27458888 27458888) (.lf 29819477 30497525))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15162363 15162363) (.lf 16334579 16685262)) (.spT (.lf 15149967 15149967) (.lf 16318612 16677278))) (.lf 21984762 21984762)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15137628 15137628) (.lf 16310698 16661445)) (.spT (.lf 15125346 15125346) (.lf 16302722 16653469))) (.lf 21967709 21967709)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27447646 27447646) (.lf 29808904 30482772)) (.spT (.lf 27436692 27436692) (.lf 29794334 30468203))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15113122 15113122) (.lf 16286801 16643049)) (.spT (.lf 15100954 15100954) (.lf 16270865 16627112))) (.lf 21950916 21950916)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15088843 15088843) (.lf 16270927 16617977)) (.spT (.lf 15076787 15076787) (.lf 16255007 16602057))) (.lf 21934382 21934382)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_151_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27426025 27426025) (.lf 29794348 30470735)) (.spT (.lf 27415642 27415642) (.lf 29794348 30456179))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_151 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15263640 15263640) (.lf 16416736 16784000)) (.spT (.lf 15250773 15250773) (.lf 16408720 16775984))) (.lf 22055630 22055630)) (.spT (.spC (.spT (.lf 15237966 15237966) (.lf 16400681 16761355)) (.spT (.lf 15225218 15225218) (.lf 16384673 16745346))) (.lf 22037510 22037510))) (.spC (.spT (.lf 27494375 27494375) (.lf 29834030 30522750)) (.spT (.lf 27482250 27482250) (.lf 29819449 30508168)))) (.spT (.spC (.spT (.spC (.spT (.lf 15212530 15212530) (.lf 16374513 16735474)) (.spT (.lf 15199900 15199900) (.lf 16366517 16727478))) (.lf 22019660 22019660)) (.spT (.spC (.spT (.lf 15187330 15187330) (.lf 16350581 16710326)) (.spT (.lf 15174817 15174817) (.lf 16342594 16702338))) (.lf 22002078 22002078))) (.spC (.spT (.lf 27470422 27470422) (.lf 29819477 30497525)) (.spT (.lf 27458888 27458888) (.lf 29819477 30497525))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15162363 15162363) (.lf 16334579 16685262)) (.spT (.lf 15149967 15149967) (.lf 16318612 16677278))) (.lf 21984762 21984762)) (.spT (.spC (.spT (.lf 15137628 15137628) (.lf 16310698 16661445)) (.spT (.lf 15125346 15125346) (.lf 16302722 16653469))) (.lf 21967709 21967709))) (.spC (.spT (.lf 27447646 27447646) (.lf 29808904 30482772)) (.spT (.lf 27436692 27436692) (.lf 29794334 30468203)))) (.spT (.spC (.spT (.spC (.spT (.lf 15113122 15113122) (.lf 16286801 16643049)) (.spT (.lf 15100954 15100954) (.lf 16270865 16627112))) (.lf 21950916 21950916)) (.spT (.spC (.spT (.lf 15088843 15088843) (.lf 16270927 16617977)) (.spT (.lf 15076787 15076787) (.lf 16255007 16602057))) (.lf 21934382 21934382))) (.spC (.spT (.lf 27426025 27426025) (.lf 29794348 30470735)) (.spT (.lf 27415642 27415642) (.lf 29794348 30456179)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228169798003019555267051257856, 0, true⟩) (by decide +kernel) c4_B0d_sub_151_p0 c4_B0d_sub_151_p1) c4_B0d_sub_151_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228324540507930227801413648384, 0, true⟩) (by decide +kernel) c4_B0d_sub_151_p3 c4_B0d_sub_151_p4) c4_B0d_sub_151_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228479283012840900335776038912, 0, true⟩) (by decide +kernel) c4_B0d_sub_151_p6 c4_B0d_sub_151_p7) c4_B0d_sub_151_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228634025517751572870138429440, 0, true⟩) (by decide +kernel) c4_B0d_sub_151_p9 c4_B0d_sub_151_p10) c4_B0d_sub_151_p11)))

private theorem c4_B0d_sub_152_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15064788 15064788) (.lf 16244501 16591688)) (.spT (.lf 15052845 15052845) (.lf 16228668 16575855))) (.lf 21918105 21918105)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15040956 15040956) (.lf 16228653 16575897)) (.spT (.lf 15029123 15029123) (.lf 16212836 16560079))) (.lf 21902081 21902081)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27405541 27405541) (.lf 29779828 30441561)) (.spT (.lf 27395720 27395720) (.lf 29779828 30441561))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15017345 15017345) (.lf 16197011 16541729)) (.spT (.lf 15005622 15005622) (.lf 16197011 16533828))) (.lf 21886309 21886309)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14993952 14993952) (.lf 16193786 16524460)) (.spT (.lf 14982337 14982337) (.lf 16178064 16508738))) (.lf 21870787 21870787)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27386176 27386176) (.lf 29771609 30429474)) (.spT (.lf 27376907 27376907) (.lf 29757122 30414986))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14970776 14970776) (.lf 16157479 16499826)) (.spT (.lf 14959268 14959268) (.lf 16141715 16484062))) (.lf 21855513 21855513)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14947814 14947814) (.lf 16146466 16483990)) (.spT (.lf 14936412 14936412) (.lf 16130774 16468299))) (.lf 21840484 21840484)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27367911 27367911) (.lf 29765266 30410952)) (.spT (.lf 27359186 27359186) (.lf 29765266 30410952))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14925064 14925064) (.lf 16115029 16456492)) (.spT (.lf 14913768 14913768) (.lf 16107191 16440816))) (.lf 21825698 21825698)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14902524 14902524) (.lf 16099261 16432939)) (.spT (.lf 14891333 14891333) (.lf 16091431 16425109))) (.lf 21811154 21811154)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_152_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27350729 27350729) (.lf 29758457 30396229)) (.spT (.lf 27342539 27342539) (.lf 29743905 30396229))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_152 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15064788 15064788) (.lf 16244501 16591688)) (.spT (.lf 15052845 15052845) (.lf 16228668 16575855))) (.lf 21918105 21918105)) (.spT (.spC (.spT (.lf 15040956 15040956) (.lf 16228653 16575897)) (.spT (.lf 15029123 15029123) (.lf 16212836 16560079))) (.lf 21902081 21902081))) (.spC (.spT (.lf 27405541 27405541) (.lf 29779828 30441561)) (.spT (.lf 27395720 27395720) (.lf 29779828 30441561)))) (.spT (.spC (.spT (.spC (.spT (.lf 15017345 15017345) (.lf 16197011 16541729)) (.spT (.lf 15005622 15005622) (.lf 16197011 16533828))) (.lf 21886309 21886309)) (.spT (.spC (.spT (.lf 14993952 14993952) (.lf 16193786 16524460)) (.spT (.lf 14982337 14982337) (.lf 16178064 16508738))) (.lf 21870787 21870787))) (.spC (.spT (.lf 27386176 27386176) (.lf 29771609 30429474)) (.spT (.lf 27376907 27376907) (.lf 29757122 30414986))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14970776 14970776) (.lf 16157479 16499826)) (.spT (.lf 14959268 14959268) (.lf 16141715 16484062))) (.lf 21855513 21855513)) (.spT (.spC (.spT (.lf 14947814 14947814) (.lf 16146466 16483990)) (.spT (.lf 14936412 14936412) (.lf 16130774 16468299))) (.lf 21840484 21840484))) (.spC (.spT (.lf 27367911 27367911) (.lf 29765266 30410952)) (.spT (.lf 27359186 27359186) (.lf 29765266 30410952)))) (.spT (.spC (.spT (.spC (.spT (.lf 14925064 14925064) (.lf 16115029 16456492)) (.spT (.lf 14913768 14913768) (.lf 16107191 16440816))) (.lf 21825698 21825698)) (.spT (.spC (.spT (.lf 14902524 14902524) (.lf 16099261 16432939)) (.spT (.lf 14891333 14891333) (.lf 16091431 16425109))) (.lf 21811154 21811154))) (.spC (.spT (.lf 27350729 27350729) (.lf 29758457 30396229)) (.spT (.lf 27342539 27342539) (.lf 29743905 30396229)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228788768022662245404500819968, 0, true⟩) (by decide +kernel) c4_B0d_sub_152_p0 c4_B0d_sub_152_p1) c4_B0d_sub_152_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩) (by decide +kernel) c4_B0d_sub_152_p3 c4_B0d_sub_152_p4) c4_B0d_sub_152_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩) (by decide +kernel) c4_B0d_sub_152_p6 c4_B0d_sub_152_p7) c4_B0d_sub_152_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩) (by decide +kernel) c4_B0d_sub_152_p9 c4_B0d_sub_152_p10) c4_B0d_sub_152_p11)))

private theorem c4_B0d_sub_153_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14880193 14880193) (.lf 16081112 16408168)) (.spT (.lf 14869105 14869105) (.lf 16065469 16400347))) (.lf 21796849 21796849)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14858069 14858069) (.lf 16057625 16392563)) (.spT (.lf 14847083 14847083) (.lf 16049811 16384749))) (.lf 21782782 21782782)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27334614 27334614) (.lf 29743983 30389221)) (.spT (.lf 27326951 27326951) (.lf 29743983 30389221))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14836149 14836149) (.lf 16041978 16365157)) (.spT (.lf 14825265 14825265) (.lf 16026357 16357347))) (.lf 21768950 21768950)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14814432 14814432) (.lf 16026327 16349567)) (.spT (.lf 14803649 14803649) (.lf 16010722 16333962))) (.lf 21755351 21755351)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩ ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27319549 27319549) (.lf 29729467 30362794)) (.spT (.lf 27312405 27312405) (.lf 29729467 30362794))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14792916 14792916) (.lf 16010676 16334097)) (.spT (.lf 14782233 14782233) (.lf 15995087 16318507))) (.lf 21741985 21741985)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14771599 14771599) (.lf 15987254 16302948)) (.spT (.lf 14761015 14761015) (.lf 15979466 16295160))) (.lf 21728848 21728848)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩ ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27305518 27305518) (.lf 29743983 30362671)) (.spT (.lf 27298886 27298886) (.lf 29743983 30362671))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14750480 14750480) (.lf 15956101 16288120)) (.spT (.lf 14739993 14739993) (.lf 15956101 16272553))) (.lf 21715939 21715939)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14729556 14729556) (.lf 15956055 16272564)) (.spT (.lf 14719167 14719167) (.lf 15940503 16257012))) (.lf 21703257 21703257)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_153_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27292506 27292506) (.lf 29743976 30350778)) (.spT (.lf 27286378 27286378) (.lf 29743976 30365287))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_153 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14880193 14880193) (.lf 16081112 16408168)) (.spT (.lf 14869105 14869105) (.lf 16065469 16400347))) (.lf 21796849 21796849)) (.spT (.spC (.spT (.lf 14858069 14858069) (.lf 16057625 16392563)) (.spT (.lf 14847083 14847083) (.lf 16049811 16384749))) (.lf 21782782 21782782))) (.spC (.spT (.lf 27334614 27334614) (.lf 29743983 30389221)) (.spT (.lf 27326951 27326951) (.lf 29743983 30389221)))) (.spT (.spC (.spT (.spC (.spT (.lf 14836149 14836149) (.lf 16041978 16365157)) (.spT (.lf 14825265 14825265) (.lf 16026357 16357347))) (.lf 21768950 21768950)) (.spT (.spC (.spT (.lf 14814432 14814432) (.lf 16026327 16349567)) (.spT (.lf 14803649 14803649) (.lf 16010722 16333962))) (.lf 21755351 21755351))) (.spC (.spT (.lf 27319549 27319549) (.lf 29729467 30362794)) (.spT (.lf 27312405 27312405) (.lf 29729467 30362794))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14792916 14792916) (.lf 16010676 16334097)) (.spT (.lf 14782233 14782233) (.lf 15995087 16318507))) (.lf 21741985 21741985)) (.spT (.spC (.spT (.lf 14771599 14771599) (.lf 15987254 16302948)) (.spT (.lf 14761015 14761015) (.lf 15979466 16295160))) (.lf 21728848 21728848))) (.spC (.spT (.lf 27305518 27305518) (.lf 29743983 30362671)) (.spT (.lf 27298886 27298886) (.lf 29743983 30362671)))) (.spT (.spC (.spT (.spC (.spT (.lf 14750480 14750480) (.lf 15956101 16288120)) (.spT (.lf 14739993 14739993) (.lf 15956101 16272553))) (.lf 21715939 21715939)) (.spT (.spC (.spT (.lf 14729556 14729556) (.lf 15956055 16272564)) (.spT (.lf 14719167 14719167) (.lf 15940503 16257012))) (.lf 21703257 21703257))) (.spC (.spT (.lf 27292506 27292506) (.lf 29743976 30350778)) (.spT (.lf 27286378 27286378) (.lf 29743976 30365287)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229639851799670944343493967872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229485109294760271809131577344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229407738042304935541950382080, 0, true⟩) (by decide +kernel) c4_B0d_sub_153_p0 c4_B0d_sub_153_p1) c4_B0d_sub_153_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229562480547215608076312772608, 0, true⟩) (by decide +kernel) c4_B0d_sub_153_p3 c4_B0d_sub_153_p4) c4_B0d_sub_153_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229794594304581616877856358400, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229717223052126280610675163136, 0, true⟩) (by decide +kernel) c4_B0d_sub_153_p6 c4_B0d_sub_153_p7) c4_B0d_sub_153_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229871965557036953145037553664, 0, true⟩) (by decide +kernel) c4_B0d_sub_153_p9 c4_B0d_sub_153_p10) c4_B0d_sub_153_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15477909 15477909) (.lf 16615416 16998684)) (.spT (.lf 15464041 15464041) (.lf 16599213 16982482))) (.lf 22210629 22210629)) (.spT (.spC (.lf 16574957 16948921) (.spT (.lf 15436501 15436501) (.lf 16574957 16957014))) (.lf 22190254 22190254))) (.spC (.spT (.lf 27602359 27602359) (.lf 29909041 30630650)) (.spT (.lf 27587767 27587767) (.lf 29894458 30616067)))) (.spT (.spC (.spT (.spC (.lf 16529266 16931651) (.spT (.lf 15409218 15409218) (.lf 16553479 16931651))) (.lf 22170170 22170170)) (.spT (.spC (.spT (.lf 15395672 15395672) (.lf 16537361 16923682)) (.spT (.lf 15382189 15382189) (.lf 16529301 16907563))) (.lf 22150374 22150374))) (.spC (.spT (.lf 27573494 27573494) (.lf 29888261 30601272)) (.spT (.lf 27559535 27559535) (.lf 29873653 30586664))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15368770 15368770) (.lf 16513171 16889034)) (.spT (.lf 15355412 15355412) (.lf 16505120 16880982))) (.lf 22130864 22130864)) (.spT (.spC (.spT (.lf 15342118 15342118) (.lf 16489018 16864970)) (.spT (.lf 15328885 15328885) (.lf 16480978 16848891))) (.lf 22111638 22111638))) (.spC (.spT (.lf 27545889 27545889) (.lf 29859094 30574618)) (.spT (.lf 27532553 27532553) (.lf 29859094 30560024)))) (.spT (.spC (.spT (.spC (.spT (.lf 15315714 15315714) (.lf 16472931 16839753)) (.spT (.lf 15302604 15302604) (.lf 16456860 16823682))) (.lf 22092691 22092691)) (.spT (.spC (.spT (.lf 15289556 15289556) (.lf 16440804 16810460)) (.spT (.lf 15276568 15276568) (.lf 16432776 16802432))) (.lf 22074023 22074023))) (.spC (.spT (.lf 27519523 27519523) (.lf 29844543 30545268)) (.spT (.lf 27506798 27506798) (.lf 29844543 30530696)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15263640 15263640) (.lf 16416736 16784000)) (.spT (.lf 15250773 15250773) (.lf 16408720 16775984))) (.lf 22055630 22055630)) (.spT (.spC (.spT (.lf 15237966 15237966) (.lf 16400681 16761355)) (.spT (.lf 15225218 15225218) (.lf 16384673 16745346))) (.lf 22037510 22037510))) (.spC (.spT (.lf 27494375 27494375) (.lf 29834030 30522750)) (.spT (.lf 27482250 27482250) (.lf 29819449 30508168)))) (.spT (.spC (.spT (.spC (.spT (.lf 15212530 15212530) (.lf 16374513 16735474)) (.spT (.lf 15199900 15199900) (.lf 16366517 16727478))) (.lf 22019660 22019660)) (.spT (.spC (.spT (.lf 15187330 15187330) (.lf 16350581 16710326)) (.spT (.lf 15174817 15174817) (.lf 16342594 16702338))) (.lf 22002078 22002078))) (.spC (.spT (.lf 27470422 27470422) (.lf 29819477 30497525)) (.spT (.lf 27458888 27458888) (.lf 29819477 30497525))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15162363 15162363) (.lf 16334579 16685262)) (.spT (.lf 15149967 15149967) (.lf 16318612 16677278))) (.lf 21984762 21984762)) (.spT (.spC (.spT (.lf 15137628 15137628) (.lf 16310698 16661445)) (.spT (.lf 15125346 15125346) (.lf 16302722 16653469))) (.lf 21967709 21967709))) (.spC (.spT (.lf 27447646 27447646) (.lf 29808904 30482772)) (.spT (.lf 27436692 27436692) (.lf 29794334 30468203)))) (.spT (.spC (.spT (.spC (.spT (.lf 15113122 15113122) (.lf 16286801 16643049)) (.spT (.lf 15100954 15100954) (.lf 16270865 16627112))) (.lf 21950916 21950916)) (.spT (.spC (.spT (.lf 15088843 15088843) (.lf 16270927 16617977)) (.spT (.lf 15076787 15076787) (.lf 16255007 16602057))) (.lf 21934382 21934382))) (.spC (.spT (.lf 27426025 27426025) (.lf 29794348 30470735)) (.spT (.lf 27415642 27415642) (.lf 29794348 30456179)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15064788 15064788) (.lf 16244501 16591688)) (.spT (.lf 15052845 15052845) (.lf 16228668 16575855))) (.lf 21918105 21918105)) (.spT (.spC (.spT (.lf 15040956 15040956) (.lf 16228653 16575897)) (.spT (.lf 15029123 15029123) (.lf 16212836 16560079))) (.lf 21902081 21902081))) (.spC (.spT (.lf 27405541 27405541) (.lf 29779828 30441561)) (.spT (.lf 27395720 27395720) (.lf 29779828 30441561)))) (.spT (.spC (.spT (.spC (.spT (.lf 15017345 15017345) (.lf 16197011 16541729)) (.spT (.lf 15005622 15005622) (.lf 16197011 16533828))) (.lf 21886309 21886309)) (.spT (.spC (.spT (.lf 14993952 14993952) (.lf 16193786 16524460)) (.spT (.lf 14982337 14982337) (.lf 16178064 16508738))) (.lf 21870787 21870787))) (.spC (.spT (.lf 27386176 27386176) (.lf 29771609 30429474)) (.spT (.lf 27376907 27376907) (.lf 29757122 30414986))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14970776 14970776) (.lf 16157479 16499826)) (.spT (.lf 14959268 14959268) (.lf 16141715 16484062))) (.lf 21855513 21855513)) (.spT (.spC (.spT (.lf 14947814 14947814) (.lf 16146466 16483990)) (.spT (.lf 14936412 14936412) (.lf 16130774 16468299))) (.lf 21840484 21840484))) (.spC (.spT (.lf 27367911 27367911) (.lf 29765266 30410952)) (.spT (.lf 27359186 27359186) (.lf 29765266 30410952)))) (.spT (.spC (.spT (.spC (.spT (.lf 14925064 14925064) (.lf 16115029 16456492)) (.spT (.lf 14913768 14913768) (.lf 16107191 16440816))) (.lf 21825698 21825698)) (.spT (.spC (.spT (.lf 14902524 14902524) (.lf 16099261 16432939)) (.spT (.lf 14891333 14891333) (.lf 16091431 16425109))) (.lf 21811154 21811154))) (.spC (.spT (.lf 27350729 27350729) (.lf 29758457 30396229)) (.spT (.lf 27342539 27342539) (.lf 29743905 30396229)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14880193 14880193) (.lf 16081112 16408168)) (.spT (.lf 14869105 14869105) (.lf 16065469 16400347))) (.lf 21796849 21796849)) (.spT (.spC (.spT (.lf 14858069 14858069) (.lf 16057625 16392563)) (.spT (.lf 14847083 14847083) (.lf 16049811 16384749))) (.lf 21782782 21782782))) (.spC (.spT (.lf 27334614 27334614) (.lf 29743983 30389221)) (.spT (.lf 27326951 27326951) (.lf 29743983 30389221)))) (.spT (.spC (.spT (.spC (.spT (.lf 14836149 14836149) (.lf 16041978 16365157)) (.spT (.lf 14825265 14825265) (.lf 16026357 16357347))) (.lf 21768950 21768950)) (.spT (.spC (.spT (.lf 14814432 14814432) (.lf 16026327 16349567)) (.spT (.lf 14803649 14803649) (.lf 16010722 16333962))) (.lf 21755351 21755351))) (.spC (.spT (.lf 27319549 27319549) (.lf 29729467 30362794)) (.spT (.lf 27312405 27312405) (.lf 29729467 30362794))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14792916 14792916) (.lf 16010676 16334097)) (.spT (.lf 14782233 14782233) (.lf 15995087 16318507))) (.lf 21741985 21741985)) (.spT (.spC (.spT (.lf 14771599 14771599) (.lf 15987254 16302948)) (.spT (.lf 14761015 14761015) (.lf 15979466 16295160))) (.lf 21728848 21728848))) (.spC (.spT (.lf 27305518 27305518) (.lf 29743983 30362671)) (.spT (.lf 27298886 27298886) (.lf 29743983 30362671)))) (.spT (.spC (.spT (.spC (.spT (.lf 14750480 14750480) (.lf 15956101 16288120)) (.spT (.lf 14739993 14739993) (.lf 15956101 16272553))) (.lf 21715939 21715939)) (.spT (.spC (.spT (.lf 14729556 14729556) (.lf 15956055 16272564)) (.spT (.lf 14719167 14719167) (.lf 15940503 16257012))) (.lf 21703257 21703257))) (.spC (.spT (.lf 27292506 27292506) (.lf 29743976 30350778)) (.spT (.lf 27286378 27286378) (.lf 29743976 30365287)))))) = true) :=
  ⟨c4_B0d_sub_150, c4_B0d_sub_151, c4_B0d_sub_152, c4_B0d_sub_153⟩
