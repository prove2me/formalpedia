-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P09_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:23:45.296186+00:00
-- url     : https://prove2.me/submissions/25e2631d-4db1-4d25-bb65-31d3dcf05888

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

private theorem c4_B0b_sub_146_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191682370 191682370) (.lf 231203311 231203311)) (.spT (.lf 191288301 191288301) (.lf 230785906 230785906))) (.spC (.spT (.lf 270724251 270724251) (.lf 283562325 296907207)) (.spT (.lf 270283511 270283511) (.lf 283008221 296491629)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_146_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190974146 190974146) (.lf 230462560 230462560)) (.spT (.lf 190733609 190733609) (.lf 230225872 230225872))) (.spC (.spT (.lf 269950975 269950975) (.lf 282595343 296306575)) (.spT (.lf 269718134 269718134) (.lf 282181385 296030603)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_146_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190561094 190561094) (.lf 230069259 230069259)) (.spT (.lf 190451606 190451606) (.lf 229986855 229986855))) (.spC (.spT (.lf 269577425 269577425) (.lf 282044609 296046804)) (.spT (.lf 269522105 269522105) (.lf 282044609 295771100)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_146_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190400680 190400680) (.lf 229973411 229973411)) (.spT (.lf 190404311 190404311) (.lf 230024221 230024221))) (.spC (.spT (.lf 269546142 269546142) (.lf 282182327 295671836)) (.spT (.lf 269644132 269644132) (.lf 282458165 295809755)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_146_p4 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190458898 190458898) (.lf 230135057 230135057)) (.spT (.lf 190561197 190561197) (.lf 230302109 230302109))) (.spC (.spT (.lf 269811217 269811217) (.lf 282727073 295866802)) (.spT (.lf 270043021 270043021) (.lf 283141628 296004987)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_146_p5 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 190708279 190708279) (.lf 230521937 230521937)) (.spT (.lf 190897494 190897494) (.lf 230791430 230791430))) (.spC (.spT (.lf 270335594 270335594) (.lf 283417999 296187295)) (.spT (.lf 270685366 270685366) (.lf 283972091 296464341)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_146_p6 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191126437 191126437) (.lf 231107768 231107768)) (.spT (.lf 191392929 191392929) (.lf 231468392 231468392))) (.spC (.spT (.lf 271089099 271089099) (.lf 284528087 296807476)) (.spT (.lf 271543855 271543855) (.lf 285223075 297363466)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_146_p7 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 191694983 191694983) (.lf 231870974 231870974)) (.spT (.lf 192030793 192030793) (.lf 232313396 232313396))) (.spC (.spT (.lf 272046966 272046966) (.lf 285641700 297671846)) (.spT (.lf 272595999 272595999) (.lf 286339408 298230012)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_146 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 191682370 191682370) (.lf 231203311 231203311)) (.spT (.lf 191288301 191288301) (.lf 230785906 230785906))) (.spC (.spT (.lf 270724251 270724251) (.lf 283562325 296907207)) (.spT (.lf 270283511 270283511) (.lf 283008221 296491629)))) (.spT (.spC (.spT (.lf 190974146 190974146) (.lf 230462560 230462560)) (.spT (.lf 190733609 190733609) (.lf 230225872 230225872))) (.spC (.spT (.lf 269950975 269950975) (.lf 282595343 296306575)) (.spT (.lf 269718134 269718134) (.lf 282181385 296030603))))) (.spC (.spT (.spC (.spT (.lf 190561094 190561094) (.lf 230069259 230069259)) (.spT (.lf 190451606 190451606) (.lf 229986855 229986855))) (.spC (.spT (.lf 269577425 269577425) (.lf 282044609 296046804)) (.spT (.lf 269522105 269522105) (.lf 282044609 295771100)))) (.spT (.spC (.spT (.lf 190400680 190400680) (.lf 229973411 229973411)) (.spT (.lf 190404311 190404311) (.lf 230024221 230024221))) (.spC (.spT (.lf 269546142 269546142) (.lf 282182327 295671836)) (.spT (.lf 269644132 269644132) (.lf 282458165 295809755)))))) (.spC (.spC (.spT (.spC (.spT (.lf 190458898 190458898) (.lf 230135057 230135057)) (.spT (.lf 190561197 190561197) (.lf 230302109 230302109))) (.spC (.spT (.lf 269811217 269811217) (.lf 282727073 295866802)) (.spT (.lf 270043021 270043021) (.lf 283141628 296004987)))) (.spT (.spC (.spT (.lf 190708279 190708279) (.lf 230521937 230521937)) (.spT (.lf 190897494 190897494) (.lf 230791430 230791430))) (.spC (.spT (.lf 270335594 270335594) (.lf 283417999 296187295)) (.spT (.lf 270685366 270685366) (.lf 283972091 296464341))))) (.spC (.spT (.spC (.spT (.lf 191126437 191126437) (.lf 231107768 231107768)) (.spT (.lf 191392929 191392929) (.lf 231468392 231468392))) (.spC (.spT (.lf 271089099 271089099) (.lf 284528087 296807476)) (.spT (.lf 271543855 271543855) (.lf 285223075 297363466)))) (.spT (.spC (.spT (.lf 191694983 191694983) (.lf 231870974 231870974)) (.spT (.lf 192030793 192030793) (.lf 232313396 232313396))) (.spC (.spT (.lf 272046966 272046966) (.lf 285641700 297671846)) (.spT (.lf 272595999 272595999) (.lf 286339408 298230012))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩) (by decide +kernel) c4_B0b_sub_146_p0 c4_B0b_sub_146_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩) (by decide +kernel) c4_B0b_sub_146_p2 c4_B0b_sub_146_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220664786514851937350475317248, 0, true⟩) (by decide +kernel) c4_B0b_sub_146_p4 c4_B0b_sub_146_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221902726554137317625374441472, 0, true⟩) (by decide +kernel) c4_B0b_sub_146_p6 c4_B0b_sub_146_p7)))

private theorem c4_B0b_sub_147_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 358368071 378113645) (.lf 433447343 461707061)) (.spT (.lf 358088882 377848831) (.lf 432176237 461197105))) (.spC (.spT (.lf 507255060 545787609) (.lf 543335964 587174528)) (.spT (.lf 505699286 543970033) (.lf 542805104 585316515)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_147_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 356971435 378074698) (.lf 431758107 461342333)) (.spT (.lf 358092473 377647708) (.lf 432180571 460996818))) (.spC (.spT (.lf 505207605 543853780) (.lf 542277346 586219197)) (.spT (.lf 505454168 544097758) (.lf 542542000 586483852)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_147_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 359128930 378165353) (.lf 433431467 461755707)) (.spT (.lf 360185192 378625191) (.lf 434706266 462461399))) (.spC (.spT (.lf 507168060 544360510) (.lf 544381649 586890326)) (.spT (.lf 508904087 546080420) (.lf 546245058 587688930)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_147_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 360385517 379495755) (.lf 436830930 463741720)) (.spT (.lf 363542447 380680368) (.lf 438758125 465298006))) (.spC (.spT (.lf 511395798 547508973) (.lf 548919598 589321208)) (.spT (.lf 515223110 549162200) (.lf 551870779 591199232)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_147 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 358368071 378113645) (.lf 433447343 461707061)) (.spT (.lf 358088882 377848831) (.lf 432176237 461197105))) (.spC (.spT (.lf 507255060 545787609) (.lf 543335964 587174528)) (.spT (.lf 505699286 543970033) (.lf 542805104 585316515)))) (.spT (.spC (.spT (.lf 356971435 378074698) (.lf 431758107 461342333)) (.spT (.lf 358092473 377647708) (.lf 432180571 460996818))) (.spC (.spT (.lf 505207605 543853780) (.lf 542277346 586219197)) (.spT (.lf 505454168 544097758) (.lf 542542000 586483852))))) (.spC (.spT (.spC (.spT (.lf 359128930 378165353) (.lf 433431467 461755707)) (.spT (.lf 360185192 378625191) (.lf 434706266 462461399))) (.spC (.spT (.lf 507168060 544360510) (.lf 544381649 586890326)) (.spT (.lf 508904087 546080420) (.lf 546245058 587688930)))) (.spT (.spC (.spT (.lf 360385517 379495755) (.lf 436830930 463741720)) (.spT (.lf 363542447 380680368) (.lf 438758125 465298006))) (.spC (.spT (.lf 511395798 547508973) (.lf 548919598 589321208)) (.spT (.lf 515223110 549162200) (.lf 551870779 591199232)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩) (by decide +kernel) c4_B0b_sub_147_p0 c4_B0b_sub_147_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩) (by decide +kernel) c4_B0b_sub_147_p2 c4_B0b_sub_147_p3))

private theorem c4_B0b_sub_148_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 686044385 755550917) (.lf 686044385 755550917)) (.lf 827984603 927062013)) (.spT (.spC (.lf 686379041 754031983) (.lf 686379041 754031983)) (.lf 826909232 924147478))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_148_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 961018617 1098780292) (.lf 1029375589 1187242257)) (.spT (.lf 964772596 1094924218) (.lf 1033396588 1181713384))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_148_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 690038664 756503115) (.lf 690038664 756503115)) (.lf 831318132 926038476)) (.spT (.lf 696803749 759031274) (.lf 840970042 930228746))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_148_p3 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 967557806 1098625578) (.lf 1101153653 1268656657)) (.spT (.lf 977992253 1101772978) (.lf 1115074849 1273637726))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_148 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 686044385 755550917) (.lf 686044385 755550917)) (.lf 827984603 927062013)) (.spT (.spC (.lf 686379041 754031983) (.lf 686379041 754031983)) (.lf 826909232 924147478))) (.spC (.spT (.lf 961018617 1098780292) (.lf 1029375589 1187242257)) (.spT (.lf 964772596 1094924218) (.lf 1033396588 1181713384)))) (.spT (.spC (.spT (.spC (.lf 690038664 756503115) (.lf 690038664 756503115)) (.lf 831318132 926038476)) (.spT (.lf 696803749 759031274) (.lf 840970042 930228746))) (.spC (.spT (.lf 967557806 1098625578) (.lf 1101153653 1268656657)) (.spT (.lf 977992253 1101772978) (.lf 1115074849 1273637726))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_148_p0 c4_B0b_sub_148_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B0b_sub_148_p2 c4_B0b_sub_148_p3))

private theorem c4_B0b_sub_149_p0 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.spT (.lf 1220293110 1449634280) (.lf 1285576280 1540026362)) (.lf 1291871952 1529953287)) (.spC (.lf 1531796256 1887633567) (.lf 1531796256 1887633567))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_149_p1 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spT (.spC (.lf 1295619700 1530293029) (.lf 1304537436 1531566991)) (.spC (.lf 1549835074 1877213662) (.lf 1549835074 1877213662))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_149_p2 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.spC (.lf 1756712645 2245476533) (.lf 1756712645 2245476533)) (.spC (.lf 1968101304 2602650474) (.lf 1968101304 2602650474))) (.spT (.lf 1777177004 2221088288) (.lf 2002557040 2564700474))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_149 :
    evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1220293110 1449634280) (.lf 1285576280 1540026362)) (.lf 1291871952 1529953287)) (.spC (.lf 1531796256 1887633567) (.lf 1531796256 1887633567))) (.spT (.spC (.lf 1295619700 1530293029) (.lf 1304537436 1531566991)) (.spC (.lf 1549835074 1877213662) (.lf 1549835074 1877213662)))) (.spC (.spT (.spC (.lf 1756712645 2245476533) (.lf 1756712645 2245476533)) (.spC (.lf 1968101304 2602650474) (.lf 1968101304 2602650474))) (.spT (.lf 1777177004 2221088288) (.lf 2002557040 2564700474)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423220045816495209247213025755136, 0, true⟩) (by decide +kernel) c4_B0b_sub_149_p0 c4_B0b_sub_149_p1) c4_B0b_sub_149_p2)

theorem c4_B0b_bot_s1_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0b_sub_151_p0 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15242653 15242653) (.lf 16380024 16604660)) (.spT (.lf 15231623 15231623) (.lf 16380024 16596662))) (.lf 21533012 21533012)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p1 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15220623 15220623) (.lf 16372073 16589963)) (.spT (.lf 15209654 15209654) (.lf 16356100 16573990))) (.lf 21513236 21513236)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p2 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26569715 26569715) (.lf 31606417 31606417)) (.spT (.lf 26551716 26551716) (.lf 31590196 31590196))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p3 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15198715 15198715) (.lf 16342584 16561916)) (.spT (.lf 15187806 15187806) (.lf 16334605 16553936))) (.spT (.lf 15171498 15171498) (.lf 16318668 16538000))) (.lf 21483822 21483822)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p4 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩ ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 26524990 26524990) (.lf 31566158 31566158)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p5 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15149858 15149858) (.lf 16300316 16516175)) (.spT (.lf 15128336 15128336) (.lf 16276450 16492309))) (.lf 21445069 21445069)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p6 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15106932 15106932) (.lf 16260571 16476501)) (.spT (.lf 15085643 15085643) (.lf 16244691 16460622))) (.lf 21406839 21406839)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p7 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26489857 26489857) (.lf 31534646 31534646)) (.spT (.lf 26455292 26455292) (.lf 31503745 31503745))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p8 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15064470 15064470) (.lf 16212897 16432224)) (.spT (.lf 15043412 15043412) (.lf 16197049 16408452))) (.lf 21369126 21369126)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p9 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15022468 15022468) (.lf 16181239 16392743)) (.spT (.lf 15001637 15001637) (.lf 16157525 16369029))) (.lf 21331923 21331923)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p10 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26421285 26421285) (.lf 31473444 31473444)) (.spT (.lf 26387830 26387830) (.lf 31443737 31443737))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p11 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14980918 14980918) (.lf 16138403 16350030)) (.spT (.lf 14960311 14960311) (.lf 16114832 16326459))) (.lf 21295222 21295222)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p12 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14939814 14939814) (.lf 16099163 16310852)) (.spT (.lf 14919428 14919428) (.lf 16075638 16287327))) (.lf 21259017 21259017)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_151_p13 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26354919 26354919) (.lf 31414616 31414616)) (.spT (.lf 26322544 26322544) (.lf 31386072 31386072))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_151 :
    evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15242653 15242653) (.lf 16380024 16604660)) (.spT (.lf 15231623 15231623) (.lf 16380024 16596662))) (.lf 21533012 21533012)) (.spT (.spC (.spT (.lf 15220623 15220623) (.lf 16372073 16589963)) (.spT (.lf 15209654 15209654) (.lf 16356100 16573990))) (.lf 21513236 21513236))) (.spC (.spT (.lf 26569715 26569715) (.lf 31606417 31606417)) (.spT (.lf 26551716 26551716) (.lf 31590196 31590196)))) (.spT (.spT (.spC (.spC (.spT (.lf 15198715 15198715) (.lf 16342584 16561916)) (.spT (.lf 15187806 15187806) (.lf 16334605 16553936))) (.spT (.lf 15171498 15171498) (.lf 16318668 16538000))) (.lf 21483822 21483822)) (.spT (.lf 26524990 26524990) (.lf 31566158 31566158)))) (.spT (.spC (.spT (.spC (.spT (.lf 15149858 15149858) (.lf 16300316 16516175)) (.spT (.lf 15128336 15128336) (.lf 16276450 16492309))) (.lf 21445069 21445069)) (.spT (.spC (.spT (.lf 15106932 15106932) (.lf 16260571 16476501)) (.spT (.lf 15085643 15085643) (.lf 16244691 16460622))) (.lf 21406839 21406839))) (.spC (.spT (.lf 26489857 26489857) (.lf 31534646 31534646)) (.spT (.lf 26455292 26455292) (.lf 31503745 31503745))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15064470 15064470) (.lf 16212897 16432224)) (.spT (.lf 15043412 15043412) (.lf 16197049 16408452))) (.lf 21369126 21369126)) (.spT (.spC (.spT (.lf 15022468 15022468) (.lf 16181239 16392743)) (.spT (.lf 15001637 15001637) (.lf 16157525 16369029))) (.lf 21331923 21331923))) (.spC (.spT (.lf 26421285 26421285) (.lf 31473444 31473444)) (.spT (.lf 26387830 26387830) (.lf 31443737 31443737)))) (.spT (.spC (.spT (.spC (.spT (.lf 14980918 14980918) (.lf 16138403 16350030)) (.spT (.lf 14960311 14960311) (.lf 16114832 16326459))) (.lf 21295222 21295222)) (.spT (.spC (.spT (.lf 14939814 14939814) (.lf 16099163 16310852)) (.spT (.lf 14919428 14919428) (.lf 16075638 16287327))) (.lf 21259017 21259017))) (.spC (.spT (.lf 26354919 26354919) (.lf 31414616 31414616)) (.spT (.lf 26322544 26322544) (.lf 31386072 31386072)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222676439078690680297186394112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222599067826235344030005198848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222560382200007675896414601216, 0, true⟩) (by decide +kernel) c4_B0b_sub_151_p0 c4_B0b_sub_151_p1) c4_B0b_sub_151_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0b_sub_151_p3 c4_B0b_sub_151_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222753810331146016564367589376, 0, true⟩) (by decide +kernel) c4_B0b_sub_151_p5 c4_B0b_sub_151_p6) c4_B0b_sub_151_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222985924088512025365911175168, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222908552836056689098729979904, 0, true⟩) (by decide +kernel) c4_B0b_sub_151_p8 c4_B0b_sub_151_p9) c4_B0b_sub_151_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223063295340967361633092370432, 0, true⟩) (by decide +kernel) c4_B0b_sub_151_p11 c4_B0b_sub_151_p12) c4_B0b_sub_151_p13)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 191682370 191682370) (.lf 231203311 231203311)) (.spT (.lf 191288301 191288301) (.lf 230785906 230785906))) (.spC (.spT (.lf 270724251 270724251) (.lf 283562325 296907207)) (.spT (.lf 270283511 270283511) (.lf 283008221 296491629)))) (.spT (.spC (.spT (.lf 190974146 190974146) (.lf 230462560 230462560)) (.spT (.lf 190733609 190733609) (.lf 230225872 230225872))) (.spC (.spT (.lf 269950975 269950975) (.lf 282595343 296306575)) (.spT (.lf 269718134 269718134) (.lf 282181385 296030603))))) (.spC (.spT (.spC (.spT (.lf 190561094 190561094) (.lf 230069259 230069259)) (.spT (.lf 190451606 190451606) (.lf 229986855 229986855))) (.spC (.spT (.lf 269577425 269577425) (.lf 282044609 296046804)) (.spT (.lf 269522105 269522105) (.lf 282044609 295771100)))) (.spT (.spC (.spT (.lf 190400680 190400680) (.lf 229973411 229973411)) (.spT (.lf 190404311 190404311) (.lf 230024221 230024221))) (.spC (.spT (.lf 269546142 269546142) (.lf 282182327 295671836)) (.spT (.lf 269644132 269644132) (.lf 282458165 295809755)))))) (.spC (.spC (.spT (.spC (.spT (.lf 190458898 190458898) (.lf 230135057 230135057)) (.spT (.lf 190561197 190561197) (.lf 230302109 230302109))) (.spC (.spT (.lf 269811217 269811217) (.lf 282727073 295866802)) (.spT (.lf 270043021 270043021) (.lf 283141628 296004987)))) (.spT (.spC (.spT (.lf 190708279 190708279) (.lf 230521937 230521937)) (.spT (.lf 190897494 190897494) (.lf 230791430 230791430))) (.spC (.spT (.lf 270335594 270335594) (.lf 283417999 296187295)) (.spT (.lf 270685366 270685366) (.lf 283972091 296464341))))) (.spC (.spT (.spC (.spT (.lf 191126437 191126437) (.lf 231107768 231107768)) (.spT (.lf 191392929 191392929) (.lf 231468392 231468392))) (.spC (.spT (.lf 271089099 271089099) (.lf 284528087 296807476)) (.spT (.lf 271543855 271543855) (.lf 285223075 297363466)))) (.spT (.spC (.spT (.lf 191694983 191694983) (.lf 231870974 231870974)) (.spT (.lf 192030793 192030793) (.lf 232313396 232313396))) (.spC (.spT (.lf 272046966 272046966) (.lf 285641700 297671846)) (.spT (.lf 272595999 272595999) (.lf 286339408 298230012))))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 358368071 378113645) (.lf 433447343 461707061)) (.spT (.lf 358088882 377848831) (.lf 432176237 461197105))) (.spC (.spT (.lf 507255060 545787609) (.lf 543335964 587174528)) (.spT (.lf 505699286 543970033) (.lf 542805104 585316515)))) (.spT (.spC (.spT (.lf 356971435 378074698) (.lf 431758107 461342333)) (.spT (.lf 358092473 377647708) (.lf 432180571 460996818))) (.spC (.spT (.lf 505207605 543853780) (.lf 542277346 586219197)) (.spT (.lf 505454168 544097758) (.lf 542542000 586483852))))) (.spC (.spT (.spC (.spT (.lf 359128930 378165353) (.lf 433431467 461755707)) (.spT (.lf 360185192 378625191) (.lf 434706266 462461399))) (.spC (.spT (.lf 507168060 544360510) (.lf 544381649 586890326)) (.spT (.lf 508904087 546080420) (.lf 546245058 587688930)))) (.spT (.spC (.spT (.lf 360385517 379495755) (.lf 436830930 463741720)) (.spT (.lf 363542447 380680368) (.lf 438758125 465298006))) (.spC (.spT (.lf 511395798 547508973) (.lf 548919598 589321208)) (.spT (.lf 515223110 549162200) (.lf 551870779 591199232)))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.lf 686044385 755550917) (.lf 686044385 755550917)) (.lf 827984603 927062013)) (.spT (.spC (.lf 686379041 754031983) (.lf 686379041 754031983)) (.lf 826909232 924147478))) (.spC (.spT (.lf 961018617 1098780292) (.lf 1029375589 1187242257)) (.spT (.lf 964772596 1094924218) (.lf 1033396588 1181713384)))) (.spT (.spC (.spT (.spC (.lf 690038664 756503115) (.lf 690038664 756503115)) (.lf 831318132 926038476)) (.spT (.lf 696803749 759031274) (.lf 840970042 930228746))) (.spC (.spT (.lf 967557806 1098625578) (.lf 1101153653 1268656657)) (.spT (.lf 977992253 1101772978) (.lf 1115074849 1273637726))))) = true) ∧
    (evalC4Tree fn4_B0b_s1_1 ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.spC (.spT (.lf 1220293110 1449634280) (.lf 1285576280 1540026362)) (.lf 1291871952 1529953287)) (.spC (.lf 1531796256 1887633567) (.lf 1531796256 1887633567))) (.spT (.spC (.lf 1295619700 1530293029) (.lf 1304537436 1531566991)) (.spC (.lf 1549835074 1877213662) (.lf 1549835074 1877213662)))) (.spC (.spT (.spC (.lf 1756712645 2245476533) (.lf 1756712645 2245476533)) (.spC (.lf 1968101304 2602650474) (.lf 1968101304 2602650474))) (.spT (.lf 1777177004 2221088288) (.lf 2002557040 2564700474)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 3 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B0b_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15242653 15242653) (.lf 16380024 16604660)) (.spT (.lf 15231623 15231623) (.lf 16380024 16596662))) (.lf 21533012 21533012)) (.spT (.spC (.spT (.lf 15220623 15220623) (.lf 16372073 16589963)) (.spT (.lf 15209654 15209654) (.lf 16356100 16573990))) (.lf 21513236 21513236))) (.spC (.spT (.lf 26569715 26569715) (.lf 31606417 31606417)) (.spT (.lf 26551716 26551716) (.lf 31590196 31590196)))) (.spT (.spT (.spC (.spC (.spT (.lf 15198715 15198715) (.lf 16342584 16561916)) (.spT (.lf 15187806 15187806) (.lf 16334605 16553936))) (.spT (.lf 15171498 15171498) (.lf 16318668 16538000))) (.lf 21483822 21483822)) (.spT (.lf 26524990 26524990) (.lf 31566158 31566158)))) (.spT (.spC (.spT (.spC (.spT (.lf 15149858 15149858) (.lf 16300316 16516175)) (.spT (.lf 15128336 15128336) (.lf 16276450 16492309))) (.lf 21445069 21445069)) (.spT (.spC (.spT (.lf 15106932 15106932) (.lf 16260571 16476501)) (.spT (.lf 15085643 15085643) (.lf 16244691 16460622))) (.lf 21406839 21406839))) (.spC (.spT (.lf 26489857 26489857) (.lf 31534646 31534646)) (.spT (.lf 26455292 26455292) (.lf 31503745 31503745))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15064470 15064470) (.lf 16212897 16432224)) (.spT (.lf 15043412 15043412) (.lf 16197049 16408452))) (.lf 21369126 21369126)) (.spT (.spC (.spT (.lf 15022468 15022468) (.lf 16181239 16392743)) (.spT (.lf 15001637 15001637) (.lf 16157525 16369029))) (.lf 21331923 21331923))) (.spC (.spT (.lf 26421285 26421285) (.lf 31473444 31473444)) (.spT (.lf 26387830 26387830) (.lf 31443737 31443737)))) (.spT (.spC (.spT (.spC (.spT (.lf 14980918 14980918) (.lf 16138403 16350030)) (.spT (.lf 14960311 14960311) (.lf 16114832 16326459))) (.lf 21295222 21295222)) (.spT (.spC (.spT (.lf 14939814 14939814) (.lf 16099163 16310852)) (.spT (.lf 14919428 14919428) (.lf 16075638 16287327))) (.lf 21259017 21259017))) (.spC (.spT (.lf 26354919 26354919) (.lf 31414616 31414616)) (.spT (.lf 26322544 26322544) (.lf 31386072 31386072)))))) = true) :=
  ⟨c4_B0b_sub_146, c4_B0b_sub_147, c4_B0b_sub_148, c4_B0b_sub_149, c4_B0b_bot_s1_2, c4_B0b_sub_151⟩
