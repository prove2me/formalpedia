-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P07_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:32:18.241179+00:00
-- url     : https://prove2.me/submissions/a9e2be68-077a-4320-961d-d1f8ae90c453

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

private theorem c4_B0c_sub_115_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14709887 14709887) (.lf 15730790 16155682)) (.spT (.lf 14692800 14692800) (.lf 15715413 16140305))) (.lf 20902787 20902787)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14675775 14675775) (.lf 15698122 16129624)) (.spT (.lf 14658811 14658811) (.lf 15675194 16106696))) (.lf 20868590 20868590)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25863947 25863947) (.lf 27920294 28742132)) (.spT (.lf 25829634 25829634) (.lf 27893068 28701293))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14641910 14641910) (.lf 15652258 16089524)) (.spT (.lf 14625070 14625070) (.lf 15637003 16074268))) (.lf 20834673 20834673)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14608291 14608291) (.lf 15629296 16059038)) (.spT (.lf 14591572 14591572) (.lf 15606447 16036188))) (.lf 20801034 20801034)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩ ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25795626 25795626) (.lf 27852229 28662437)) (.spT (.lf 25761921 25761921) (.lf 27825070 28635277))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14574914 14574914) (.lf 15589989 16021791)) (.spT (.lf 14558316 14558316) (.lf 15574786 16006588))) (.lf 20767668 20767668)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14541778 14541778) (.lf 15559629 15983981)) (.spT (.lf 14525299 14525299) (.lf 15544456 15968808))) (.lf 20734575 20734575)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩ ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25728517 25728517) (.lf 27797897 28594090)) (.spT (.lf 25695409 25695409) (.lf 27757276 28567010))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14508879 14508879) (.lf 15521652 15952490)) (.spT (.lf 14492519 14492519) (.lf 15514081 15937347))) (.lf 20701750 20701750)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14476217 14476217) (.lf 15498960 15921146)) (.spT (.lf 14459973 14459973) (.lf 15483839 15906025))) (.lf 20669191 20669191)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_115_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25662596 25662596) (.lf 27738225 28533887)) (.spT (.lf 25630073 25630073) (.lf 27711137 28506799))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_115 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14709887 14709887) (.lf 15730790 16155682)) (.spT (.lf 14692800 14692800) (.lf 15715413 16140305))) (.lf 20902787 20902787)) (.spT (.spC (.spT (.lf 14675775 14675775) (.lf 15698122 16129624)) (.spT (.lf 14658811 14658811) (.lf 15675194 16106696))) (.lf 20868590 20868590))) (.spC (.spT (.lf 25863947 25863947) (.lf 27920294 28742132)) (.spT (.lf 25829634 25829634) (.lf 27893068 28701293)))) (.spT (.spC (.spT (.spC (.spT (.lf 14641910 14641910) (.lf 15652258 16089524)) (.spT (.lf 14625070 14625070) (.lf 15637003 16074268))) (.lf 20834673 20834673)) (.spT (.spC (.spT (.lf 14608291 14608291) (.lf 15629296 16059038)) (.spT (.lf 14591572 14591572) (.lf 15606447 16036188))) (.lf 20801034 20801034))) (.spC (.spT (.lf 25795626 25795626) (.lf 27852229 28662437)) (.spT (.lf 25761921 25761921) (.lf 27825070 28635277))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14574914 14574914) (.lf 15589989 16021791)) (.spT (.lf 14558316 14558316) (.lf 15574786 16006588))) (.lf 20767668 20767668)) (.spT (.spC (.spT (.lf 14541778 14541778) (.lf 15559629 15983981)) (.spT (.lf 14525299 14525299) (.lf 15544456 15968808))) (.lf 20734575 20734575))) (.spC (.spT (.lf 25728517 25728517) (.lf 27797897 28594090)) (.spT (.lf 25695409 25695409) (.lf 27757276 28567010)))) (.spT (.spC (.spT (.spC (.spT (.lf 14508879 14508879) (.lf 15521652 15952490)) (.spT (.lf 14492519 14492519) (.lf 15514081 15937347))) (.lf 20701750 20701750)) (.spT (.spC (.spT (.lf 14476217 14476217) (.lf 15498960 15921146)) (.spT (.lf 14459973 14459973) (.lf 15483839 15906025))) (.lf 20669191 20669191))) (.spC (.spT (.lf 25662596 25662596) (.lf 27738225 28533887)) (.spT (.lf 25630073 25630073) (.lf 27711137 28506799)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218343648941191849335039459328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218266277688736513067858264064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218227592062508844934267666432, 0, true⟩) (by decide +kernel) c4_B0c_sub_115_p0 c4_B0c_sub_115_p1) c4_B0c_sub_115_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218304963314964181201448861696, 0, true⟩) (by decide +kernel) c4_B0c_sub_115_p3 c4_B0c_sub_115_p4) c4_B0c_sub_115_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218421020193647185602220654592, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218382334567419517468630056960, 0, true⟩) (by decide +kernel) c4_B0c_sub_115_p6 c4_B0c_sub_115_p7) c4_B0c_sub_115_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218459705819874853735811252224, 0, true⟩) (by decide +kernel) c4_B0c_sub_115_p9 c4_B0c_sub_115_p10) c4_B0c_sub_115_p11)))

private theorem c4_B0c_sub_116_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14443787 14443787) (.lf 15468635 15889157)) (.spT (.lf 14427658 14427658) (.lf 15453544 15874066))) (.lf 20636895 20636895)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14411587 14411587) (.lf 15430936 15851595)) (.spT (.lf 14395573 14395573) (.lf 15415874 15836533))) (.lf 20604860 20604860)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25597838 25597838) (.lf 27670462 28468210)) (.spT (.lf 25565889 25565889) (.lf 27629949 28427697))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14379616 14379616) (.lf 15400820 15821963)) (.spT (.lf 14363715 14363715) (.lf 15385787 15806931))) (.lf 20573082 20573082)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14347871 14347871) (.lf 15370762 15790776)) (.spT (.lf 14332082 14332082) (.lf 15363253 15775758))) (.lf 20541560 20541560)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩ ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25534221 25534221) (.lf 27602973 28400320)) (.spT (.lf 25502833 25502833) (.lf 27576030 28359906))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14316349 14316349) (.lf 15341733 15763018)) (.spT (.lf 14300672 14300672) (.lf 15326766 15740566))) (.lf 20510291 20510291)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14285049 14285049) (.lf 15304496 15719620)) (.spT (.lf 14269482 14269482) (.lf 15297031 15704688))) (.lf 20479273 20479273)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩ ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25471722 25471722) (.lf 27549310 28332736)) (.spT (.lf 25440884 25440884) (.lf 27522446 28305872))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14253969 14253969) (.lf 15283740 15695024)) (.spT (.lf 14238510 14238510) (.lf 15268836 15680121))) (.lf 20448502 20448502)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14223105 14223105) (.lf 15251178 15657876)) (.spT (.lf 14207754 14207754) (.lf 15236270 15642968))) (.lf 20417976 20417976)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_116_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25410317 25410317) (.lf 27482084 28267492)) (.spT (.lf 25380019 25380019) (.lf 27455285 28227294))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_116 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14443787 14443787) (.lf 15468635 15889157)) (.spT (.lf 14427658 14427658) (.lf 15453544 15874066))) (.lf 20636895 20636895)) (.spT (.spC (.spT (.lf 14411587 14411587) (.lf 15430936 15851595)) (.spT (.lf 14395573 14395573) (.lf 15415874 15836533))) (.lf 20604860 20604860))) (.spC (.spT (.lf 25597838 25597838) (.lf 27670462 28468210)) (.spT (.lf 25565889 25565889) (.lf 27629949 28427697)))) (.spT (.spC (.spT (.spC (.spT (.lf 14379616 14379616) (.lf 15400820 15821963)) (.spT (.lf 14363715 14363715) (.lf 15385787 15806931))) (.lf 20573082 20573082)) (.spT (.spC (.spT (.lf 14347871 14347871) (.lf 15370762 15790776)) (.spT (.lf 14332082 14332082) (.lf 15363253 15775758))) (.lf 20541560 20541560))) (.spC (.spT (.lf 25534221 25534221) (.lf 27602973 28400320)) (.spT (.lf 25502833 25502833) (.lf 27576030 28359906))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14316349 14316349) (.lf 15341733 15763018)) (.spT (.lf 14300672 14300672) (.lf 15326766 15740566))) (.lf 20510291 20510291)) (.spT (.spC (.spT (.lf 14285049 14285049) (.lf 15304496 15719620)) (.spT (.lf 14269482 14269482) (.lf 15297031 15704688))) (.lf 20479273 20479273))) (.spC (.spT (.lf 25471722 25471722) (.lf 27549310 28332736)) (.spT (.lf 25440884 25440884) (.lf 27522446 28305872)))) (.spT (.spC (.spT (.spC (.spT (.lf 14253969 14253969) (.lf 15283740 15695024)) (.spT (.lf 14238510 14238510) (.lf 15268836 15680121))) (.lf 20448502 20448502)) (.spT (.spC (.spT (.lf 14223105 14223105) (.lf 15251178 15657876)) (.spT (.lf 14207754 14207754) (.lf 15236270 15642968))) (.lf 20417976 20417976))) (.spC (.spT (.lf 25410317 25410317) (.lf 27482084 28267492)) (.spT (.lf 25380019 25380019) (.lf 27455285 28227294)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218653133951013194403764240384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218575762698557858136583045120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218537077072330190002992447488, 0, true⟩) (by decide +kernel) c4_B0c_sub_116_p0 c4_B0c_sub_116_p1) c4_B0c_sub_116_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218614448324785526270173642752, 0, true⟩) (by decide +kernel) c4_B0c_sub_116_p3 c4_B0c_sub_116_p4) c4_B0c_sub_116_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218730505203468530670945435648, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218691819577240862537354838016, 0, true⟩) (by decide +kernel) c4_B0c_sub_116_p6 c4_B0c_sub_116_p7) c4_B0c_sub_116_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218769190829696198804536033280, 0, true⟩) (by decide +kernel) c4_B0c_sub_116_p9 c4_B0c_sub_116_p10) c4_B0c_sub_116_p11)))

private theorem c4_B0c_sub_117_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14192456 14192456) (.lf 15219691 15630471)) (.spT (.lf 14177211 14177211) (.lf 15204835 15615615))) (.lf 20387694 20387694)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14162020 14162020) (.lf 15189946 15599597)) (.spT (.lf 14146881 14146881) (.lf 15182530 15584763))) (.lf 20357652 20357652)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25349987 25349987) (.lf 27420386 28205443)) (.spT (.lf 25320218 25320218) (.lf 27407023 28178717))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14131794 14131794) (.lf 15161279 15563399)) (.spT (.lf 14116760 14116760) (.lf 15146501 15548621))) (.lf 20327848 20327848)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14101778 14101778) (.lf 15131753 15533998)) (.spT (.lf 14086847 14086847) (.lf 15117005 15519249))) (.lf 20298280 20298280)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩ ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25290709 25290709) (.lf 27374595 28138295)) (.spT (.lf 25261459 25261459) (.lf 27347849 28111549))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14071967 14071967) (.lf 15106995 15503804)) (.spT (.lf 14057139 14057139) (.lf 15092234 15489044))) (.lf 20268946 20268946)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14042362 14042362) (.lf 15077546 15474489)) (.spT (.lf 14027635 14027635) (.lf 15062815 15459758))) (.lf 20239843 20239843)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩ ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25232464 25232464) (.lf 27321136 28084427)) (.spT (.lf 25203723 25203723) (.lf 27294455 28057746))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14012958 14012958) (.lf 15043350 15444433)) (.spT (.lf 13998332 13998332) (.lf 15036011 15429757))) (.lf 20210969 20210969)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13983756 13983756) (.lf 15021324 15415180)) (.spT (.lf 13969229 13969229) (.lf 15006669 15400526))) (.lf 20182322 20182322)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_117_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25175232 25175232) (.lf 27267826 28026041)) (.spT (.lf 25146990 25146990) (.lf 27241197 27999413))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_117 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14192456 14192456) (.lf 15219691 15630471)) (.spT (.lf 14177211 14177211) (.lf 15204835 15615615))) (.lf 20387694 20387694)) (.spT (.spC (.spT (.lf 14162020 14162020) (.lf 15189946 15599597)) (.spT (.lf 14146881 14146881) (.lf 15182530 15584763))) (.lf 20357652 20357652))) (.spC (.spT (.lf 25349987 25349987) (.lf 27420386 28205443)) (.spT (.lf 25320218 25320218) (.lf 27407023 28178717)))) (.spT (.spC (.spT (.spC (.spT (.lf 14131794 14131794) (.lf 15161279 15563399)) (.spT (.lf 14116760 14116760) (.lf 15146501 15548621))) (.lf 20327848 20327848)) (.spT (.spC (.spT (.lf 14101778 14101778) (.lf 15131753 15533998)) (.spT (.lf 14086847 14086847) (.lf 15117005 15519249))) (.lf 20298280 20298280))) (.spC (.spT (.lf 25290709 25290709) (.lf 27374595 28138295)) (.spT (.lf 25261459 25261459) (.lf 27347849 28111549))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14071967 14071967) (.lf 15106995 15503804)) (.spT (.lf 14057139 14057139) (.lf 15092234 15489044))) (.lf 20268946 20268946)) (.spT (.spC (.spT (.lf 14042362 14042362) (.lf 15077546 15474489)) (.spT (.lf 14027635 14027635) (.lf 15062815 15459758))) (.lf 20239843 20239843))) (.spC (.spT (.lf 25232464 25232464) (.lf 27321136 28084427)) (.spT (.lf 25203723 25203723) (.lf 27294455 28057746)))) (.spT (.spC (.spT (.spC (.spT (.lf 14012958 14012958) (.lf 15043350 15444433)) (.spT (.lf 13998332 13998332) (.lf 15036011 15429757))) (.lf 20210969 20210969)) (.spT (.spC (.spT (.lf 13983756 13983756) (.lf 15021324 15415180)) (.spT (.lf 13969229 13969229) (.lf 15006669 15400526))) (.lf 20182322 20182322))) (.spC (.spT (.lf 25175232 25175232) (.lf 27267826 28026041)) (.spT (.lf 25146990 25146990) (.lf 27241197 27999413)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218962618960834539472489021440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218885247708379203205307826176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218846562082151535071717228544, 0, true⟩) (by decide +kernel) c4_B0c_sub_117_p0 c4_B0c_sub_117_p1) c4_B0c_sub_117_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423218923933334606871338898423808, 0, true⟩) (by decide +kernel) c4_B0c_sub_117_p3 c4_B0c_sub_117_p4) c4_B0c_sub_117_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219039990213289875739670216704, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219001304587062207606079619072, 0, true⟩) (by decide +kernel) c4_B0c_sub_117_p6 c4_B0c_sub_117_p7) c4_B0c_sub_117_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219078675839517543873260814336, 0, true⟩) (by decide +kernel) c4_B0c_sub_117_p9 c4_B0c_sub_117_p10) c4_B0c_sub_117_p11)))

private theorem c4_B0c_sub_118_p0 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13954752 13954752) (.lf 14992099 15385288)) (.spT (.lf 13940324 13940324) (.lf 14977472 15370662))) (.lf 20153899 20153899)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p1 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13925945 13925945) (.lf 14962846 15354898)) (.spT (.lf 13911614 13911614) (.lf 14948234 15340286))) (.lf 20125700 20125700)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p2 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25118993 25118993) (.lf 27214748 27962972)) (.spT (.lf 25091240 25091240) (.lf 27188197 27936421))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p3 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13897333 13897333) (.lf 14932698 15326452)) (.spT (.lf 13883099 13883099) (.lf 14925407 15311869))) (.lf 20097720 20097720)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p4 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13868913 13868913) (.lf 14910867 15296252)) (.spT (.lf 13854775 13854775) (.lf 14896305 15281690))) (.lf 20069960 20069960)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p5 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩ ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25063729 25063729) (.lf 27152085 27909498)) (.spT (.lf 25036456 25036456) (.lf 27125556 27882969))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p6 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13840685 13840685) (.lf 14881811 15266465)) (.spT (.lf 13826642 13826642) (.lf 14867278 15259198))) (.lf 20042415 20042415)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p7 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13812646 13812646) (.lf 14852774 15236312)) (.spT (.lf 13798697 13798697) (.lf 14838255 15221794))) (.lf 20015085 20015085)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p8 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩ ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25009421 25009421) (.lf 27108673 27845327)) (.spT (.lf 24982620 24982620) (.lf 27082252 27818906))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p9 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13784795 13784795) (.lf 14824663 15207565)) (.spT (.lf 13770939 13770939) (.lf 14817418 15200319))) (.lf 19987967 19987967)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p10 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13757130 13757130) (.lf 14802894 15185895)) (.spT (.lf 13743366 13743366) (.lf 14788424 15171425))) (.lf 19961059 19961059)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_118_p11 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24956051 24956051) (.lf 27055778 27792146)) (.spT (.lf 24929713 24929713) (.lf 27029408 27765775))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_118 :
    evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13954752 13954752) (.lf 14992099 15385288)) (.spT (.lf 13940324 13940324) (.lf 14977472 15370662))) (.lf 20153899 20153899)) (.spT (.spC (.spT (.lf 13925945 13925945) (.lf 14962846 15354898)) (.spT (.lf 13911614 13911614) (.lf 14948234 15340286))) (.lf 20125700 20125700))) (.spC (.spT (.lf 25118993 25118993) (.lf 27214748 27962972)) (.spT (.lf 25091240 25091240) (.lf 27188197 27936421)))) (.spT (.spC (.spT (.spC (.spT (.lf 13897333 13897333) (.lf 14932698 15326452)) (.spT (.lf 13883099 13883099) (.lf 14925407 15311869))) (.lf 20097720 20097720)) (.spT (.spC (.spT (.lf 13868913 13868913) (.lf 14910867 15296252)) (.spT (.lf 13854775 13854775) (.lf 14896305 15281690))) (.lf 20069960 20069960))) (.spC (.spT (.lf 25063729 25063729) (.lf 27152085 27909498)) (.spT (.lf 25036456 25036456) (.lf 27125556 27882969))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13840685 13840685) (.lf 14881811 15266465)) (.spT (.lf 13826642 13826642) (.lf 14867278 15259198))) (.lf 20042415 20042415)) (.spT (.spC (.spT (.lf 13812646 13812646) (.lf 14852774 15236312)) (.spT (.lf 13798697 13798697) (.lf 14838255 15221794))) (.lf 20015085 20015085))) (.spC (.spT (.lf 25009421 25009421) (.lf 27108673 27845327)) (.spT (.lf 24982620 24982620) (.lf 27082252 27818906)))) (.spT (.spC (.spT (.spC (.spT (.lf 13784795 13784795) (.lf 14824663 15207565)) (.spT (.lf 13770939 13770939) (.lf 14817418 15200319))) (.lf 19987967 19987967)) (.spT (.spC (.spT (.lf 13757130 13757130) (.lf 14802894 15185895)) (.spT (.lf 13743366 13743366) (.lf 14788424 15171425))) (.lf 19961059 19961059))) (.spC (.spT (.lf 24956051 24956051) (.lf 27055778 27792146)) (.spT (.lf 24929713 24929713) (.lf 27029408 27765775)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219272103970655884541213802496, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219194732718200548274032607232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219156047091972880140442009600, 0, true⟩) (by decide +kernel) c4_B0c_sub_118_p0 c4_B0c_sub_118_p1) c4_B0c_sub_118_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219233418344428216407623204864, 0, true⟩) (by decide +kernel) c4_B0c_sub_118_p3 c4_B0c_sub_118_p4) c4_B0c_sub_118_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219349475223111220808394997760, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219310789596883552674804400128, 0, true⟩) (by decide +kernel) c4_B0c_sub_118_p6 c4_B0c_sub_118_p7) c4_B0c_sub_118_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423219388160849338888941985595392, 0, true⟩) (by decide +kernel) c4_B0c_sub_118_p9 c4_B0c_sub_118_p10) c4_B0c_sub_118_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218188906436281176800677068800, 0, true⟩ ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14709887 14709887) (.lf 15730790 16155682)) (.spT (.lf 14692800 14692800) (.lf 15715413 16140305))) (.lf 20902787 20902787)) (.spT (.spC (.spT (.lf 14675775 14675775) (.lf 15698122 16129624)) (.spT (.lf 14658811 14658811) (.lf 15675194 16106696))) (.lf 20868590 20868590))) (.spC (.spT (.lf 25863947 25863947) (.lf 27920294 28742132)) (.spT (.lf 25829634 25829634) (.lf 27893068 28701293)))) (.spT (.spC (.spT (.spC (.spT (.lf 14641910 14641910) (.lf 15652258 16089524)) (.spT (.lf 14625070 14625070) (.lf 15637003 16074268))) (.lf 20834673 20834673)) (.spT (.spC (.spT (.lf 14608291 14608291) (.lf 15629296 16059038)) (.spT (.lf 14591572 14591572) (.lf 15606447 16036188))) (.lf 20801034 20801034))) (.spC (.spT (.lf 25795626 25795626) (.lf 27852229 28662437)) (.spT (.lf 25761921 25761921) (.lf 27825070 28635277))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14574914 14574914) (.lf 15589989 16021791)) (.spT (.lf 14558316 14558316) (.lf 15574786 16006588))) (.lf 20767668 20767668)) (.spT (.spC (.spT (.lf 14541778 14541778) (.lf 15559629 15983981)) (.spT (.lf 14525299 14525299) (.lf 15544456 15968808))) (.lf 20734575 20734575))) (.spC (.spT (.lf 25728517 25728517) (.lf 27797897 28594090)) (.spT (.lf 25695409 25695409) (.lf 27757276 28567010)))) (.spT (.spC (.spT (.spC (.spT (.lf 14508879 14508879) (.lf 15521652 15952490)) (.spT (.lf 14492519 14492519) (.lf 15514081 15937347))) (.lf 20701750 20701750)) (.spT (.spC (.spT (.lf 14476217 14476217) (.lf 15498960 15921146)) (.spT (.lf 14459973 14459973) (.lf 15483839 15906025))) (.lf 20669191 20669191))) (.spC (.spT (.lf 25662596 25662596) (.lf 27738225 28533887)) (.spT (.lf 25630073 25630073) (.lf 27711137 28506799)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218498391446102521869401849856, 0, true⟩ ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14443787 14443787) (.lf 15468635 15889157)) (.spT (.lf 14427658 14427658) (.lf 15453544 15874066))) (.lf 20636895 20636895)) (.spT (.spC (.spT (.lf 14411587 14411587) (.lf 15430936 15851595)) (.spT (.lf 14395573 14395573) (.lf 15415874 15836533))) (.lf 20604860 20604860))) (.spC (.spT (.lf 25597838 25597838) (.lf 27670462 28468210)) (.spT (.lf 25565889 25565889) (.lf 27629949 28427697)))) (.spT (.spC (.spT (.spC (.spT (.lf 14379616 14379616) (.lf 15400820 15821963)) (.spT (.lf 14363715 14363715) (.lf 15385787 15806931))) (.lf 20573082 20573082)) (.spT (.spC (.spT (.lf 14347871 14347871) (.lf 15370762 15790776)) (.spT (.lf 14332082 14332082) (.lf 15363253 15775758))) (.lf 20541560 20541560))) (.spC (.spT (.lf 25534221 25534221) (.lf 27602973 28400320)) (.spT (.lf 25502833 25502833) (.lf 27576030 28359906))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14316349 14316349) (.lf 15341733 15763018)) (.spT (.lf 14300672 14300672) (.lf 15326766 15740566))) (.lf 20510291 20510291)) (.spT (.spC (.spT (.lf 14285049 14285049) (.lf 15304496 15719620)) (.spT (.lf 14269482 14269482) (.lf 15297031 15704688))) (.lf 20479273 20479273))) (.spC (.spT (.lf 25471722 25471722) (.lf 27549310 28332736)) (.spT (.lf 25440884 25440884) (.lf 27522446 28305872)))) (.spT (.spC (.spT (.spC (.spT (.lf 14253969 14253969) (.lf 15283740 15695024)) (.spT (.lf 14238510 14238510) (.lf 15268836 15680121))) (.lf 20448502 20448502)) (.spT (.spC (.spT (.lf 14223105 14223105) (.lf 15251178 15657876)) (.spT (.lf 14207754 14207754) (.lf 15236270 15642968))) (.lf 20417976 20417976))) (.spC (.spT (.lf 25410317 25410317) (.lf 27482084 28267492)) (.spT (.lf 25380019 25380019) (.lf 27455285 28227294)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423218807876455923866938126630912, 0, true⟩ ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14192456 14192456) (.lf 15219691 15630471)) (.spT (.lf 14177211 14177211) (.lf 15204835 15615615))) (.lf 20387694 20387694)) (.spT (.spC (.spT (.lf 14162020 14162020) (.lf 15189946 15599597)) (.spT (.lf 14146881 14146881) (.lf 15182530 15584763))) (.lf 20357652 20357652))) (.spC (.spT (.lf 25349987 25349987) (.lf 27420386 28205443)) (.spT (.lf 25320218 25320218) (.lf 27407023 28178717)))) (.spT (.spC (.spT (.spC (.spT (.lf 14131794 14131794) (.lf 15161279 15563399)) (.spT (.lf 14116760 14116760) (.lf 15146501 15548621))) (.lf 20327848 20327848)) (.spT (.spC (.spT (.lf 14101778 14101778) (.lf 15131753 15533998)) (.spT (.lf 14086847 14086847) (.lf 15117005 15519249))) (.lf 20298280 20298280))) (.spC (.spT (.lf 25290709 25290709) (.lf 27374595 28138295)) (.spT (.lf 25261459 25261459) (.lf 27347849 28111549))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14071967 14071967) (.lf 15106995 15503804)) (.spT (.lf 14057139 14057139) (.lf 15092234 15489044))) (.lf 20268946 20268946)) (.spT (.spC (.spT (.lf 14042362 14042362) (.lf 15077546 15474489)) (.spT (.lf 14027635 14027635) (.lf 15062815 15459758))) (.lf 20239843 20239843))) (.spC (.spT (.lf 25232464 25232464) (.lf 27321136 28084427)) (.spT (.lf 25203723 25203723) (.lf 27294455 28057746)))) (.spT (.spC (.spT (.spC (.spT (.lf 14012958 14012958) (.lf 15043350 15444433)) (.spT (.lf 13998332 13998332) (.lf 15036011 15429757))) (.lf 20210969 20210969)) (.spT (.spC (.spT (.lf 13983756 13983756) (.lf 15021324 15415180)) (.spT (.lf 13969229 13969229) (.lf 15006669 15400526))) (.lf 20182322 20182322))) (.spC (.spT (.lf 25175232 25175232) (.lf 27267826 28026041)) (.spT (.lf 25146990 25146990) (.lf 27241197 27999413)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_1 ⟨6277101735386680763835789423219117361465745212006851411968, 0, true⟩ ⟨6277101735386680763835789423219426846475566557075576193024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13954752 13954752) (.lf 14992099 15385288)) (.spT (.lf 13940324 13940324) (.lf 14977472 15370662))) (.lf 20153899 20153899)) (.spT (.spC (.spT (.lf 13925945 13925945) (.lf 14962846 15354898)) (.spT (.lf 13911614 13911614) (.lf 14948234 15340286))) (.lf 20125700 20125700))) (.spC (.spT (.lf 25118993 25118993) (.lf 27214748 27962972)) (.spT (.lf 25091240 25091240) (.lf 27188197 27936421)))) (.spT (.spC (.spT (.spC (.spT (.lf 13897333 13897333) (.lf 14932698 15326452)) (.spT (.lf 13883099 13883099) (.lf 14925407 15311869))) (.lf 20097720 20097720)) (.spT (.spC (.spT (.lf 13868913 13868913) (.lf 14910867 15296252)) (.spT (.lf 13854775 13854775) (.lf 14896305 15281690))) (.lf 20069960 20069960))) (.spC (.spT (.lf 25063729 25063729) (.lf 27152085 27909498)) (.spT (.lf 25036456 25036456) (.lf 27125556 27882969))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13840685 13840685) (.lf 14881811 15266465)) (.spT (.lf 13826642 13826642) (.lf 14867278 15259198))) (.lf 20042415 20042415)) (.spT (.spC (.spT (.lf 13812646 13812646) (.lf 14852774 15236312)) (.spT (.lf 13798697 13798697) (.lf 14838255 15221794))) (.lf 20015085 20015085))) (.spC (.spT (.lf 25009421 25009421) (.lf 27108673 27845327)) (.spT (.lf 24982620 24982620) (.lf 27082252 27818906)))) (.spT (.spC (.spT (.spC (.spT (.lf 13784795 13784795) (.lf 14824663 15207565)) (.spT (.lf 13770939 13770939) (.lf 14817418 15200319))) (.lf 19987967 19987967)) (.spT (.spC (.spT (.lf 13757130 13757130) (.lf 14802894 15185895)) (.spT (.lf 13743366 13743366) (.lf 14788424 15171425))) (.lf 19961059 19961059))) (.spC (.spT (.lf 24956051 24956051) (.lf 27055778 27792146)) (.spT (.lf 24929713 24929713) (.lf 27029408 27765775)))))) = true) :=
  ⟨c4_B0c_sub_115, c4_B0c_sub_116, c4_B0c_sub_117, c4_B0c_sub_118⟩
