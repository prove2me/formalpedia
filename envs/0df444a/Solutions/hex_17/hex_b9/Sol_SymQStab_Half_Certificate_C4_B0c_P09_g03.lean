-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P09_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:06.271064+00:00
-- url     : https://prove2.me/submissions/64b47fb9-5fbb-4b5c-8f39-ec73a8879cc4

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

private theorem c4_B0c_sub_149_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 38315067 39154011) (.lf 38315067 39154011)) (.lf 49187211 49187211)) (.spT (.spC (.lf 38315067 39154011) (.spT (.lf 36161101 36161101) (.lf 38333776 39135303))) (.lf 49190092 49190092))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36151360 36151360) (.lf 38333758 39135344)) (.spT (.lf 36142056 36142056) (.lf 38333758 39116645))) (.lf 49195074 49195074)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36133185 36133185) (.lf 38333767 39114065)) (.spT (.lf 36124743 36124743) (.lf 38333767 39114065))) (.lf 49202113 49202113)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36116725 36116725) (.lf 38315067 39095355)) (.spT (.lf 36109127 36109127) (.lf 38315067 39095355))) (.lf 49211172 49211172)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36101945 36101945) (.lf 38315067 39085234)) (.spT (.lf 36095175 36095175) (.lf 38315067 39085234))) (.lf 49222210 49222210)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36088812 36088812) (.lf 38315058 39085235)) (.spT (.lf 36082854 36082854) (.lf 38296350 39066526))) (.lf 49235193 49235193)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36077294 36077294) (.lf 38296341 39063921)) (.spT (.lf 36072131 36072131) (.lf 38296341 39063921))) (.lf 49250083 49250083)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36067360 36067360) (.lf 38315040 39063903)) (.spT (.lf 36062978 36062978) (.lf 38315040 39063903))) (.lf 49266848 49266848)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36058980 36058980) (.lf 38304807 39061256)) (.spT (.lf 36055364 36055364) (.lf 38304807 39042570))) (.lf 49285453 49285453)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36052125 36052125) (.lf 38304816 39042569)) (.spT (.lf 36049261 36049261) (.lf 38304816 39042569))) (.lf 49305868 49305868)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36046768 36046768) (.lf 38304825 39042518)) (.spT (.lf 36044642 36044642) (.lf 38304825 39042518))) (.lf 49328062 49328062)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36042881 36042881) (.lf 38304816 39039883)) (.spT (.lf 36041481 36041481) (.lf 38323520 39039883))) (.lf 49352005 49352005)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p12 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36040439 36040439) (.lf 38323520 39034667)) (.spT (.lf 36039752 36039752) (.lf 38323520 39034667))) (.lf 49377668 49377668)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p13 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36039417 36039417) (.lf 38323520 39050757)) (.spT (.lf 36039431 36039431) (.lf 38342242 39050757))) (.lf 49405025 49405025)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_149_p14 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spT (.spC (.spT (.lf 36039791 36039791) (.lf 38342232 39050695)) (.spT (.lf 36040493 36040493) (.lf 38342232 39050695))) (.lf 49434049 49434049)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_149 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 38315067 39154011) (.lf 38315067 39154011)) (.lf 49187211 49187211)) (.spT (.spC (.lf 38315067 39154011) (.spT (.lf 36161101 36161101) (.lf 38333776 39135303))) (.lf 49190092 49190092))) (.spC (.spT (.spC (.spT (.lf 36151360 36151360) (.lf 38333758 39135344)) (.spT (.lf 36142056 36142056) (.lf 38333758 39116645))) (.lf 49195074 49195074)) (.spT (.spC (.spT (.lf 36133185 36133185) (.lf 38333767 39114065)) (.spT (.lf 36124743 36124743) (.lf 38333767 39114065))) (.lf 49202113 49202113)))) (.spC (.spC (.spT (.spC (.spT (.lf 36116725 36116725) (.lf 38315067 39095355)) (.spT (.lf 36109127 36109127) (.lf 38315067 39095355))) (.lf 49211172 49211172)) (.spT (.spC (.spT (.lf 36101945 36101945) (.lf 38315067 39085234)) (.spT (.lf 36095175 36095175) (.lf 38315067 39085234))) (.lf 49222210 49222210))) (.spC (.spT (.spC (.spT (.lf 36088812 36088812) (.lf 38315058 39085235)) (.spT (.lf 36082854 36082854) (.lf 38296350 39066526))) (.lf 49235193 49235193)) (.spT (.spC (.spT (.lf 36077294 36077294) (.lf 38296341 39063921)) (.spT (.lf 36072131 36072131) (.lf 38296341 39063921))) (.lf 49250083 49250083))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36067360 36067360) (.lf 38315040 39063903)) (.spT (.lf 36062978 36062978) (.lf 38315040 39063903))) (.lf 49266848 49266848)) (.spT (.spC (.spT (.lf 36058980 36058980) (.lf 38304807 39061256)) (.spT (.lf 36055364 36055364) (.lf 38304807 39042570))) (.lf 49285453 49285453))) (.spC (.spT (.spC (.spT (.lf 36052125 36052125) (.lf 38304816 39042569)) (.spT (.lf 36049261 36049261) (.lf 38304816 39042569))) (.lf 49305868 49305868)) (.spT (.spC (.spT (.lf 36046768 36046768) (.lf 38304825 39042518)) (.spT (.lf 36044642 36044642) (.lf 38304825 39042518))) (.lf 49328062 49328062)))) (.spC (.spC (.spT (.spC (.spT (.lf 36042881 36042881) (.lf 38304816 39039883)) (.spT (.lf 36041481 36041481) (.lf 38323520 39039883))) (.lf 49352005 49352005)) (.spT (.spC (.spT (.lf 36040439 36040439) (.lf 38323520 39034667)) (.spT (.lf 36039752 36039752) (.lf 38323520 39034667))) (.lf 49377668 49377668))) (.spC (.spT (.spC (.spT (.lf 36039417 36039417) (.lf 38323520 39050757)) (.spT (.lf 36039431 36039431) (.lf 38342242 39050757))) (.lf 49405025 49405025)) (.spT (.spC (.spT (.lf 36039791 36039791) (.lf 38342232 39050695)) (.spT (.lf 36040493 36040493) (.lf 38342232 39050695))) (.lf 49434049 49434049)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p1 c4_B0c_sub_149_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p3 c4_B0c_sub_149_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p5 c4_B0c_sub_149_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p7 c4_B0c_sub_149_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p9 c4_B0c_sub_149_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p11 c4_B0c_sub_149_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) c4_B0c_sub_149_p13 c4_B0c_sub_149_p14))))

private theorem c4_B0c_sub_150_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 59603156 59603156) (.lf 63780236 65481510)) (.spT (.lf 59590641 59590641) (.lf 63749093 65450367))) (.spT (.lf 59573480 59573480) (.lf 63749169 65450443))) (.lf 84926326 84926326)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59553546 59553546) (.lf 63780312 65445410)) (.spT (.lf 59536903 59536903) (.lf 63749230 65414328))) (.lf 84960929 84960929)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59523470 59523470) (.lf 63749260 65409280)) (.spT (.lf 59513168 59513168) (.lf 63749260 65378183))) (.lf 85011853 85011853)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59505923 59505923) (.lf 63749290 65373115)) (.spT (.lf 59501662 59501662) (.lf 63780403 65373115))) (.lf 85078336 85078336)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59500316 59500316) (.lf 63780130 65367727)) (.spT (.lf 59501819 59501819) (.lf 63811272 65398869))) (.lf 85159681 85159681)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59506108 59506108) (.lf 63811272 65393638)) (.spT (.lf 59513120 59513120) (.lf 63842445 65393638))) (.lf 85255244 85255244)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59522798 59522798) (.lf 63873603 65419347)) (.spT (.lf 59535083 59535083) (.lf 63904822 65419347))) (.lf 85364432 85364432)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59549924 59549924) (.lf 63916042 65430325)) (.spT (.lf 59567266 59567266) (.lf 63947221 65461504))) (.lf 85486700 85486700)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59587059 59587059) (.lf 63997831 65486562)) (.spT (.lf 59609256 59609256) (.lf 64029126 65517856))) (.lf 85621545 85621545)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59633810 59633810) (.lf 64071730 65543431)) (.spT (.lf 59660675 59660675) (.lf 64103015 65574716))) (.lf 85768500 85768500)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59689810 59689810) (.lf 64165708 65605634)) (.spT (.lf 59721171 59721171) (.lf 64197038 65636965))) (.lf 85927137 85927137)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59754721 59754721) (.lf 64259762 65694039)) (.spT (.lf 59790419 59790419) (.lf 64322546 65725432))) (.lf 86097059 86097059)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p12 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59828230 59828230) (.lf 64353342 65750641)) (.spT (.lf 59868117 59868117) (.lf 64416249 65813548))) (.lf 86277899 86277899)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p13 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59910046 59910046) (.lf 64458717 65839473)) (.spT (.lf 59953984 59953984) (.lf 64521604 65902360))) (.lf 86469318 86469318)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p14 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 59999899 59999899) (.lf 64584922 65939113)) (.spT (.lf 60047762 60047762) (.lf 64647993 66033719))) (.lf 86671004 86671004)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_150_p15 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 60097541 60097541) (.lf 64711187 66064866)) (.spT (.lf 60149209 60149209) (.lf 64774382 66128061))) (.lf 86882665 86882665)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_150 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59603156 59603156) (.lf 63780236 65481510)) (.spT (.lf 59590641 59590641) (.lf 63749093 65450367))) (.spT (.lf 59573480 59573480) (.lf 63749169 65450443))) (.lf 84926326 84926326)) (.spT (.spC (.spT (.lf 59553546 59553546) (.lf 63780312 65445410)) (.spT (.lf 59536903 59536903) (.lf 63749230 65414328))) (.lf 84960929 84960929))) (.spC (.spT (.spC (.spT (.lf 59523470 59523470) (.lf 63749260 65409280)) (.spT (.lf 59513168 59513168) (.lf 63749260 65378183))) (.lf 85011853 85011853)) (.spT (.spC (.spT (.lf 59505923 59505923) (.lf 63749290 65373115)) (.spT (.lf 59501662 59501662) (.lf 63780403 65373115))) (.lf 85078336 85078336)))) (.spC (.spC (.spT (.spC (.spT (.lf 59500316 59500316) (.lf 63780130 65367727)) (.spT (.lf 59501819 59501819) (.lf 63811272 65398869))) (.lf 85159681 85159681)) (.spT (.spC (.spT (.lf 59506108 59506108) (.lf 63811272 65393638)) (.spT (.lf 59513120 59513120) (.lf 63842445 65393638))) (.lf 85255244 85255244))) (.spC (.spT (.spC (.spT (.lf 59522798 59522798) (.lf 63873603 65419347)) (.spT (.lf 59535083 59535083) (.lf 63904822 65419347))) (.lf 85364432 85364432)) (.spT (.spC (.spT (.lf 59549924 59549924) (.lf 63916042 65430325)) (.spT (.lf 59567266 59567266) (.lf 63947221 65461504))) (.lf 85486700 85486700))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59587059 59587059) (.lf 63997831 65486562)) (.spT (.lf 59609256 59609256) (.lf 64029126 65517856))) (.lf 85621545 85621545)) (.spT (.spC (.spT (.lf 59633810 59633810) (.lf 64071730 65543431)) (.spT (.lf 59660675 59660675) (.lf 64103015 65574716))) (.lf 85768500 85768500))) (.spC (.spT (.spC (.spT (.lf 59689810 59689810) (.lf 64165708 65605634)) (.spT (.lf 59721171 59721171) (.lf 64197038 65636965))) (.lf 85927137 85927137)) (.spT (.spC (.spT (.lf 59754721 59754721) (.lf 64259762 65694039)) (.spT (.lf 59790419 59790419) (.lf 64322546 65725432))) (.lf 86097059 86097059)))) (.spC (.spC (.spT (.spC (.spT (.lf 59828230 59828230) (.lf 64353342 65750641)) (.spT (.lf 59868117 59868117) (.lf 64416249 65813548))) (.lf 86277899 86277899)) (.spT (.spC (.spT (.lf 59910046 59910046) (.lf 64458717 65839473)) (.spT (.lf 59953984 59953984) (.lf 64521604 65902360))) (.lf 86469318 86469318))) (.spC (.spT (.spC (.spT (.lf 59999899 59999899) (.lf 64584922 65939113)) (.spT (.lf 60047762 60047762) (.lf 64647993 66033719))) (.lf 86671004 86671004)) (.spT (.spC (.spT (.lf 60097541 60097541) (.lf 64711187 66064866)) (.spT (.lf 60149209 60149209) (.lf 64774382 66128061))) (.lf 86882665 86882665)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222831181583601352831548784640, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p0 c4_B0c_sub_150_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p2 c4_B0c_sub_150_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p4 c4_B0c_sub_150_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p6 c4_B0c_sub_150_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p8 c4_B0c_sub_150_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p10 c4_B0c_sub_150_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p12 c4_B0c_sub_150_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) c4_B0c_sub_150_p14 c4_B0c_sub_150_p15))))

private theorem c4_B0c_sub_151_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105199621 105199621) (.lf 113414916 117028388)) (.spT (.lf 105293818 105293818) (.lf 113581214 117139253))) (.spC (.lf 153103576 158633793) (.lf 153103576 158633793))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_151_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105406989 105406989) (.lf 113747701 117227731)) (.spT (.lf 105538266 105538266) (.lf 113914568 117394598))) (.spC (.lf 153627904 159031242) (.lf 153627904 159031242))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_151_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 105686853 105686853) (.lf 114153051 117527316)) (.spT (.lf 105852017 105852017) (.lf 114320349 117694614))) (.spC (.lf 154378814 159590923) (.lf 154378814 159590923))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_151_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106033083 106033083) (.lf 114655818 117915032)) (.spT (.lf 106229433 106229433) (.lf 114879755 118138969))) (.spC (.lf 155019201 160047647) (.lf 155246613 160199255))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_151_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106440492 106440492) (.lf 115173189 118316945)) (.spT (.lf 106665735 106665735) (.lf 115397917 118541673))) (.spC (.lf 155848988 160771799) (.lf 156153977 160848046))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_151_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 106904675 106904675) (.lf 115736659 118876721)) (.spT (.lf 107156863 107156863) (.lf 116075400 119102549))) (.spC (.lf 156723853 161462400) (.lf 157184354 161615900))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_151_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107421885 107421885) (.lf 128565872 128565872)) (.spT (.lf 107699360 107699360) (.lf 128929402 128929402))) (.spC (.spT (.lf 149709858 149709858) (.lf 157722603 162331856)) (.lf 158186039 162486334))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_151_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 107988935 107988935) (.lf 117027685 119962403)) (.spT (.lf 108290286 108290286) (.lf 117428858 120306265))) (.spC (.spT (.lf 150624799 150624799) (.lf 158846174 163322210)) (.lf 158923773 163632608))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_151 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105199621 105199621) (.lf 113414916 117028388)) (.spT (.lf 105293818 105293818) (.lf 113581214 117139253))) (.spC (.lf 153103576 158633793) (.lf 153103576 158633793))) (.spT (.spC (.spT (.lf 105406989 105406989) (.lf 113747701 117227731)) (.spT (.lf 105538266 105538266) (.lf 113914568 117394598))) (.spC (.lf 153627904 159031242) (.lf 153627904 159031242)))) (.spC (.spT (.spC (.spT (.lf 105686853 105686853) (.lf 114153051 117527316)) (.spT (.lf 105852017 105852017) (.lf 114320349 117694614))) (.spC (.lf 154378814 159590923) (.lf 154378814 159590923))) (.spT (.spC (.spT (.lf 106033083 106033083) (.lf 114655818 117915032)) (.spT (.lf 106229433 106229433) (.lf 114879755 118138969))) (.spC (.lf 155019201 160047647) (.lf 155246613 160199255))))) (.spC (.spC (.spT (.spC (.spT (.lf 106440492 106440492) (.lf 115173189 118316945)) (.spT (.lf 106665735 106665735) (.lf 115397917 118541673))) (.spC (.lf 155848988 160771799) (.lf 156153977 160848046))) (.spT (.spC (.spT (.lf 106904675 106904675) (.lf 115736659 118876721)) (.spT (.lf 107156863 107156863) (.lf 116075400 119102549))) (.spC (.lf 156723853 161462400) (.lf 157184354 161615900)))) (.spC (.spT (.spC (.spT (.lf 107421885 107421885) (.lf 128565872 128565872)) (.spT (.lf 107699360 107699360) (.lf 128929402 128929402))) (.spC (.spT (.lf 149709858 149709858) (.lf 157722603 162331856)) (.lf 158186039 162486334))) (.spT (.spC (.spT (.lf 107988935 107988935) (.lf 117027685 119962403)) (.spT (.lf 108290286 108290286) (.lf 117428858 120306265))) (.spC (.spT (.lf 150624799 150624799) (.lf 158846174 163322210)) (.lf 158923773 163632608)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩) (by decide +kernel) c4_B0c_sub_151_p0 c4_B0c_sub_151_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩) (by decide +kernel) c4_B0c_sub_151_p2 c4_B0c_sub_151_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) c4_B0c_sub_151_p4 c4_B0c_sub_151_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩) (by decide +kernel) c4_B0c_sub_151_p6 c4_B0c_sub_151_p7)))

private theorem c4_B0c_sub_152_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 196606680 196606680) (.lf 237212186 237212186)) (.spT (.lf 197392911 197392911) (.lf 238247354 238247354))) (.spC (.spT (.lf 277817692 277817692) (.lf 290306080 304609763)) (.spT (.lf 279101796 279101796) (.lf 291870689 305889898)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_152_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198294980 198294980) (.lf 239418346 239418346)) (.spT (.lf 199303779 199303779) (.lf 240714620 240714620))) (.spC (.spT (.lf 280541712 280541712) (.lf 293584242 307230619)) (.spT (.lf 282125462 282125462) (.lf 295311208 308957585)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_152_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200411634 200411634) (.lf 242127305 242127305)) (.spT (.lf 201612068 201612068) (.lf 243648925 243648925))) (.spC (.spT (.lf 283842977 283842977) (.lf 297326289 310310800)) (.spT (.lf 285685782 285685782) (.lf 299512512 312205527)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_152_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202899610 202899610) (.lf 245273176 245273176)) (.spT (.lf 204269647 204269647) (.lf 246994753 246994753))) (.spC (.spT (.lf 287646741 287646741) (.lf 301711632 314228784)) (.spT (.lf 289719860 289719860) (.lf 304225896 316299354)))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_152 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 196606680 196606680) (.lf 237212186 237212186)) (.spT (.lf 197392911 197392911) (.lf 238247354 238247354))) (.spC (.spT (.lf 277817692 277817692) (.lf 290306080 304609763)) (.spT (.lf 279101796 279101796) (.lf 291870689 305889898)))) (.spT (.spC (.spT (.lf 198294980 198294980) (.lf 239418346 239418346)) (.spT (.lf 199303779 199303779) (.lf 240714620 240714620))) (.spC (.spT (.lf 280541712 280541712) (.lf 293584242 307230619)) (.spT (.lf 282125462 282125462) (.lf 295311208 308957585))))) (.spC (.spT (.spC (.spT (.lf 200411634 200411634) (.lf 242127305 242127305)) (.spT (.lf 201612068 201612068) (.lf 243648925 243648925))) (.spC (.spT (.lf 283842977 283842977) (.lf 297326289 310310800)) (.spT (.lf 285685782 285685782) (.lf 299512512 312205527)))) (.spT (.spC (.spT (.lf 202899610 202899610) (.lf 245273176 245273176)) (.spT (.lf 204269647 204269647) (.lf 246994753 246994753))) (.spC (.spT (.lf 287646741 287646741) (.lf 301711632 314228784)) (.spT (.lf 289719860 289719860) (.lf 304225896 316299354)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B0c_sub_152_p0 c4_B0c_sub_152_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B0c_sub_152_p2 c4_B0c_sub_152_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 38315067 39154011) (.lf 38315067 39154011)) (.lf 49187211 49187211)) (.spT (.spC (.lf 38315067 39154011) (.spT (.lf 36161101 36161101) (.lf 38333776 39135303))) (.lf 49190092 49190092))) (.spC (.spT (.spC (.spT (.lf 36151360 36151360) (.lf 38333758 39135344)) (.spT (.lf 36142056 36142056) (.lf 38333758 39116645))) (.lf 49195074 49195074)) (.spT (.spC (.spT (.lf 36133185 36133185) (.lf 38333767 39114065)) (.spT (.lf 36124743 36124743) (.lf 38333767 39114065))) (.lf 49202113 49202113)))) (.spC (.spC (.spT (.spC (.spT (.lf 36116725 36116725) (.lf 38315067 39095355)) (.spT (.lf 36109127 36109127) (.lf 38315067 39095355))) (.lf 49211172 49211172)) (.spT (.spC (.spT (.lf 36101945 36101945) (.lf 38315067 39085234)) (.spT (.lf 36095175 36095175) (.lf 38315067 39085234))) (.lf 49222210 49222210))) (.spC (.spT (.spC (.spT (.lf 36088812 36088812) (.lf 38315058 39085235)) (.spT (.lf 36082854 36082854) (.lf 38296350 39066526))) (.lf 49235193 49235193)) (.spT (.spC (.spT (.lf 36077294 36077294) (.lf 38296341 39063921)) (.spT (.lf 36072131 36072131) (.lf 38296341 39063921))) (.lf 49250083 49250083))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 36067360 36067360) (.lf 38315040 39063903)) (.spT (.lf 36062978 36062978) (.lf 38315040 39063903))) (.lf 49266848 49266848)) (.spT (.spC (.spT (.lf 36058980 36058980) (.lf 38304807 39061256)) (.spT (.lf 36055364 36055364) (.lf 38304807 39042570))) (.lf 49285453 49285453))) (.spC (.spT (.spC (.spT (.lf 36052125 36052125) (.lf 38304816 39042569)) (.spT (.lf 36049261 36049261) (.lf 38304816 39042569))) (.lf 49305868 49305868)) (.spT (.spC (.spT (.lf 36046768 36046768) (.lf 38304825 39042518)) (.spT (.lf 36044642 36044642) (.lf 38304825 39042518))) (.lf 49328062 49328062)))) (.spC (.spC (.spT (.spC (.spT (.lf 36042881 36042881) (.lf 38304816 39039883)) (.spT (.lf 36041481 36041481) (.lf 38323520 39039883))) (.lf 49352005 49352005)) (.spT (.spC (.spT (.lf 36040439 36040439) (.lf 38323520 39034667)) (.spT (.lf 36039752 36039752) (.lf 38323520 39034667))) (.lf 49377668 49377668))) (.spC (.spT (.spC (.spT (.lf 36039417 36039417) (.lf 38323520 39050757)) (.spT (.lf 36039431 36039431) (.lf 38342242 39050757))) (.lf 49405025 49405025)) (.spT (.spC (.spT (.lf 36039791 36039791) (.lf 38342232 39050695)) (.spT (.lf 36040493 36040493) (.lf 38342232 39050695))) (.lf 49434049 49434049)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 59603156 59603156) (.lf 63780236 65481510)) (.spT (.lf 59590641 59590641) (.lf 63749093 65450367))) (.spT (.lf 59573480 59573480) (.lf 63749169 65450443))) (.lf 84926326 84926326)) (.spT (.spC (.spT (.lf 59553546 59553546) (.lf 63780312 65445410)) (.spT (.lf 59536903 59536903) (.lf 63749230 65414328))) (.lf 84960929 84960929))) (.spC (.spT (.spC (.spT (.lf 59523470 59523470) (.lf 63749260 65409280)) (.spT (.lf 59513168 59513168) (.lf 63749260 65378183))) (.lf 85011853 85011853)) (.spT (.spC (.spT (.lf 59505923 59505923) (.lf 63749290 65373115)) (.spT (.lf 59501662 59501662) (.lf 63780403 65373115))) (.lf 85078336 85078336)))) (.spC (.spC (.spT (.spC (.spT (.lf 59500316 59500316) (.lf 63780130 65367727)) (.spT (.lf 59501819 59501819) (.lf 63811272 65398869))) (.lf 85159681 85159681)) (.spT (.spC (.spT (.lf 59506108 59506108) (.lf 63811272 65393638)) (.spT (.lf 59513120 59513120) (.lf 63842445 65393638))) (.lf 85255244 85255244))) (.spC (.spT (.spC (.spT (.lf 59522798 59522798) (.lf 63873603 65419347)) (.spT (.lf 59535083 59535083) (.lf 63904822 65419347))) (.lf 85364432 85364432)) (.spT (.spC (.spT (.lf 59549924 59549924) (.lf 63916042 65430325)) (.spT (.lf 59567266 59567266) (.lf 63947221 65461504))) (.lf 85486700 85486700))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 59587059 59587059) (.lf 63997831 65486562)) (.spT (.lf 59609256 59609256) (.lf 64029126 65517856))) (.lf 85621545 85621545)) (.spT (.spC (.spT (.lf 59633810 59633810) (.lf 64071730 65543431)) (.spT (.lf 59660675 59660675) (.lf 64103015 65574716))) (.lf 85768500 85768500))) (.spC (.spT (.spC (.spT (.lf 59689810 59689810) (.lf 64165708 65605634)) (.spT (.lf 59721171 59721171) (.lf 64197038 65636965))) (.lf 85927137 85927137)) (.spT (.spC (.spT (.lf 59754721 59754721) (.lf 64259762 65694039)) (.spT (.lf 59790419 59790419) (.lf 64322546 65725432))) (.lf 86097059 86097059)))) (.spC (.spC (.spT (.spC (.spT (.lf 59828230 59828230) (.lf 64353342 65750641)) (.spT (.lf 59868117 59868117) (.lf 64416249 65813548))) (.lf 86277899 86277899)) (.spT (.spC (.spT (.lf 59910046 59910046) (.lf 64458717 65839473)) (.spT (.lf 59953984 59953984) (.lf 64521604 65902360))) (.lf 86469318 86469318))) (.spC (.spT (.spC (.spT (.lf 59999899 59999899) (.lf 64584922 65939113)) (.spT (.lf 60047762 60047762) (.lf 64647993 66033719))) (.lf 86671004 86671004)) (.spT (.spC (.spT (.lf 60097541 60097541) (.lf 64711187 66064866)) (.spT (.lf 60149209 60149209) (.lf 64774382 66128061))) (.lf 86882665 86882665)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 105199621 105199621) (.lf 113414916 117028388)) (.spT (.lf 105293818 105293818) (.lf 113581214 117139253))) (.spC (.lf 153103576 158633793) (.lf 153103576 158633793))) (.spT (.spC (.spT (.lf 105406989 105406989) (.lf 113747701 117227731)) (.spT (.lf 105538266 105538266) (.lf 113914568 117394598))) (.spC (.lf 153627904 159031242) (.lf 153627904 159031242)))) (.spC (.spT (.spC (.spT (.lf 105686853 105686853) (.lf 114153051 117527316)) (.spT (.lf 105852017 105852017) (.lf 114320349 117694614))) (.spC (.lf 154378814 159590923) (.lf 154378814 159590923))) (.spT (.spC (.spT (.lf 106033083 106033083) (.lf 114655818 117915032)) (.spT (.lf 106229433 106229433) (.lf 114879755 118138969))) (.spC (.lf 155019201 160047647) (.lf 155246613 160199255))))) (.spC (.spC (.spT (.spC (.spT (.lf 106440492 106440492) (.lf 115173189 118316945)) (.spT (.lf 106665735 106665735) (.lf 115397917 118541673))) (.spC (.lf 155848988 160771799) (.lf 156153977 160848046))) (.spT (.spC (.spT (.lf 106904675 106904675) (.lf 115736659 118876721)) (.spT (.lf 107156863 107156863) (.lf 116075400 119102549))) (.spC (.lf 156723853 161462400) (.lf 157184354 161615900)))) (.spC (.spT (.spC (.spT (.lf 107421885 107421885) (.lf 128565872 128565872)) (.spT (.lf 107699360 107699360) (.lf 128929402 128929402))) (.spC (.spT (.lf 149709858 149709858) (.lf 157722603 162331856)) (.lf 158186039 162486334))) (.spT (.spC (.spT (.lf 107988935 107988935) (.lf 117027685 119962403)) (.spT (.lf 108290286 108290286) (.lf 117428858 120306265))) (.spC (.spT (.lf 150624799 150624799) (.lf 158846174 163322210)) (.lf 158923773 163632608)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 196606680 196606680) (.lf 237212186 237212186)) (.spT (.lf 197392911 197392911) (.lf 238247354 238247354))) (.spC (.spT (.lf 277817692 277817692) (.lf 290306080 304609763)) (.spT (.lf 279101796 279101796) (.lf 291870689 305889898)))) (.spT (.spC (.spT (.lf 198294980 198294980) (.lf 239418346 239418346)) (.spT (.lf 199303779 199303779) (.lf 240714620 240714620))) (.spC (.spT (.lf 280541712 280541712) (.lf 293584242 307230619)) (.spT (.lf 282125462 282125462) (.lf 295311208 308957585))))) (.spC (.spT (.spC (.spT (.lf 200411634 200411634) (.lf 242127305 242127305)) (.spT (.lf 201612068 201612068) (.lf 243648925 243648925))) (.spC (.spT (.lf 283842977 283842977) (.lf 297326289 310310800)) (.spT (.lf 285685782 285685782) (.lf 299512512 312205527)))) (.spT (.spC (.spT (.lf 202899610 202899610) (.lf 245273176 245273176)) (.spT (.lf 204269647 204269647) (.lf 246994753 246994753))) (.spC (.spT (.lf 287646741 287646741) (.lf 301711632 314228784)) (.spT (.lf 289719860 289719860) (.lf 304225896 316299354)))))) = true) :=
  ⟨c4_B0c_sub_149, c4_B0c_sub_150, c4_B0c_sub_151, c4_B0c_sub_152⟩
