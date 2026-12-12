-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:44:31.484743+00:00
-- url     : https://prove2.me/submissions/46623f52-c333-40cc-8bd7-04a1e4e40749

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
import Definitions.hex_be.hex_ca.Def_YuHalf_Cert_Data_C4_B0a_Base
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

private theorem c4_B0a_sub_96_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15291834 15291834) (.lf 16628498 16712906)) (.spT (.lf 15269754 15269754) (.lf 16604140 16688548))) (.lf 22166827 22166827)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15247757 15247757) (.lf 16582653 16671142)) (.spT (.lf 15225842 15225842) (.lf 16558397 16646887))) (.lf 22115255 22115255)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27675661 27675661) (.lf 33184495 33184495)) (.spT (.lf 27618027 27618027) (.lf 33120800 33120800))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 15204009 15204009) (.lf 16531366 16616180)) (.spT (.lf 15182257 15182257) (.lf 16515238 16600052))) (.spT (.lf 15149781 15149781) (.lf 16483013 16567835))) (.spC (.lf 21973835 22088099) (.lf 21973835 22088099))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.lf 27532437 27532437) (.lf 33026226 33026226)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15106759 15106759) (.lf 16429569 16522692)) (.spT (.lf 15064055 15064055) (.lf 16389497 16474606))) (.spC (.lf 21872258 21986740) (.lf 21872258 21986740))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15021663 15021663) (.lf 16349581 16434833)) (.spT (.lf 14979583 14979583) (.lf 16301729 16386980))) (.spC (.lf 21765772 21880254) (.lf 21765772 21880254))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27419896 27419896) (.lf 32901909 32901909)) (.spT (.lf 27309123 27309123) (.lf 32779585 32779585))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14937808 14937808) (.lf 16264663 16351685)) (.spT (.lf 14896337 14896337) (.lf 16217152 16304174))) (.spC (.lf 21696920 21799779) (.lf 21696920 21799779))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14855166 14855166) (.lf 16177525 16264616)) (.spT (.lf 14814292 14814292) (.lf 16130222 16217313))) (.spC (.lf 21601712 21704571) (.lf 21620878 21620878))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27200079 27200079) (.lf 32659209 32659209)) (.spT (.lf 27092726 27092726) (.lf 32540741 32540741))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14773711 14773711) (.lf 16089716 16175832)) (.spT (.lf 14733421 14733421) (.lf 16050492 16136608))) (.spC (.lf 21494937 21596743) (.lf 21494937 21596743))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14693417 14693417) (.lf 16011383 16097575)) (.spT (.lf 14653698 14653698) (.lf 15972350 16058542))) (.spC (.lf 21390288 21492094) (.lf 21390288 21492094))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_96_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26987027 26987027) (.lf 32424136 32424136)) (.spT (.lf 26882946 26882946) (.lf 32309357 32309357))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_96 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15291834 15291834) (.lf 16628498 16712906)) (.spT (.lf 15269754 15269754) (.lf 16604140 16688548))) (.lf 22166827 22166827)) (.spT (.spC (.spT (.lf 15247757 15247757) (.lf 16582653 16671142)) (.spT (.lf 15225842 15225842) (.lf 16558397 16646887))) (.lf 22115255 22115255))) (.spC (.spT (.lf 27675661 27675661) (.lf 33184495 33184495)) (.spT (.lf 27618027 27618027) (.lf 33120800 33120800)))) (.spT (.spT (.spC (.spC (.spT (.lf 15204009 15204009) (.lf 16531366 16616180)) (.spT (.lf 15182257 15182257) (.lf 16515238 16600052))) (.spT (.lf 15149781 15149781) (.lf 16483013 16567835))) (.spC (.lf 21973835 22088099) (.lf 21973835 22088099))) (.spT (.lf 27532437 27532437) (.lf 33026226 33026226)))) (.spT (.spC (.spT (.spC (.spT (.lf 15106759 15106759) (.lf 16429569 16522692)) (.spT (.lf 15064055 15064055) (.lf 16389497 16474606))) (.spC (.lf 21872258 21986740) (.lf 21872258 21986740))) (.spT (.spC (.spT (.lf 15021663 15021663) (.lf 16349581 16434833)) (.spT (.lf 14979583 14979583) (.lf 16301729 16386980))) (.spC (.lf 21765772 21880254) (.lf 21765772 21880254)))) (.spC (.spT (.lf 27419896 27419896) (.lf 32901909 32901909)) (.spT (.lf 27309123 27309123) (.lf 32779585 32779585))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14937808 14937808) (.lf 16264663 16351685)) (.spT (.lf 14896337 14896337) (.lf 16217152 16304174))) (.spC (.lf 21696920 21799779) (.lf 21696920 21799779))) (.spT (.spC (.spT (.lf 14855166 14855166) (.lf 16177525 16264616)) (.spT (.lf 14814292 14814292) (.lf 16130222 16217313))) (.spC (.lf 21601712 21704571) (.lf 21620878 21620878)))) (.spC (.spT (.lf 27200079 27200079) (.lf 32659209 32659209)) (.spT (.lf 27092726 27092726) (.lf 32540741 32540741)))) (.spT (.spC (.spT (.spC (.spT (.lf 14773711 14773711) (.lf 16089716 16175832)) (.spT (.lf 14733421 14733421) (.lf 16050492 16136608))) (.spC (.lf 21494937 21596743) (.lf 21494937 21596743))) (.spT (.spC (.spT (.lf 14693417 14693417) (.lf 16011383 16097575)) (.spT (.lf 14653698 14653698) (.lf 15972350 16058542))) (.spC (.lf 21390288 21492094) (.lf 21390288 21492094)))) (.spC (.spT (.lf 26987027 26987027) (.lf 32424136 32424136)) (.spT (.lf 26882946 26882946) (.lf 32309357 32309357)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212656861885724633697221607424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212637519072610799630426308608, 0, true⟩) (by decide +kernel) c4_B0a_sub_96_p0 c4_B0a_sub_96_p1) c4_B0a_sub_96_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0a_sub_96_p3 c4_B0a_sub_96_p4)) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212734233138179969964402802688, 0, true⟩) (by decide +kernel) c4_B0a_sub_96_p5 c4_B0a_sub_96_p6) c4_B0a_sub_96_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212811604390635306231583997952, 0, true⟩) (by decide +kernel) c4_B0a_sub_96_p8 c4_B0a_sub_96_p9) c4_B0a_sub_96_p10) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212888975643090642498765193216, 0, true⟩) (by decide +kernel) c4_B0a_sub_96_p11 c4_B0a_sub_96_p12) c4_B0a_sub_96_p13)))

private theorem c4_B0a_sub_97_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14614260 14614260) (.lf 15925963 16014028)) (.spT (.lf 14575100 14575100) (.lf 15887100 15975165))) (.spC (.lf 21296940 21408322) (.lf 21276142 21397923))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14536215 14536215) (.lf 17240300 17240300)) (.spT (.lf 14497603 14497603) (.lf 17199137 17199137))) (.spC (.lf 21193154 21304536) (.spT (.lf 19900670 19900670) (.lf 21193154 21314884)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26780450 26780450) (.lf 32196363 32196363)) (.spT (.lf 26679503 26679503) (.lf 32085116 32085116))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14459260 14459260) (.lf 17158267 17158267)) (.spT (.lf 14421183 14421183) (.lf 17117687 17117687))) (.spC (.lf 21098522 21202648) (.spT (.lf 19814191 19814191) (.lf 21098522 21223252)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14383371 14383371) (.lf 17077395 17077395)) (.spT (.lf 14345819 14345819) (.lf 17037387 17037387))) (.spC (.spT (.lf 19771419 19771419) (.lf 21062440 21181856)) (.spT (.lf 19728954 19728954) (.lf 21011093 21130509)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26580074 26580074) (.lf 31975579 31975579)) (.spT (.lf 26482131 26482131) (.lf 31867717 31867717))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14308526 14308526) (.lf 16997660 16997660)) (.spT (.lf 14271488 14271488) (.lf 16958212 16958212))) (.spC (.spT (.lf 19686794 19686794) (.lf 20970090 21089726)) (.spT (.lf 19644935 19644935) (.lf 20929173 21048809)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14234703 14234703) (.lf 16919039 16919039)) (.spT (.lf 14198169 14198169) (.lf 16880139 16880139))) (.spC (.spT (.lf 19603374 19603374) (.lf 20883053 21007852)) (.spT (.lf 19562108 19562108) (.lf 20842266 20967065)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26385642 26385642) (.lf 31761494 31761494)) (.spT (.lf 26290578 26290578) (.lf 31656877 31656877))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14161883 14161883) (.lf 16841508 16841508)) (.spT (.lf 14125842 14125842) (.lf 16803145 16803145))) (.spC (.spT (.lf 19521134 19521134) (.lf 20802852 20922798)) (.spT (.lf 19480449 19480449) (.lf 20762281 20882227)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14090044 14090044) (.lf 16765047 16765047)) (.spT (.lf 14054486 14054486) (.lf 16727210 16727210))) (.spC (.spT (.lf 19440050 19440050) (.lf 20716913 20841979)) (.spT (.lf 19399934 19399934) (.lf 20676470 20791425)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_97_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26196910 26196910) (.lf 31553833 31553833)) (.spT (.lf 26104608 26104608) (.lf 31452330 31452330))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_97 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14614260 14614260) (.lf 15925963 16014028)) (.spT (.lf 14575100 14575100) (.lf 15887100 15975165))) (.spC (.lf 21296940 21408322) (.lf 21276142 21397923))) (.spT (.spC (.spT (.lf 14536215 14536215) (.lf 17240300 17240300)) (.spT (.lf 14497603 14497603) (.lf 17199137 17199137))) (.spC (.lf 21193154 21304536) (.spT (.lf 19900670 19900670) (.lf 21193154 21314884))))) (.spC (.spT (.lf 26780450 26780450) (.lf 32196363 32196363)) (.spT (.lf 26679503 26679503) (.lf 32085116 32085116)))) (.spT (.spC (.spT (.spC (.spT (.lf 14459260 14459260) (.lf 17158267 17158267)) (.spT (.lf 14421183 14421183) (.lf 17117687 17117687))) (.spC (.lf 21098522 21202648) (.spT (.lf 19814191 19814191) (.lf 21098522 21223252)))) (.spT (.spC (.spT (.lf 14383371 14383371) (.lf 17077395 17077395)) (.spT (.lf 14345819 14345819) (.lf 17037387 17037387))) (.spC (.spT (.lf 19771419 19771419) (.lf 21062440 21181856)) (.spT (.lf 19728954 19728954) (.lf 21011093 21130509))))) (.spC (.spT (.lf 26580074 26580074) (.lf 31975579 31975579)) (.spT (.lf 26482131 26482131) (.lf 31867717 31867717))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14308526 14308526) (.lf 16997660 16997660)) (.spT (.lf 14271488 14271488) (.lf 16958212 16958212))) (.spC (.spT (.lf 19686794 19686794) (.lf 20970090 21089726)) (.spT (.lf 19644935 19644935) (.lf 20929173 21048809)))) (.spT (.spC (.spT (.lf 14234703 14234703) (.lf 16919039 16919039)) (.spT (.lf 14198169 14198169) (.lf 16880139 16880139))) (.spC (.spT (.lf 19603374 19603374) (.lf 20883053 21007852)) (.spT (.lf 19562108 19562108) (.lf 20842266 20967065))))) (.spC (.spT (.lf 26385642 26385642) (.lf 31761494 31761494)) (.spT (.lf 26290578 26290578) (.lf 31656877 31656877)))) (.spT (.spC (.spT (.spC (.spT (.lf 14161883 14161883) (.lf 16841508 16841508)) (.spT (.lf 14125842 14125842) (.lf 16803145 16803145))) (.spC (.spT (.lf 19521134 19521134) (.lf 20802852 20922798)) (.spT (.lf 19480449 19480449) (.lf 20762281 20882227)))) (.spT (.spC (.spT (.lf 14090044 14090044) (.lf 16765047 16765047)) (.spT (.lf 14054486 14054486) (.lf 16727210 16727210))) (.spC (.spT (.lf 19440050 19440050) (.lf 20716913 20841979)) (.spT (.lf 19399934 19399934) (.lf 20676470 20791425))))) (.spC (.spT (.lf 26196910 26196910) (.lf 31553833 31553833)) (.spT (.lf 26104608 26104608) (.lf 31452330 31452330)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212966346895545978765946388480, 0, true⟩) (by decide +kernel) c4_B0a_sub_97_p0 c4_B0a_sub_97_p1) c4_B0a_sub_97_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213043718148001315033127583744, 0, true⟩) (by decide +kernel) c4_B0a_sub_97_p3 c4_B0a_sub_97_p4) c4_B0a_sub_97_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213121089400456651300308779008, 0, true⟩) (by decide +kernel) c4_B0a_sub_97_p6 c4_B0a_sub_97_p7) c4_B0a_sub_97_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213198460652911987567489974272, 0, true⟩) (by decide +kernel) c4_B0a_sub_97_p9 c4_B0a_sub_97_p10) c4_B0a_sub_97_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15291834 15291834) (.lf 16628498 16712906)) (.spT (.lf 15269754 15269754) (.lf 16604140 16688548))) (.lf 22166827 22166827)) (.spT (.spC (.spT (.lf 15247757 15247757) (.lf 16582653 16671142)) (.spT (.lf 15225842 15225842) (.lf 16558397 16646887))) (.lf 22115255 22115255))) (.spC (.spT (.lf 27675661 27675661) (.lf 33184495 33184495)) (.spT (.lf 27618027 27618027) (.lf 33120800 33120800)))) (.spT (.spT (.spC (.spC (.spT (.lf 15204009 15204009) (.lf 16531366 16616180)) (.spT (.lf 15182257 15182257) (.lf 16515238 16600052))) (.spT (.lf 15149781 15149781) (.lf 16483013 16567835))) (.spC (.lf 21973835 22088099) (.lf 21973835 22088099))) (.spT (.lf 27532437 27532437) (.lf 33026226 33026226)))) (.spT (.spC (.spT (.spC (.spT (.lf 15106759 15106759) (.lf 16429569 16522692)) (.spT (.lf 15064055 15064055) (.lf 16389497 16474606))) (.spC (.lf 21872258 21986740) (.lf 21872258 21986740))) (.spT (.spC (.spT (.lf 15021663 15021663) (.lf 16349581 16434833)) (.spT (.lf 14979583 14979583) (.lf 16301729 16386980))) (.spC (.lf 21765772 21880254) (.lf 21765772 21880254)))) (.spC (.spT (.lf 27419896 27419896) (.lf 32901909 32901909)) (.spT (.lf 27309123 27309123) (.lf 32779585 32779585))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14937808 14937808) (.lf 16264663 16351685)) (.spT (.lf 14896337 14896337) (.lf 16217152 16304174))) (.spC (.lf 21696920 21799779) (.lf 21696920 21799779))) (.spT (.spC (.spT (.lf 14855166 14855166) (.lf 16177525 16264616)) (.spT (.lf 14814292 14814292) (.lf 16130222 16217313))) (.spC (.lf 21601712 21704571) (.lf 21620878 21620878)))) (.spC (.spT (.lf 27200079 27200079) (.lf 32659209 32659209)) (.spT (.lf 27092726 27092726) (.lf 32540741 32540741)))) (.spT (.spC (.spT (.spC (.spT (.lf 14773711 14773711) (.lf 16089716 16175832)) (.spT (.lf 14733421 14733421) (.lf 16050492 16136608))) (.spC (.lf 21494937 21596743) (.lf 21494937 21596743))) (.spT (.spC (.spT (.lf 14693417 14693417) (.lf 16011383 16097575)) (.spT (.lf 14653698 14653698) (.lf 15972350 16058542))) (.spC (.lf 21390288 21492094) (.lf 21390288 21492094)))) (.spC (.spT (.lf 26987027 26987027) (.lf 32424136 32424136)) (.spT (.lf 26882946 26882946) (.lf 32309357 32309357)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14614260 14614260) (.lf 15925963 16014028)) (.spT (.lf 14575100 14575100) (.lf 15887100 15975165))) (.spC (.lf 21296940 21408322) (.lf 21276142 21397923))) (.spT (.spC (.spT (.lf 14536215 14536215) (.lf 17240300 17240300)) (.spT (.lf 14497603 14497603) (.lf 17199137 17199137))) (.spC (.lf 21193154 21304536) (.spT (.lf 19900670 19900670) (.lf 21193154 21314884))))) (.spC (.spT (.lf 26780450 26780450) (.lf 32196363 32196363)) (.spT (.lf 26679503 26679503) (.lf 32085116 32085116)))) (.spT (.spC (.spT (.spC (.spT (.lf 14459260 14459260) (.lf 17158267 17158267)) (.spT (.lf 14421183 14421183) (.lf 17117687 17117687))) (.spC (.lf 21098522 21202648) (.spT (.lf 19814191 19814191) (.lf 21098522 21223252)))) (.spT (.spC (.spT (.lf 14383371 14383371) (.lf 17077395 17077395)) (.spT (.lf 14345819 14345819) (.lf 17037387 17037387))) (.spC (.spT (.lf 19771419 19771419) (.lf 21062440 21181856)) (.spT (.lf 19728954 19728954) (.lf 21011093 21130509))))) (.spC (.spT (.lf 26580074 26580074) (.lf 31975579 31975579)) (.spT (.lf 26482131 26482131) (.lf 31867717 31867717))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14308526 14308526) (.lf 16997660 16997660)) (.spT (.lf 14271488 14271488) (.lf 16958212 16958212))) (.spC (.spT (.lf 19686794 19686794) (.lf 20970090 21089726)) (.spT (.lf 19644935 19644935) (.lf 20929173 21048809)))) (.spT (.spC (.spT (.lf 14234703 14234703) (.lf 16919039 16919039)) (.spT (.lf 14198169 14198169) (.lf 16880139 16880139))) (.spC (.spT (.lf 19603374 19603374) (.lf 20883053 21007852)) (.spT (.lf 19562108 19562108) (.lf 20842266 20967065))))) (.spC (.spT (.lf 26385642 26385642) (.lf 31761494 31761494)) (.spT (.lf 26290578 26290578) (.lf 31656877 31656877)))) (.spT (.spC (.spT (.spC (.spT (.lf 14161883 14161883) (.lf 16841508 16841508)) (.spT (.lf 14125842 14125842) (.lf 16803145 16803145))) (.spC (.spT (.lf 19521134 19521134) (.lf 20802852 20922798)) (.spT (.lf 19480449 19480449) (.lf 20762281 20882227)))) (.spT (.spC (.spT (.lf 14090044 14090044) (.lf 16765047 16765047)) (.spT (.lf 14054486 14054486) (.lf 16727210 16727210))) (.spC (.spT (.lf 19440050 19440050) (.lf 20716913 20841979)) (.spT (.lf 19399934 19399934) (.lf 20676470 20791425))))) (.spC (.spT (.lf 26196910 26196910) (.lf 31553833 31553833)) (.spT (.lf 26104608 26104608) (.lf 31452330 31452330)))))) = true) :=
  ⟨c4_B0a_sub_96, c4_B0a_sub_97⟩
