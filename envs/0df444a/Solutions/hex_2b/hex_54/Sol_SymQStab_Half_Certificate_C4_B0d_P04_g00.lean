-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P04_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:37:44.624203+00:00
-- url     : https://prove2.me/submissions/f86dc8e4-176c-452e-becd-e921cbeaa0aa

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

private theorem c4_B0d_sub_71_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38680960 38680960) (.lf 42482799 44727030)) (.spT (.lf 38563393 38563393) (.lf 42399906 44602690))) (.spC (.spT (.lf 38450600 38450600) (.lf 42275768 44478633)) (.spT (.lf 38342365 38342365) (.lf 42193278 44396144)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_71_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38238485 38238485) (.lf 42111229 44293432)) (.spT (.lf 38138767 38138767) (.lf 42029061 44211264))) (.spC (.spT (.lf 38043032 38043032) (.lf 41947103 44108774)) (.spT (.lf 37951108 37951108) (.lf 41885687 44026886)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_71_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37862835 37862835) (.lf 41804071 43945288)) (.spT (.lf 37778060 37778060) (.lf 41742864 43863680))) (.spC (.spT (.lf 37696639 37696639) (.lf 41661494 43782270)) (.spT (.lf 37618437 37618437) (.lf 41620809 43721242)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_71_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37543324 37543324) (.lf 41559841 43640050)) (.spT (.lf 37471177 37471177) (.lf 41498992 43579201))) (.spC (.spT (.lf 37401881 37401881) (.lf 41458574 43518540)) (.spT (.lf 37335325 37335325) (.lf 47549679 47549679)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_71_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37271406 37271406) (.lf 47508642 47508642)) (.spT (.lf 37210022 37210022) (.lf 47470018 47470018))) (.spC (.spT (.lf 37151081 37151081) (.lf 47433714 47433714)) (.spT (.lf 37094491 37094491) (.lf 47399643 47399643)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_71_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 37040167 37040167) (.lf 47367722 47367722)) (.spT (.lf 36988028 36988028) (.lf 47337871 47337871))) (.spC (.spT (.lf 36937995 36937995) (.lf 47310015 47310015)) (.spT (.lf 36889995 36889995) (.lf 47284083 47284083)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_71_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36843957 36843957) (.lf 47260004 47260004)) (.spT (.lf 36799812 36799812) (.lf 47237715 47237715))) (.spC (.spT (.lf 36757497 36757497) (.lf 47217151 47217151)) (.spT (.lf 36716949 36716949) (.lf 47198254 47198254)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_71_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36678110 36678110) (.lf 47180967 47180967)) (.spT (.lf 36640922 36640922) (.lf 47165234 47165234))) (.spC (.spT (.lf 36605333 36605333) (.lf 47151003 47151003)) (.spT (.lf 36571290 36571290) (.lf 47138226 47138226)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_71 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38680960 38680960) (.lf 42482799 44727030)) (.spT (.lf 38563393 38563393) (.lf 42399906 44602690))) (.spC (.spT (.lf 38450600 38450600) (.lf 42275768 44478633)) (.spT (.lf 38342365 38342365) (.lf 42193278 44396144)))) (.spC (.spC (.spT (.lf 38238485 38238485) (.lf 42111229 44293432)) (.spT (.lf 38138767 38138767) (.lf 42029061 44211264))) (.spC (.spT (.lf 38043032 38043032) (.lf 41947103 44108774)) (.spT (.lf 37951108 37951108) (.lf 41885687 44026886))))) (.spC (.spC (.spC (.spT (.lf 37862835 37862835) (.lf 41804071 43945288)) (.spT (.lf 37778060 37778060) (.lf 41742864 43863680))) (.spC (.spT (.lf 37696639 37696639) (.lf 41661494 43782270)) (.spT (.lf 37618437 37618437) (.lf 41620809 43721242)))) (.spC (.spC (.spT (.lf 37543324 37543324) (.lf 41559841 43640050)) (.spT (.lf 37471177 37471177) (.lf 41498992 43579201))) (.spC (.spT (.lf 37401881 37401881) (.lf 41458574 43518540)) (.spT (.lf 37335325 37335325) (.lf 47549679 47549679)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37271406 37271406) (.lf 47508642 47508642)) (.spT (.lf 37210022 37210022) (.lf 47470018 47470018))) (.spC (.spT (.lf 37151081 37151081) (.lf 47433714 47433714)) (.spT (.lf 37094491 37094491) (.lf 47399643 47399643)))) (.spC (.spC (.spT (.lf 37040167 37040167) (.lf 47367722 47367722)) (.spT (.lf 36988028 36988028) (.lf 47337871 47337871))) (.spC (.spT (.lf 36937995 36937995) (.lf 47310015 47310015)) (.spT (.lf 36889995 36889995) (.lf 47284083 47284083))))) (.spC (.spC (.spC (.spT (.lf 36843957 36843957) (.lf 47260004 47260004)) (.spT (.lf 36799812 36799812) (.lf 47237715 47237715))) (.spC (.spT (.lf 36757497 36757497) (.lf 47217151 47217151)) (.spT (.lf 36716949 36716949) (.lf 47198254 47198254)))) (.spC (.spC (.spT (.lf 36678110 36678110) (.lf 47180967 47180967)) (.spT (.lf 36640922 36640922) (.lf 47165234 47165234))) (.spC (.spT (.lf 36605333 36605333) (.lf 47151003 47151003)) (.spT (.lf 36571290 36571290) (.lf 47138226 47138226))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0d_sub_71_p0 c4_B0d_sub_71_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0d_sub_71_p2 c4_B0d_sub_71_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B0d_sub_71_p4 c4_B0d_sub_71_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B0d_sub_71_p6 c4_B0d_sub_71_p7)))

private theorem c4_B0d_sub_72_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36538744 36538744) (.lf 47126853 47126853)) (.spT (.lf 36507647 36507647) (.lf 47116838 47116838))) (.spC (.spT (.lf 36477953 36477953) (.lf 47108139 47108139)) (.spT (.lf 36449620 36449620) (.lf 47100712 47100712)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩ ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36422604 36422604) (.lf 47094518 47094518)) (.spT (.lf 36396866 36396866) (.lf 47089518 47089518))) (.spC (.spT (.lf 36372366 36372366) (.lf 47085673 47085673)) (.spT (.lf 36349069 36349069) (.lf 47082950 47082950)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩ ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36326938 36326938) (.lf 47081313 47081313)) (.spT (.lf 36305938 36305938) (.lf 47080730 47080730))) (.spC (.spT (.lf 36286038 36286038) (.lf 47081168 47081168)) (.spT (.lf 36267204 36267204) (.lf 47082598 47082598)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36249407 36249407) (.lf 47084990 47084990)) (.spT (.lf 36232616 36232616) (.lf 47088316 47088316))) (.spC (.spT (.lf 36216805 36216805) (.lf 47092549 47092549)) (.spT (.lf 36201945 36201945) (.lf 47097662 47097662)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 36188009 36188009) (.lf 47103631 47103631)) (.spT (.lf 36174974 36174974) (.lf 47110430 47110430))) (.spC (.spT (.lf 35394122 36956526) (.lf 47118038 47118038)) (.spT (.lf 35394122 36876988) (.lf 47126431 47126431)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 35314585 36876988) (.lf 47135588 47135588)) (.spT (.lf 35314585 36876988) (.lf 47145487 47145487))) (.spC (.spT (.lf 35314585 36876988) (.lf 47156109 47156109)) (.spT (.lf 35331828 36874231) (.lf 47167433 47167433)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 35331828 36874231) (.lf 47179442 47179442)) (.spT (.lf 35331828 36874231) (.lf 47192116 47192116))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.lf 35331828 36794655) (.lf 47205439 47205439)) (.spT (.spC (.lf 35349080 36871472) (.lf 35349080 36871472)) (.lf 47219393 47219393))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 35349089 36791856) (.lf 35349089 36791856)) (.lf 47233963 47233963)) (.spT (.spC (.lf 35349089 36791856) (.lf 35349089 36791856)) (.lf 47249131 47249131))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_72_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spT (.spC (.lf 35286695 36808961) (.lf 35286695 36808961)) (.lf 47264882 47264882)) (.spT (.spC (.lf 35286695 36808961) (.lf 35286695 36808961)) (.lf 47281203 47281203))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_72 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36538744 36538744) (.lf 47126853 47126853)) (.spT (.lf 36507647 36507647) (.lf 47116838 47116838))) (.spC (.spT (.lf 36477953 36477953) (.lf 47108139 47108139)) (.spT (.lf 36449620 36449620) (.lf 47100712 47100712)))) (.spC (.spC (.spT (.lf 36422604 36422604) (.lf 47094518 47094518)) (.spT (.lf 36396866 36396866) (.lf 47089518 47089518))) (.spC (.spT (.lf 36372366 36372366) (.lf 47085673 47085673)) (.spT (.lf 36349069 36349069) (.lf 47082950 47082950))))) (.spC (.spC (.spC (.spT (.lf 36326938 36326938) (.lf 47081313 47081313)) (.spT (.lf 36305938 36305938) (.lf 47080730 47080730))) (.spC (.spT (.lf 36286038 36286038) (.lf 47081168 47081168)) (.spT (.lf 36267204 36267204) (.lf 47082598 47082598)))) (.spC (.spC (.spT (.lf 36249407 36249407) (.lf 47084990 47084990)) (.spT (.lf 36232616 36232616) (.lf 47088316 47088316))) (.spC (.spT (.lf 36216805 36216805) (.lf 47092549 47092549)) (.spT (.lf 36201945 36201945) (.lf 47097662 47097662)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36188009 36188009) (.lf 47103631 47103631)) (.spT (.lf 36174974 36174974) (.lf 47110430 47110430))) (.spC (.spT (.lf 35394122 36956526) (.lf 47118038 47118038)) (.spT (.lf 35394122 36876988) (.lf 47126431 47126431)))) (.spC (.spC (.spT (.lf 35314585 36876988) (.lf 47135588 47135588)) (.spT (.lf 35314585 36876988) (.lf 47145487 47145487))) (.spC (.spT (.lf 35314585 36876988) (.lf 47156109 47156109)) (.spT (.lf 35331828 36874231) (.lf 47167433 47167433))))) (.spC (.spC (.spC (.spT (.lf 35331828 36874231) (.lf 47179442 47179442)) (.spT (.lf 35331828 36874231) (.lf 47192116 47192116))) (.spC (.spT (.lf 35331828 36794655) (.lf 47205439 47205439)) (.spT (.spC (.lf 35349080 36871472) (.lf 35349080 36871472)) (.lf 47219393 47219393)))) (.spC (.spC (.spT (.spC (.lf 35349089 36791856) (.lf 35349089 36791856)) (.lf 47233963 47233963)) (.spT (.spC (.lf 35349089 36791856) (.lf 35349089 36791856)) (.lf 47249131 47249131))) (.spC (.spT (.spC (.lf 35286695 36808961) (.lf 35286695 36808961)) (.lf 47264882 47264882)) (.spT (.spC (.lf 35286695 36808961) (.lf 35286695 36808961)) (.lf 47281203 47281203))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211689721230032930357456666624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211534978725122257823094276096, 0, true⟩) (by decide +kernel) c4_B0d_sub_72_p0 c4_B0d_sub_72_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩) (by decide +kernel) c4_B0d_sub_72_p2 c4_B0d_sub_72_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩) (by decide +kernel) c4_B0d_sub_72_p4 c4_B0d_sub_72_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) c4_B0d_sub_72_p6 c4_B0d_sub_72_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) c4_B0d_sub_72_p8 c4_B0d_sub_72_p9))))

private theorem c4_B0d_sub_73_p0 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61607336 64965805) (.lf 61607336 64965805)) (.lf 83022105 83022105)) (.spT (.spC (.lf 61577254 64901441) (.lf 61577254 64901441)) (.lf 83020947 83020947))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p1 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61299894 64866783) (.lf 61299894 64866783)) (.lf 83034585 83034585)) (.spT (.spC (.lf 61299894 64832111) (.lf 61299894 64832111)) (.lf 83061628 83061628))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p2 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61299879 64797442) (.lf 61299879 64797442)) (.lf 83100843 83100843)) (.spT (.spC (.lf 61299879 64520067) (.lf 61299879 64520067)) (.lf 83151136 83151136))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p3 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spT (.spC (.lf 61329811 64514920) (.lf 61329811 64514920)) (.lf 83211533 83211533)) (.spT (.spC (.lf 61082125 64509769) (.lf 61082125 64509769)) (.lf 83281162 83281162))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p4 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57745879 57745879) (.lf 61201193 64504394)) (.spT (.lf 57730013 57730013) (.lf 61201193 64474554))) (.lf 83359244 83359244)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p5 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57716347 57716347) (.lf 61231120 64469082)) (.spT (.lf 57704795 57704795) (.lf 61231120 64469082))) (.lf 83445079 83445079)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p6 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57695276 57695276) (.lf 61231164 64468762)) (.spT (.lf 57687714 57687714) (.lf 61231164 64468762))) (.lf 83538037 83538037)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p7 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57682035 57682035) (.lf 61231164 64458856)) (.spT (.lf 57678170 57678170) (.lf 61261077 64458856))) (.lf 83637548 83637548)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p8 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57676052 57676052) (.lf 61260975 64483115)) (.spT (.lf 57675617 57675617) (.lf 61260975 64483115))) (.lf 83743098 83743098)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p9 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57676806 57676806) (.lf 61290785 64477104)) (.spT (.lf 57679560 57679560) (.lf 61290785 64477104))) (.lf 83854222 83854222)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p10 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57683824 57683824) (.lf 61350581 64536293)) (.spT (.lf 57689545 57689545) (.lf 61350581 64536293))) (.lf 83970496 83970496)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_73_p11 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spT (.spC (.spT (.lf 57696674 57696674) (.lf 61350464 64500571)) (.spT (.lf 57705161 57705161) (.lf 61410552 64560660))) (.lf 84091537 84091537)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_73 :
    evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 61607336 64965805) (.lf 61607336 64965805)) (.lf 83022105 83022105)) (.spT (.spC (.lf 61577254 64901441) (.lf 61577254 64901441)) (.lf 83020947 83020947))) (.spC (.spT (.spC (.lf 61299894 64866783) (.lf 61299894 64866783)) (.lf 83034585 83034585)) (.spT (.spC (.lf 61299894 64832111) (.lf 61299894 64832111)) (.lf 83061628 83061628)))) (.spC (.spC (.spT (.spC (.lf 61299879 64797442) (.lf 61299879 64797442)) (.lf 83100843 83100843)) (.spT (.spC (.lf 61299879 64520067) (.lf 61299879 64520067)) (.lf 83151136 83151136))) (.spC (.spT (.spC (.lf 61329811 64514920) (.lf 61329811 64514920)) (.lf 83211533 83211533)) (.spT (.spC (.lf 61082125 64509769) (.lf 61082125 64509769)) (.lf 83281162 83281162))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57745879 57745879) (.lf 61201193 64504394)) (.spT (.lf 57730013 57730013) (.lf 61201193 64474554))) (.lf 83359244 83359244)) (.spT (.spC (.spT (.lf 57716347 57716347) (.lf 61231120 64469082)) (.spT (.lf 57704795 57704795) (.lf 61231120 64469082))) (.lf 83445079 83445079))) (.spC (.spT (.spC (.spT (.lf 57695276 57695276) (.lf 61231164 64468762)) (.spT (.lf 57687714 57687714) (.lf 61231164 64468762))) (.lf 83538037 83538037)) (.spT (.spC (.spT (.lf 57682035 57682035) (.lf 61231164 64458856)) (.spT (.lf 57678170 57678170) (.lf 61261077 64458856))) (.lf 83637548 83637548)))) (.spC (.spC (.spT (.spC (.spT (.lf 57676052 57676052) (.lf 61260975 64483115)) (.spT (.lf 57675617 57675617) (.lf 61260975 64483115))) (.lf 83743098 83743098)) (.spT (.spC (.spT (.lf 57676806 57676806) (.lf 61290785 64477104)) (.spT (.lf 57679560 57679560) (.lf 61290785 64477104))) (.lf 83854222 83854222))) (.spC (.spT (.spC (.spT (.lf 57683824 57683824) (.lf 61350581 64536293)) (.spT (.lf 57689545 57689545) (.lf 61350581 64536293))) (.lf 83970496 83970496)) (.spT (.spC (.spT (.lf 57696674 57696674) (.lf 61350464 64500571)) (.spT (.lf 57705161 57705161) (.lf 61410552 64560660))) (.lf 84091537 84091537)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B0d_sub_73_p0 c4_B0d_sub_73_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B0d_sub_73_p2 c4_B0d_sub_73_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) c4_B0d_sub_73_p4 c4_B0d_sub_73_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) c4_B0d_sub_73_p6 c4_B0d_sub_73_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) c4_B0d_sub_73_p8 c4_B0d_sub_73_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) c4_B0d_sub_73_p10 c4_B0d_sub_73_p11))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 38680960 38680960) (.lf 42482799 44727030)) (.spT (.lf 38563393 38563393) (.lf 42399906 44602690))) (.spC (.spT (.lf 38450600 38450600) (.lf 42275768 44478633)) (.spT (.lf 38342365 38342365) (.lf 42193278 44396144)))) (.spC (.spC (.spT (.lf 38238485 38238485) (.lf 42111229 44293432)) (.spT (.lf 38138767 38138767) (.lf 42029061 44211264))) (.spC (.spT (.lf 38043032 38043032) (.lf 41947103 44108774)) (.spT (.lf 37951108 37951108) (.lf 41885687 44026886))))) (.spC (.spC (.spC (.spT (.lf 37862835 37862835) (.lf 41804071 43945288)) (.spT (.lf 37778060 37778060) (.lf 41742864 43863680))) (.spC (.spT (.lf 37696639 37696639) (.lf 41661494 43782270)) (.spT (.lf 37618437 37618437) (.lf 41620809 43721242)))) (.spC (.spC (.spT (.lf 37543324 37543324) (.lf 41559841 43640050)) (.spT (.lf 37471177 37471177) (.lf 41498992 43579201))) (.spC (.spT (.lf 37401881 37401881) (.lf 41458574 43518540)) (.spT (.lf 37335325 37335325) (.lf 47549679 47549679)))))) (.spC (.spC (.spC (.spC (.spT (.lf 37271406 37271406) (.lf 47508642 47508642)) (.spT (.lf 37210022 37210022) (.lf 47470018 47470018))) (.spC (.spT (.lf 37151081 37151081) (.lf 47433714 47433714)) (.spT (.lf 37094491 37094491) (.lf 47399643 47399643)))) (.spC (.spC (.spT (.lf 37040167 37040167) (.lf 47367722 47367722)) (.spT (.lf 36988028 36988028) (.lf 47337871 47337871))) (.spC (.spT (.lf 36937995 36937995) (.lf 47310015 47310015)) (.spT (.lf 36889995 36889995) (.lf 47284083 47284083))))) (.spC (.spC (.spC (.spT (.lf 36843957 36843957) (.lf 47260004 47260004)) (.spT (.lf 36799812 36799812) (.lf 47237715 47237715))) (.spC (.spT (.lf 36757497 36757497) (.lf 47217151 47217151)) (.spT (.lf 36716949 36716949) (.lf 47198254 47198254)))) (.spC (.spC (.spT (.lf 36678110 36678110) (.lf 47180967 47180967)) (.spT (.lf 36640922 36640922) (.lf 47165234 47165234))) (.spC (.spT (.lf 36605333 36605333) (.lf 47151003 47151003)) (.spT (.lf 36571290 36571290) (.lf 47138226 47138226))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 36538744 36538744) (.lf 47126853 47126853)) (.spT (.lf 36507647 36507647) (.lf 47116838 47116838))) (.spC (.spT (.lf 36477953 36477953) (.lf 47108139 47108139)) (.spT (.lf 36449620 36449620) (.lf 47100712 47100712)))) (.spC (.spC (.spT (.lf 36422604 36422604) (.lf 47094518 47094518)) (.spT (.lf 36396866 36396866) (.lf 47089518 47089518))) (.spC (.spT (.lf 36372366 36372366) (.lf 47085673 47085673)) (.spT (.lf 36349069 36349069) (.lf 47082950 47082950))))) (.spC (.spC (.spC (.spT (.lf 36326938 36326938) (.lf 47081313 47081313)) (.spT (.lf 36305938 36305938) (.lf 47080730 47080730))) (.spC (.spT (.lf 36286038 36286038) (.lf 47081168 47081168)) (.spT (.lf 36267204 36267204) (.lf 47082598 47082598)))) (.spC (.spC (.spT (.lf 36249407 36249407) (.lf 47084990 47084990)) (.spT (.lf 36232616 36232616) (.lf 47088316 47088316))) (.spC (.spT (.lf 36216805 36216805) (.lf 47092549 47092549)) (.spT (.lf 36201945 36201945) (.lf 47097662 47097662)))))) (.spC (.spC (.spC (.spC (.spT (.lf 36188009 36188009) (.lf 47103631 47103631)) (.spT (.lf 36174974 36174974) (.lf 47110430 47110430))) (.spC (.spT (.lf 35394122 36956526) (.lf 47118038 47118038)) (.spT (.lf 35394122 36876988) (.lf 47126431 47126431)))) (.spC (.spC (.spT (.lf 35314585 36876988) (.lf 47135588 47135588)) (.spT (.lf 35314585 36876988) (.lf 47145487 47145487))) (.spC (.spT (.lf 35314585 36876988) (.lf 47156109 47156109)) (.spT (.lf 35331828 36874231) (.lf 47167433 47167433))))) (.spC (.spC (.spC (.spT (.lf 35331828 36874231) (.lf 47179442 47179442)) (.spT (.lf 35331828 36874231) (.lf 47192116 47192116))) (.spC (.spT (.lf 35331828 36794655) (.lf 47205439 47205439)) (.spT (.spC (.lf 35349080 36871472) (.lf 35349080 36871472)) (.lf 47219393 47219393)))) (.spC (.spC (.spT (.spC (.lf 35349089 36791856) (.lf 35349089 36791856)) (.lf 47233963 47233963)) (.spT (.spC (.lf 35349089 36791856) (.lf 35349089 36791856)) (.lf 47249131 47249131))) (.spC (.spT (.spC (.lf 35286695 36808961) (.lf 35286695 36808961)) (.lf 47264882 47264882)) (.spT (.spC (.lf 35286695 36808961) (.lf 35286695 36808961)) (.lf 47281203 47281203))))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 61607336 64965805) (.lf 61607336 64965805)) (.lf 83022105 83022105)) (.spT (.spC (.lf 61577254 64901441) (.lf 61577254 64901441)) (.lf 83020947 83020947))) (.spC (.spT (.spC (.lf 61299894 64866783) (.lf 61299894 64866783)) (.lf 83034585 83034585)) (.spT (.spC (.lf 61299894 64832111) (.lf 61299894 64832111)) (.lf 83061628 83061628)))) (.spC (.spC (.spT (.spC (.lf 61299879 64797442) (.lf 61299879 64797442)) (.lf 83100843 83100843)) (.spT (.spC (.lf 61299879 64520067) (.lf 61299879 64520067)) (.lf 83151136 83151136))) (.spC (.spT (.spC (.lf 61329811 64514920) (.lf 61329811 64514920)) (.lf 83211533 83211533)) (.spT (.spC (.lf 61082125 64509769) (.lf 61082125 64509769)) (.lf 83281162 83281162))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 57745879 57745879) (.lf 61201193 64504394)) (.spT (.lf 57730013 57730013) (.lf 61201193 64474554))) (.lf 83359244 83359244)) (.spT (.spC (.spT (.lf 57716347 57716347) (.lf 61231120 64469082)) (.spT (.lf 57704795 57704795) (.lf 61231120 64469082))) (.lf 83445079 83445079))) (.spC (.spT (.spC (.spT (.lf 57695276 57695276) (.lf 61231164 64468762)) (.spT (.lf 57687714 57687714) (.lf 61231164 64468762))) (.lf 83538037 83538037)) (.spT (.spC (.spT (.lf 57682035 57682035) (.lf 61231164 64458856)) (.spT (.lf 57678170 57678170) (.lf 61261077 64458856))) (.lf 83637548 83637548)))) (.spC (.spC (.spT (.spC (.spT (.lf 57676052 57676052) (.lf 61260975 64483115)) (.spT (.lf 57675617 57675617) (.lf 61260975 64483115))) (.lf 83743098 83743098)) (.spT (.spC (.spT (.lf 57676806 57676806) (.lf 61290785 64477104)) (.spT (.lf 57679560 57679560) (.lf 61290785 64477104))) (.lf 83854222 83854222))) (.spC (.spT (.spC (.spT (.lf 57683824 57683824) (.lf 61350581 64536293)) (.spT (.lf 57689545 57689545) (.lf 61350581 64536293))) (.lf 83970496 83970496)) (.spT (.spC (.spT (.lf 57696674 57696674) (.lf 61350464 64500571)) (.spT (.lf 57705161 57705161) (.lf 61410552 64560660))) (.lf 84091537 84091537)))))) = true) :=
  ⟨c4_B0d_sub_71, c4_B0d_sub_72, c4_B0d_sub_73⟩
