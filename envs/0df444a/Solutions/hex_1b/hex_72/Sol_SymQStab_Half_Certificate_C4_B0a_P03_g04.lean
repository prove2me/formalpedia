-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P03_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:13:57.176237+00:00
-- url     : https://prove2.me/submissions/981439d7-b6ea-4498-913b-45db07777512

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

private theorem c4_B0a_sub_66_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13294629 13294629) (.lf 14509499 14571653)) (.spT (.lf 13262652 13262652) (.lf 14481187 14543342))) (.lf 19520202 19520202)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13230878 13230878) (.lf 14455015 14517250)) (.spT (.lf 13199305 13199305) (.lf 14419827 14482063))) (.lf 19463837 19463837)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24513472 24513472) (.lf 26932798 27075384)) (.spT (.lf 24462854 24462854) (.lf 26880246 27035970))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13167932 13167932) (.lf 14389001 14451615)) (.spT (.lf 13136757 13136757) (.lf 14353940 14416554))) (.lf 19408253 19408253)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13105777 13105777) (.lf 14326035 14393249)) (.spT (.lf 13074991 13074991) (.lf 14291093 14358307))) (.lf 19353435 19353435)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24413000 24413000) (.lf 26853906 27003159)) (.spT (.lf 24363896 24363896) (.lf 26788537 26937790))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13044397 13044397) (.lf 14272157 14335059)) (.spT (.lf 13013993 13013993) (.lf 14237415 14300316))) (.lf 19299369 19299369)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12983778 12983778) (.lf 14209642 14272583)) (.spT (.lf 12953749 12953749) (.lf 14175001 14237943))) (.lf 19246040 19246040)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24315527 24315527) (.lf 26749091 26898149)) (.spT (.lf 24267879 24267879) (.lf 26697050 26846108))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12923906 12923906) (.lf 14147318 14210467)) (.spT (.lf 12894245 12894245) (.lf 14119700 14182849))) (.lf 19193434 19193434)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12864767 12864767) (.lf 14094036 14157263)) (.spT (.lf 12835468 12835468) (.lf 14059710 14122937))) (.lf 19141539 19141539)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_66_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24220940 24220940) (.lf 26664543 26806482)) (.spT (.lf 24174694 24174694) (.lf 26625579 26767518))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_66 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13294629 13294629) (.lf 14509499 14571653)) (.spT (.lf 13262652 13262652) (.lf 14481187 14543342))) (.lf 19520202 19520202)) (.spT (.spC (.spT (.lf 13230878 13230878) (.lf 14455015 14517250)) (.spT (.lf 13199305 13199305) (.lf 14419827 14482063))) (.lf 19463837 19463837))) (.spC (.spT (.lf 24513472 24513472) (.lf 26932798 27075384)) (.spT (.lf 24462854 24462854) (.lf 26880246 27035970)))) (.spT (.spC (.spT (.spC (.spT (.lf 13167932 13167932) (.lf 14389001 14451615)) (.spT (.lf 13136757 13136757) (.lf 14353940 14416554))) (.lf 19408253 19408253)) (.spT (.spC (.spT (.lf 13105777 13105777) (.lf 14326035 14393249)) (.spT (.lf 13074991 13074991) (.lf 14291093 14358307))) (.lf 19353435 19353435))) (.spC (.spT (.lf 24413000 24413000) (.lf 26853906 27003159)) (.spT (.lf 24363896 24363896) (.lf 26788537 26937790))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13044397 13044397) (.lf 14272157 14335059)) (.spT (.lf 13013993 13013993) (.lf 14237415 14300316))) (.lf 19299369 19299369)) (.spT (.spC (.spT (.lf 12983778 12983778) (.lf 14209642 14272583)) (.spT (.lf 12953749 12953749) (.lf 14175001 14237943))) (.lf 19246040 19246040))) (.spC (.spT (.lf 24315527 24315527) (.lf 26749091 26898149)) (.spT (.lf 24267879 24267879) (.lf 26697050 26846108)))) (.spT (.spC (.spT (.spC (.spT (.lf 12923906 12923906) (.lf 14147318 14210467)) (.spT (.lf 12894245 12894245) (.lf 14119700 14182849))) (.lf 19193434 19193434)) (.spT (.spC (.spT (.lf 12864767 12864767) (.lf 14094036 14157263)) (.spT (.lf 12835468 12835468) (.lf 14059710 14122937))) (.lf 19141539 19141539))) (.spC (.spT (.lf 24220940 24220940) (.lf 26664543 26806482)) (.spT (.lf 24174694 24174694) (.lf 26625579 26767518)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210625866508772056683715231744, 0, true⟩) (by decide +kernel) c4_B0a_sub_66_p0 c4_B0a_sub_66_p1) c4_B0a_sub_66_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210664552134999724817305829376, 0, true⟩) (by decide +kernel) c4_B0a_sub_66_p3 c4_B0a_sub_66_p4) c4_B0a_sub_66_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210703237761227392950896427008, 0, true⟩) (by decide +kernel) c4_B0a_sub_66_p6 c4_B0a_sub_66_p7) c4_B0a_sub_66_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210741923387455061084487024640, 0, true⟩) (by decide +kernel) c4_B0a_sub_66_p9 c4_B0a_sub_66_p10) c4_B0a_sub_66_p11)))

private theorem c4_B0a_sub_67_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12806347 12806347) (.lf 14029795 14095955)) (.spT (.lf 12777403 12777403) (.lf 14002420 14068580))) (.lf 19090341 19090341)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12748634 12748634) (.lf 13981865 14042486)) (.spT (.lf 12720039 12720039) (.lf 13954583 14015205))) (.lf 19039826 19039826)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24129130 24129130) (.lf 26571381 26713191)) (.spT (.lf 24084235 24084235) (.lf 26532572 26674381))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12691615 12691615) (.lf 13920997 13983022)) (.spT (.lf 12663362 12663362) (.lf 13893861 13955885))) (.lf 18989984 18989984)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12635277 12635277) (.lf 13866671 13930005)) (.spT (.lf 12607360 12607360) (.lf 13839641 13902975))) (.lf 18940800 18940800)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 24039997 24039997) (.lf 26500119 26638515)) (.spT (.lf 23996403 23996403) (.lf 26461357 26599754))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12579608 12579608) (.lf 13811036 13870800)) (.spT (.lf 12552021 12552021) (.lf 13784074 13843839))) (.lf 18892265 18892265)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12524597 12524597) (.lf 13761425 13821236)) (.spT (.lf 12497334 12497334) (.lf 13734573 13794384))) (.lf 18844365 18844365)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23953441 23953441) (.lf 29014618 29014618)) (.spT (.lf 23911101 23911101) (.lf 28977837 28977837))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12470231 12470231) (.lf 13703712 13765686)) (.spT (.lf 12443286 12443286) (.lf 13683658 13745632))) (.lf 18729149 18838659)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12416499 12416499) (.lf 13658613 13723133)) (.spT (.lf 12389867 12389867) (.lf 13625364 13689884))) (.spC (.lf 18705984 18815401) (.lf 18705984 18815401))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_67_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23869371 23869371) (.lf 28941652 28941652)) (.spT (.lf 23828239 23828239) (.lf 28906051 28906051))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_67 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12806347 12806347) (.lf 14029795 14095955)) (.spT (.lf 12777403 12777403) (.lf 14002420 14068580))) (.lf 19090341 19090341)) (.spT (.spC (.spT (.lf 12748634 12748634) (.lf 13981865 14042486)) (.spT (.lf 12720039 12720039) (.lf 13954583 14015205))) (.lf 19039826 19039826))) (.spC (.spT (.lf 24129130 24129130) (.lf 26571381 26713191)) (.spT (.lf 24084235 24084235) (.lf 26532572 26674381)))) (.spT (.spC (.spT (.spC (.spT (.lf 12691615 12691615) (.lf 13920997 13983022)) (.spT (.lf 12663362 12663362) (.lf 13893861 13955885))) (.lf 18989984 18989984)) (.spT (.spC (.spT (.lf 12635277 12635277) (.lf 13866671 13930005)) (.spT (.lf 12607360 12607360) (.lf 13839641 13902975))) (.lf 18940800 18940800))) (.spC (.spT (.lf 24039997 24039997) (.lf 26500119 26638515)) (.spT (.lf 23996403 23996403) (.lf 26461357 26599754))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12579608 12579608) (.lf 13811036 13870800)) (.spT (.lf 12552021 12552021) (.lf 13784074 13843839))) (.lf 18892265 18892265)) (.spT (.spC (.spT (.lf 12524597 12524597) (.lf 13761425 13821236)) (.spT (.lf 12497334 12497334) (.lf 13734573 13794384))) (.lf 18844365 18844365))) (.spC (.spT (.lf 23953441 23953441) (.lf 29014618 29014618)) (.spT (.lf 23911101 23911101) (.lf 28977837 28977837)))) (.spT (.spC (.spT (.spC (.spT (.lf 12470231 12470231) (.lf 13703712 13765686)) (.spT (.lf 12443286 12443286) (.lf 13683658 13745632))) (.lf 18729149 18838659)) (.spT (.spC (.spT (.lf 12416499 12416499) (.lf 13658613 13723133)) (.spT (.lf 12389867 12389867) (.lf 13625364 13689884))) (.spC (.lf 18705984 18815401) (.lf 18705984 18815401)))) (.spC (.spT (.lf 23869371 23869371) (.lf 28941652 28941652)) (.spT (.lf 23828239 23828239) (.lf 28906051 28906051)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210780609013682729218077622272, 0, true⟩) (by decide +kernel) c4_B0a_sub_67_p0 c4_B0a_sub_67_p1) c4_B0a_sub_67_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210819294639910397351668219904, 0, true⟩) (by decide +kernel) c4_B0a_sub_67_p3 c4_B0a_sub_67_p4) c4_B0a_sub_67_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210857980266138065485258817536, 0, true⟩) (by decide +kernel) c4_B0a_sub_67_p6 c4_B0a_sub_67_p7) c4_B0a_sub_67_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210896665892365733618849415168, 0, true⟩) (by decide +kernel) c4_B0a_sub_67_p9 c4_B0a_sub_67_p10) c4_B0a_sub_67_p11)))

private theorem c4_B0a_sub_68_p0 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12363390 12363390) (.lf 13605540 13663617)) (.spT (.lf 12337066 12337066) (.lf 13579032 13637108))) (.spC (.lf 18642375 18751823) (.lf 18642375 18751823))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p1 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12310894 12310894) (.lf 13552465 13610599)) (.spT (.lf 12284872 12284872) (.lf 13526034 13584168))) (.spC (.lf 18619157 18728513) (.lf 18647627 18647627))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p2 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23787697 23787697) (.lf 28871025 28871025)) (.spT (.lf 23747732 23747732) (.lf 28836562 28836562))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p3 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12259000 12259000) (.lf 13499541 13562486)) (.spT (.lf 12233275 12233275) (.lf 13473252 13536197))) (.spC (.lf 18593730 18669819) (.lf 18557414 18651661))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p4 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12207697 12207697) (.lf 13453423 13511135)) (.spT (.lf 12182264 12182264) (.lf 14732844 14732844))) (.spC (.lf 18530208 18614119) (.spT (.lf 17283423 17283423) (.lf 18512112 18605071)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p5 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23708335 23708335) (.lf 28802653 28802653)) (.spT (.lf 23669496 23669496) (.lf 28769289 28769289))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p6 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12156976 12156976) (.lf 14708920 14708920)) (.spT (.lf 12131830 12131830) (.lf 14685138 14685138))) (.spC (.spT (.lf 17260865 17260865) (.lf 18491667 18584663)) (.spT (.lf 17238446 17238446) (.lf 18464593 18557589)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p7 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12106826 12106826) (.lf 14661496 14661496)) (.spT (.lf 12081962 12081962) (.lf 14637993 14637993))) (.spC (.spT (.lf 17216166 17216166) (.lf 18446565 18540771)) (.spT (.lf 17194023 17194023) (.lf 18428560 18522765)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p8 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23631205 23631205) (.lf 28736459 28736459)) (.spT (.lf 23593453 23593453) (.lf 28704154 28704154))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p9 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12057238 12057238) (.lf 14614627 14614627)) (.spT (.lf 12032652 12032652) (.lf 14591398 14591398))) (.spC (.spT (.lf 17172016 17172016) (.lf 18407976 18500981)) (.spT (.lf 17150143 17150143) (.lf 18381050 18474056)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p10 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12008203 12008203) (.lf 14568304 14568304)) (.spT (.lf 11983890 11983890) (.lf 14545344 14545344))) (.spC (.spT (.lf 17128404 17128404) (.lf 18363100 18456373)) (.spT (.lf 17106798 17106798) (.lf 18345202 18438476)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_68_p11 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23556231 23556231) (.lf 28672366 28672366)) (.spT (.lf 23519529 23519529) (.lf 28641084 28641084))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_68 :
    evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12363390 12363390) (.lf 13605540 13663617)) (.spT (.lf 12337066 12337066) (.lf 13579032 13637108))) (.spC (.lf 18642375 18751823) (.lf 18642375 18751823))) (.spT (.spC (.spT (.lf 12310894 12310894) (.lf 13552465 13610599)) (.spT (.lf 12284872 12284872) (.lf 13526034 13584168))) (.spC (.lf 18619157 18728513) (.lf 18647627 18647627)))) (.spC (.spT (.lf 23787697 23787697) (.lf 28871025 28871025)) (.spT (.lf 23747732 23747732) (.lf 28836562 28836562)))) (.spT (.spC (.spT (.spC (.spT (.lf 12259000 12259000) (.lf 13499541 13562486)) (.spT (.lf 12233275 12233275) (.lf 13473252 13536197))) (.spC (.lf 18593730 18669819) (.lf 18557414 18651661))) (.spT (.spC (.spT (.lf 12207697 12207697) (.lf 13453423 13511135)) (.spT (.lf 12182264 12182264) (.lf 14732844 14732844))) (.spC (.lf 18530208 18614119) (.spT (.lf 17283423 17283423) (.lf 18512112 18605071))))) (.spC (.spT (.lf 23708335 23708335) (.lf 28802653 28802653)) (.spT (.lf 23669496 23669496) (.lf 28769289 28769289))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12156976 12156976) (.lf 14708920 14708920)) (.spT (.lf 12131830 12131830) (.lf 14685138 14685138))) (.spC (.spT (.lf 17260865 17260865) (.lf 18491667 18584663)) (.spT (.lf 17238446 17238446) (.lf 18464593 18557589)))) (.spT (.spC (.spT (.lf 12106826 12106826) (.lf 14661496 14661496)) (.spT (.lf 12081962 12081962) (.lf 14637993 14637993))) (.spC (.spT (.lf 17216166 17216166) (.lf 18446565 18540771)) (.spT (.lf 17194023 17194023) (.lf 18428560 18522765))))) (.spC (.spT (.lf 23631205 23631205) (.lf 28736459 28736459)) (.spT (.lf 23593453 23593453) (.lf 28704154 28704154)))) (.spT (.spC (.spT (.spC (.spT (.lf 12057238 12057238) (.lf 14614627 14614627)) (.spT (.lf 12032652 12032652) (.lf 14591398 14591398))) (.spC (.spT (.lf 17172016 17172016) (.lf 18407976 18500981)) (.spT (.lf 17150143 17150143) (.lf 18381050 18474056)))) (.spT (.spC (.spT (.lf 12008203 12008203) (.lf 14568304 14568304)) (.spT (.lf 11983890 11983890) (.lf 14545344 14545344))) (.spC (.spT (.lf 17128404 17128404) (.lf 18363100 18456373)) (.spT (.lf 17106798 17106798) (.lf 18345202 18438476))))) (.spC (.spT (.lf 23556231 23556231) (.lf 28672366 28672366)) (.spT (.lf 23519529 23519529) (.lf 28641084 28641084)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210935351518593401752440012800, 0, true⟩) (by decide +kernel) c4_B0a_sub_68_p0 c4_B0a_sub_68_p1) c4_B0a_sub_68_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210974037144821069886030610432, 0, true⟩) (by decide +kernel) c4_B0a_sub_68_p3 c4_B0a_sub_68_p4) c4_B0a_sub_68_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211012722771048738019621208064, 0, true⟩) (by decide +kernel) c4_B0a_sub_68_p6 c4_B0a_sub_68_p7) c4_B0a_sub_68_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211051408397276406153211805696, 0, true⟩) (by decide +kernel) c4_B0a_sub_68_p9 c4_B0a_sub_68_p10) c4_B0a_sub_68_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13294629 13294629) (.lf 14509499 14571653)) (.spT (.lf 13262652 13262652) (.lf 14481187 14543342))) (.lf 19520202 19520202)) (.spT (.spC (.spT (.lf 13230878 13230878) (.lf 14455015 14517250)) (.spT (.lf 13199305 13199305) (.lf 14419827 14482063))) (.lf 19463837 19463837))) (.spC (.spT (.lf 24513472 24513472) (.lf 26932798 27075384)) (.spT (.lf 24462854 24462854) (.lf 26880246 27035970)))) (.spT (.spC (.spT (.spC (.spT (.lf 13167932 13167932) (.lf 14389001 14451615)) (.spT (.lf 13136757 13136757) (.lf 14353940 14416554))) (.lf 19408253 19408253)) (.spT (.spC (.spT (.lf 13105777 13105777) (.lf 14326035 14393249)) (.spT (.lf 13074991 13074991) (.lf 14291093 14358307))) (.lf 19353435 19353435))) (.spC (.spT (.lf 24413000 24413000) (.lf 26853906 27003159)) (.spT (.lf 24363896 24363896) (.lf 26788537 26937790))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13044397 13044397) (.lf 14272157 14335059)) (.spT (.lf 13013993 13013993) (.lf 14237415 14300316))) (.lf 19299369 19299369)) (.spT (.spC (.spT (.lf 12983778 12983778) (.lf 14209642 14272583)) (.spT (.lf 12953749 12953749) (.lf 14175001 14237943))) (.lf 19246040 19246040))) (.spC (.spT (.lf 24315527 24315527) (.lf 26749091 26898149)) (.spT (.lf 24267879 24267879) (.lf 26697050 26846108)))) (.spT (.spC (.spT (.spC (.spT (.lf 12923906 12923906) (.lf 14147318 14210467)) (.spT (.lf 12894245 12894245) (.lf 14119700 14182849))) (.lf 19193434 19193434)) (.spT (.spC (.spT (.lf 12864767 12864767) (.lf 14094036 14157263)) (.spT (.lf 12835468 12835468) (.lf 14059710 14122937))) (.lf 19141539 19141539))) (.spC (.spT (.lf 24220940 24220940) (.lf 26664543 26806482)) (.spT (.lf 24174694 24174694) (.lf 26625579 26767518)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12806347 12806347) (.lf 14029795 14095955)) (.spT (.lf 12777403 12777403) (.lf 14002420 14068580))) (.lf 19090341 19090341)) (.spT (.spC (.spT (.lf 12748634 12748634) (.lf 13981865 14042486)) (.spT (.lf 12720039 12720039) (.lf 13954583 14015205))) (.lf 19039826 19039826))) (.spC (.spT (.lf 24129130 24129130) (.lf 26571381 26713191)) (.spT (.lf 24084235 24084235) (.lf 26532572 26674381)))) (.spT (.spC (.spT (.spC (.spT (.lf 12691615 12691615) (.lf 13920997 13983022)) (.spT (.lf 12663362 12663362) (.lf 13893861 13955885))) (.lf 18989984 18989984)) (.spT (.spC (.spT (.lf 12635277 12635277) (.lf 13866671 13930005)) (.spT (.lf 12607360 12607360) (.lf 13839641 13902975))) (.lf 18940800 18940800))) (.spC (.spT (.lf 24039997 24039997) (.lf 26500119 26638515)) (.spT (.lf 23996403 23996403) (.lf 26461357 26599754))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12579608 12579608) (.lf 13811036 13870800)) (.spT (.lf 12552021 12552021) (.lf 13784074 13843839))) (.lf 18892265 18892265)) (.spT (.spC (.spT (.lf 12524597 12524597) (.lf 13761425 13821236)) (.spT (.lf 12497334 12497334) (.lf 13734573 13794384))) (.lf 18844365 18844365))) (.spC (.spT (.lf 23953441 23953441) (.lf 29014618 29014618)) (.spT (.lf 23911101 23911101) (.lf 28977837 28977837)))) (.spT (.spC (.spT (.spC (.spT (.lf 12470231 12470231) (.lf 13703712 13765686)) (.spT (.lf 12443286 12443286) (.lf 13683658 13745632))) (.lf 18729149 18838659)) (.spT (.spC (.spT (.lf 12416499 12416499) (.lf 13658613 13723133)) (.spT (.lf 12389867 12389867) (.lf 13625364 13689884))) (.spC (.lf 18705984 18815401) (.lf 18705984 18815401)))) (.spC (.spT (.lf 23869371 23869371) (.lf 28941652 28941652)) (.spT (.lf 23828239 23828239) (.lf 28906051 28906051)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12363390 12363390) (.lf 13605540 13663617)) (.spT (.lf 12337066 12337066) (.lf 13579032 13637108))) (.spC (.lf 18642375 18751823) (.lf 18642375 18751823))) (.spT (.spC (.spT (.lf 12310894 12310894) (.lf 13552465 13610599)) (.spT (.lf 12284872 12284872) (.lf 13526034 13584168))) (.spC (.lf 18619157 18728513) (.lf 18647627 18647627)))) (.spC (.spT (.lf 23787697 23787697) (.lf 28871025 28871025)) (.spT (.lf 23747732 23747732) (.lf 28836562 28836562)))) (.spT (.spC (.spT (.spC (.spT (.lf 12259000 12259000) (.lf 13499541 13562486)) (.spT (.lf 12233275 12233275) (.lf 13473252 13536197))) (.spC (.lf 18593730 18669819) (.lf 18557414 18651661))) (.spT (.spC (.spT (.lf 12207697 12207697) (.lf 13453423 13511135)) (.spT (.lf 12182264 12182264) (.lf 14732844 14732844))) (.spC (.lf 18530208 18614119) (.spT (.lf 17283423 17283423) (.lf 18512112 18605071))))) (.spC (.spT (.lf 23708335 23708335) (.lf 28802653 28802653)) (.spT (.lf 23669496 23669496) (.lf 28769289 28769289))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12156976 12156976) (.lf 14708920 14708920)) (.spT (.lf 12131830 12131830) (.lf 14685138 14685138))) (.spC (.spT (.lf 17260865 17260865) (.lf 18491667 18584663)) (.spT (.lf 17238446 17238446) (.lf 18464593 18557589)))) (.spT (.spC (.spT (.lf 12106826 12106826) (.lf 14661496 14661496)) (.spT (.lf 12081962 12081962) (.lf 14637993 14637993))) (.spC (.spT (.lf 17216166 17216166) (.lf 18446565 18540771)) (.spT (.lf 17194023 17194023) (.lf 18428560 18522765))))) (.spC (.spT (.lf 23631205 23631205) (.lf 28736459 28736459)) (.spT (.lf 23593453 23593453) (.lf 28704154 28704154)))) (.spT (.spC (.spT (.spC (.spT (.lf 12057238 12057238) (.lf 14614627 14614627)) (.spT (.lf 12032652 12032652) (.lf 14591398 14591398))) (.spC (.spT (.lf 17172016 17172016) (.lf 18407976 18500981)) (.spT (.lf 17150143 17150143) (.lf 18381050 18474056)))) (.spT (.spC (.spT (.lf 12008203 12008203) (.lf 14568304 14568304)) (.spT (.lf 11983890 11983890) (.lf 14545344 14545344))) (.spC (.spT (.lf 17128404 17128404) (.lf 18363100 18456373)) (.spT (.lf 17106798 17106798) (.lf 18345202 18438476))))) (.spC (.spT (.lf 23556231 23556231) (.lf 28672366 28672366)) (.spT (.lf 23519529 23519529) (.lf 28641084 28641084)))))) = true) :=
  ⟨c4_B0a_sub_66, c4_B0a_sub_67, c4_B0a_sub_68⟩
