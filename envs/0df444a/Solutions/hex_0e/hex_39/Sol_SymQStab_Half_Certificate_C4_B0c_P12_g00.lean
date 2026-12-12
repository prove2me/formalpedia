-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P12_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:11:30.697329+00:00
-- url     : https://prove2.me/submissions/2bfb9e6f-b5df-4b39-8314-7f38bf4c269c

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

private theorem c4_B0c_sub_195_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14929685 14929685) (.lf 16185361 16264217)) (.spT (.lf 14926037 14926037) (.lf 16185361 16264217))) (.lf 21455176 21455176)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14922414 14922414) (.lf 16177462 16255046)) (.spT (.lf 14918817 14918817) (.lf 16177462 16255046))) (.lf 21444762 21444762)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26677030 26677030) (.lf 29194258 29343370)) (.spT (.lf 26664082 26664082) (.lf 29180010 29329122))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14915244 14915244) (.lf 16169563 16247166)) (.spT (.lf 14911696 14911696) (.lf 16169563 16247166))) (.lf 21434492 21434492)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14908173 14908173) (.lf 16161667 16239276)) (.spT (.lf 14904675 14904675) (.lf 16161667 16239276))) (.lf 21424365 21424365)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩ ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26651312 26651312) (.lf 29165762 29314858)) (.spT (.lf 26638721 26638721) (.lf 29151521 29300617))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14901201 14901201) (.lf 16153780 16231410)) (.spT (.lf 14897752 14897752) (.lf 16153780 16231410))) (.lf 21414380 21414380)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14894328 14894328) (.lf 16153776 16223527)) (.spT (.lf 14890929 14890929) (.lf 16145892 16215643))) (.lf 21404538 21404538)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩ ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26626306 26626306) (.lf 29137293 29282259)) (.spT (.lf 26614068 26614068) (.lf 29123066 29268032))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14887554 14887554) (.lf 16145892 16214123)) (.spT (.lf 14884204 14884204) (.lf 16138012 16214123))) (.lf 21394837 21394837)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14880878 14880878) (.lf 16138012 16207512)) (.spT (.lf 14877577 14877577) (.lf 16138012 16207512))) (.lf 21385277 21385277)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_195_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26602005 26602005) (.lf 29123066 29260401)) (.spT (.lf 26590119 26590119) (.lf 29108853 29246188))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_195 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14929685 14929685) (.lf 16185361 16264217)) (.spT (.lf 14926037 14926037) (.lf 16185361 16264217))) (.lf 21455176 21455176)) (.spT (.spC (.spT (.lf 14922414 14922414) (.lf 16177462 16255046)) (.spT (.lf 14918817 14918817) (.lf 16177462 16255046))) (.lf 21444762 21444762))) (.spC (.spT (.lf 26677030 26677030) (.lf 29194258 29343370)) (.spT (.lf 26664082 26664082) (.lf 29180010 29329122)))) (.spT (.spC (.spT (.spC (.spT (.lf 14915244 14915244) (.lf 16169563 16247166)) (.spT (.lf 14911696 14911696) (.lf 16169563 16247166))) (.lf 21434492 21434492)) (.spT (.spC (.spT (.lf 14908173 14908173) (.lf 16161667 16239276)) (.spT (.lf 14904675 14904675) (.lf 16161667 16239276))) (.lf 21424365 21424365))) (.spC (.spT (.lf 26651312 26651312) (.lf 29165762 29314858)) (.spT (.lf 26638721 26638721) (.lf 29151521 29300617))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14901201 14901201) (.lf 16153780 16231410)) (.spT (.lf 14897752 14897752) (.lf 16153780 16231410))) (.lf 21414380 21414380)) (.spT (.spC (.spT (.lf 14894328 14894328) (.lf 16153776 16223527)) (.spT (.lf 14890929 14890929) (.lf 16145892 16215643))) (.lf 21404538 21404538))) (.spC (.spT (.lf 26626306 26626306) (.lf 29137293 29282259)) (.spT (.lf 26614068 26614068) (.lf 29123066 29268032)))) (.spT (.spC (.spT (.spC (.spT (.lf 14887554 14887554) (.lf 16145892 16214123)) (.spT (.lf 14884204 14884204) (.lf 16138012 16214123))) (.lf 21394837 21394837)) (.spT (.spC (.spT (.lf 14880878 14880878) (.lf 16138012 16207512)) (.spT (.lf 14877577 14877577) (.lf 16138012 16207512))) (.lf 21385277 21385277))) (.spC (.spT (.lf 26602005 26602005) (.lf 29123066 29260401)) (.spT (.lf 26590119 26590119) (.lf 29108853 29246188)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241400282172882056955035648000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241245539667971384420673257472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241168168415516048153492062208, 0, true⟩) (by decide +kernel) c4_B0c_sub_195_p0 c4_B0c_sub_195_p1) c4_B0c_sub_195_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241322910920426720687854452736, 0, true⟩) (by decide +kernel) c4_B0c_sub_195_p3 c4_B0c_sub_195_p4) c4_B0c_sub_195_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241555024677792729489398038528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241477653425337393222216843264, 0, true⟩) (by decide +kernel) c4_B0c_sub_195_p6 c4_B0c_sub_195_p7) c4_B0c_sub_195_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241632395930248065756579233792, 0, true⟩) (by decide +kernel) c4_B0c_sub_195_p9 c4_B0c_sub_195_p10) c4_B0c_sub_195_p11)))

private theorem c4_B0c_sub_196_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14874300 14874300) (.lf 16130163 16198441)) (.spT (.lf 14871047 14871047) (.lf 16130163 16198441))) (.lf 21375857 21375857)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14867819 14867819) (.lf 16122291 16191836)) (.spT (.lf 14864616 14864616) (.lf 16122291 16191836))) (.lf 21366579 21366579)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26578407 26578407) (.lf 29094695 29232010)) (.spT (.lf 26566870 26566870) (.lf 29080496 29217810))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14861436 14861436) (.lf 16114419 16183002)) (.spT (.lf 14858281 14858281) (.lf 16114419 16183002))) (.lf 21357439 21357439)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14855151 14855151) (.lf 16106550 16175137)) (.spT (.lf 14852044 14852044) (.lf 16106550 16175137))) (.lf 21348440 21348440)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩ ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26555506 26555506) (.lf 29066296 29199517)) (.spT (.lf 26544316 26544316) (.lf 29052104 29185325))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14848962 14848962) (.lf 16106547 16175153)) (.spT (.lf 14845903 14845903) (.lf 16098686 16167293))) (.lf 21339579 21339579)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14842869 14842869) (.lf 16098682 16167293)) (.spT (.lf 14839859 14839859) (.lf 16098682 16159436))) (.lf 21330858 21330858)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩ ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26533299 26533299) (.lf 29052097 29171100)) (.spT (.lf 26522455 26522455) (.lf 29037918 29156921))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14836873 14836873) (.lf 16090825 16155367)) (.spT (.lf 14833911 14833911) (.lf 16090825 16155367))) (.lf 21322274 21322274)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14830973 14830973) (.lf 16082968 16147516)) (.spT (.lf 14828059 14828059) (.lf 16082968 16147516))) (.lf 21313828 21313828)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_196_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26511782 26511782) (.lf 29023739 29149327)) (.spT (.lf 26501281 26501281) (.lf 29009568 29135155))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_196 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14874300 14874300) (.lf 16130163 16198441)) (.spT (.lf 14871047 14871047) (.lf 16130163 16198441))) (.lf 21375857 21375857)) (.spT (.spC (.spT (.lf 14867819 14867819) (.lf 16122291 16191836)) (.spT (.lf 14864616 14864616) (.lf 16122291 16191836))) (.lf 21366579 21366579))) (.spC (.spT (.lf 26578407 26578407) (.lf 29094695 29232010)) (.spT (.lf 26566870 26566870) (.lf 29080496 29217810)))) (.spT (.spC (.spT (.spC (.spT (.lf 14861436 14861436) (.lf 16114419 16183002)) (.spT (.lf 14858281 14858281) (.lf 16114419 16183002))) (.lf 21357439 21357439)) (.spT (.spC (.spT (.lf 14855151 14855151) (.lf 16106550 16175137)) (.spT (.lf 14852044 14852044) (.lf 16106550 16175137))) (.lf 21348440 21348440))) (.spC (.spT (.lf 26555506 26555506) (.lf 29066296 29199517)) (.spT (.lf 26544316 26544316) (.lf 29052104 29185325))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14848962 14848962) (.lf 16106547 16175153)) (.spT (.lf 14845903 14845903) (.lf 16098686 16167293))) (.lf 21339579 21339579)) (.spT (.spC (.spT (.lf 14842869 14842869) (.lf 16098682 16167293)) (.spT (.lf 14839859 14839859) (.lf 16098682 16159436))) (.lf 21330858 21330858))) (.spC (.spT (.lf 26533299 26533299) (.lf 29052097 29171100)) (.spT (.lf 26522455 26522455) (.lf 29037918 29156921)))) (.spT (.spC (.spT (.spC (.spT (.lf 14836873 14836873) (.lf 16090825 16155367)) (.spT (.lf 14833911 14833911) (.lf 16090825 16155367))) (.lf 21322274 21322274)) (.spT (.spC (.spT (.lf 14830973 14830973) (.lf 16082968 16147516)) (.spT (.lf 14828059 14828059) (.lf 16082968 16147516))) (.lf 21313828 21313828))) (.spC (.spT (.lf 26511782 26511782) (.lf 29023739 29149327)) (.spT (.lf 26501281 26501281) (.lf 29009568 29135155)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242019252192524747092485210112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241864509687614074558122819584, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241787138435158738290941624320, 0, true⟩) (by decide +kernel) c4_B0c_sub_196_p0 c4_B0c_sub_196_p1) c4_B0c_sub_196_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241941880940069410825304014848, 0, true⟩) (by decide +kernel) c4_B0c_sub_196_p3 c4_B0c_sub_196_p4) c4_B0c_sub_196_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242173994697435419626847600640, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242096623444980083359666405376, 0, true⟩) (by decide +kernel) c4_B0c_sub_196_p6 c4_B0c_sub_196_p7) c4_B0c_sub_196_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242251365949890755894028795904, 0, true⟩) (by decide +kernel) c4_B0c_sub_196_p9 c4_B0c_sub_196_p10) c4_B0c_sub_196_p11)))

private theorem c4_B0c_sub_197_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14825168 14825168) (.lf 16076928 16140420)) (.spT (.lf 14822302 14822302) (.lf 16076928 16140420))) (.lf 21305520 21305520)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14819459 14819459) (.lf 16076925 16140421)) (.spT (.lf 14816641 14816641) (.lf 16069078 16132575))) (.lf 21297349 21297349)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26490951 26490951) (.lf 29012832 29124135)) (.spT (.lf 26480791 26480791) (.lf 28998673 29109975))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14813846 14813846) (.lf 16069078 16126992)) (.spT (.lf 14811075 14811075) (.lf 16069078 16126992))) (.lf 21289315 21289315)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14808327 14808327) (.lf 16061236 16119153)) (.spT (.lf 14805603 14805603) (.lf 16061236 16119153))) (.lf 21281418 21281418)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩ ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26470802 26470802) (.lf 28984513 29095798)) (.spT (.lf 26460982 26460982) (.lf 28970368 29081652))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14802903 14802903) (.lf 16061244 16118202)) (.spT (.lf 14800227 14800227) (.lf 16053405 16110363))) (.lf 21273656 21273656)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14797574 14797574) (.lf 16053405 16110363)) (.spT (.lf 14794945 14794945) (.lf 16053405 16110363))) (.lf 21266031 21266031)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩ ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26451332 26451332) (.lf 28970382 29077595)) (.spT (.lf 26441850 26441850) (.lf 28956243 29063456))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14792339 14792339) (.lf 16045566 16100994)) (.spT (.lf 14789757 14789757) (.lf 16045566 16100994))) (.lf 21258541 21258541)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14787198 14787198) (.lf 16045563 16100994)) (.spT (.lf 14784663 14784663) (.lf 16037732 16093163))) (.lf 21251186 21251186)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_197_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26432537 26432537) (.lf 28942104 29055883)) (.spT (.lf 26423392 26423392) (.lf 28942104 29041751))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_197 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14825168 14825168) (.lf 16076928 16140420)) (.spT (.lf 14822302 14822302) (.lf 16076928 16140420))) (.lf 21305520 21305520)) (.spT (.spC (.spT (.lf 14819459 14819459) (.lf 16076925 16140421)) (.spT (.lf 14816641 14816641) (.lf 16069078 16132575))) (.lf 21297349 21297349))) (.spC (.spT (.lf 26490951 26490951) (.lf 29012832 29124135)) (.spT (.lf 26480791 26480791) (.lf 28998673 29109975)))) (.spT (.spC (.spT (.spC (.spT (.lf 14813846 14813846) (.lf 16069078 16126992)) (.spT (.lf 14811075 14811075) (.lf 16069078 16126992))) (.lf 21289315 21289315)) (.spT (.spC (.spT (.lf 14808327 14808327) (.lf 16061236 16119153)) (.spT (.lf 14805603 14805603) (.lf 16061236 16119153))) (.lf 21281418 21281418))) (.spC (.spT (.lf 26470802 26470802) (.lf 28984513 29095798)) (.spT (.lf 26460982 26460982) (.lf 28970368 29081652))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14802903 14802903) (.lf 16061244 16118202)) (.spT (.lf 14800227 14800227) (.lf 16053405 16110363))) (.lf 21273656 21273656)) (.spT (.spC (.spT (.lf 14797574 14797574) (.lf 16053405 16110363)) (.spT (.lf 14794945 14794945) (.lf 16053405 16110363))) (.lf 21266031 21266031))) (.spC (.spT (.lf 26451332 26451332) (.lf 28970382 29077595)) (.spT (.lf 26441850 26441850) (.lf 28956243 29063456)))) (.spT (.spC (.spT (.spC (.spT (.lf 14792339 14792339) (.lf 16045566 16100994)) (.spT (.lf 14789757 14789757) (.lf 16045566 16100994))) (.lf 21258541 21258541)) (.spT (.spC (.spT (.lf 14787198 14787198) (.lf 16045563 16100994)) (.spT (.lf 14784663 14784663) (.lf 16037732 16093163))) (.lf 21251186 21251186))) (.spC (.spT (.lf 26432537 26432537) (.lf 28942104 29055883)) (.spT (.lf 26423392 26423392) (.lf 28942104 29041751)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242638222212167437229934772224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242483479707256764695572381696, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242406108454801428428391186432, 0, true⟩) (by decide +kernel) c4_B0c_sub_197_p0 c4_B0c_sub_197_p1) c4_B0c_sub_197_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242560850959712100962753576960, 0, true⟩) (by decide +kernel) c4_B0c_sub_197_p3 c4_B0c_sub_197_p4) c4_B0c_sub_197_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242792964717078109764297162752, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242715593464622773497115967488, 0, true⟩) (by decide +kernel) c4_B0c_sub_197_p6 c4_B0c_sub_197_p7) c4_B0c_sub_197_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242870335969533446031478358016, 0, true⟩) (by decide +kernel) c4_B0c_sub_197_p9 c4_B0c_sub_197_p10) c4_B0c_sub_197_p11)))

private theorem c4_B0c_sub_198_p0 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14782151 14782151) (.lf 16037732 16089676)) (.spT (.lf 14779663 14779663) (.lf 16037732 16089676))) (.lf 21243965 21243965)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p1 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14777198 14777198) (.lf 16029893 16085635)) (.spT (.lf 14774756 14774756) (.lf 16029893 16085635))) (.lf 21236880 21236880)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p2 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26414414 26414414) (.lf 28927972 29037677)) (.spT (.lf 26405604 26405604) (.lf 28927972 29023552))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p3 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14772338 14772338) (.lf 16029901 16077543)) (.spT (.lf 14769943 14769943) (.lf 16029901 16077543))) (.lf 21229928 21229928)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p4 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14767571 14767571) (.lf 16022077 16076284)) (.spT (.lf 14765222 14765222) (.lf 16022077 16068461))) (.lf 21223110 21223110)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p5 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩ ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26396961 26396961) (.lf 28913847 29009413)) (.spT (.lf 26388484 26388484) (.lf 28899736 28995302))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p6 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14762897 14762897) (.lf 16022077 16074059)) (.spT (.lf 14760595 14760595) (.lf 16014258 16066240))) (.lf 21216426 21216426)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p7 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14758316 14758316) (.lf 16014258 16059679)) (.spT (.lf 14756060 14756060) (.lf 16014258 16059679))) (.lf 21209876 21209876)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p8 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩ ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26380173 26380173) (.lf 28899736 28995289)) (.spT (.lf 26372028 26372028) (.lf 28885632 28981185))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p9 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14753828 14753828) (.lf 16014254 16058148)) (.spT (.lf 14751618 14751618) (.lf 16006439 16058148))) (.lf 21203458 21203458)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p10 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14749432 14749432) (.lf 16006439 16050333)) (.spT (.lf 14747269 14747269) (.lf 16006439 16050333))) (.lf 21197173 21197173)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_198_p11 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26364048 26364048) (.lf 28885625 28969580)) (.spT (.lf 26356233 26356233) (.lf 28871527 28955482))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_198 :
    evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14782151 14782151) (.lf 16037732 16089676)) (.spT (.lf 14779663 14779663) (.lf 16037732 16089676))) (.lf 21243965 21243965)) (.spT (.spC (.spT (.lf 14777198 14777198) (.lf 16029893 16085635)) (.spT (.lf 14774756 14774756) (.lf 16029893 16085635))) (.lf 21236880 21236880))) (.spC (.spT (.lf 26414414 26414414) (.lf 28927972 29037677)) (.spT (.lf 26405604 26405604) (.lf 28927972 29023552)))) (.spT (.spC (.spT (.spC (.spT (.lf 14772338 14772338) (.lf 16029901 16077543)) (.spT (.lf 14769943 14769943) (.lf 16029901 16077543))) (.lf 21229928 21229928)) (.spT (.spC (.spT (.lf 14767571 14767571) (.lf 16022077 16076284)) (.spT (.lf 14765222 14765222) (.lf 16022077 16068461))) (.lf 21223110 21223110))) (.spC (.spT (.lf 26396961 26396961) (.lf 28913847 29009413)) (.spT (.lf 26388484 26388484) (.lf 28899736 28995302))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14762897 14762897) (.lf 16022077 16074059)) (.spT (.lf 14760595 14760595) (.lf 16014258 16066240))) (.lf 21216426 21216426)) (.spT (.spC (.spT (.lf 14758316 14758316) (.lf 16014258 16059679)) (.spT (.lf 14756060 14756060) (.lf 16014258 16059679))) (.lf 21209876 21209876))) (.spC (.spT (.lf 26380173 26380173) (.lf 28899736 28995289)) (.spT (.lf 26372028 26372028) (.lf 28885632 28981185)))) (.spT (.spC (.spT (.spC (.spT (.lf 14753828 14753828) (.lf 16014254 16058148)) (.spT (.lf 14751618 14751618) (.lf 16006439 16058148))) (.lf 21203458 21203458)) (.spT (.spC (.spT (.lf 14749432 14749432) (.lf 16006439 16050333)) (.spT (.lf 14747269 14747269) (.lf 16006439 16050333))) (.lf 21197173 21197173))) (.spC (.spT (.lf 26364048 26364048) (.lf 28885625 28969580)) (.spT (.lf 26356233 26356233) (.lf 28871527 28955482)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243257192231810127367384334336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243102449726899454833021943808, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243025078474444118565840748544, 0, true⟩) (by decide +kernel) c4_B0c_sub_198_p0 c4_B0c_sub_198_p1) c4_B0c_sub_198_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243179820979354791100203139072, 0, true⟩) (by decide +kernel) c4_B0c_sub_198_p3 c4_B0c_sub_198_p4) c4_B0c_sub_198_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243411934736720799901746724864, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243334563484265463634565529600, 0, true⟩) (by decide +kernel) c4_B0c_sub_198_p6 c4_B0c_sub_198_p7) c4_B0c_sub_198_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243489305989176136168927920128, 0, true⟩) (by decide +kernel) c4_B0c_sub_198_p9 c4_B0c_sub_198_p10) c4_B0c_sub_198_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14929685 14929685) (.lf 16185361 16264217)) (.spT (.lf 14926037 14926037) (.lf 16185361 16264217))) (.lf 21455176 21455176)) (.spT (.spC (.spT (.lf 14922414 14922414) (.lf 16177462 16255046)) (.spT (.lf 14918817 14918817) (.lf 16177462 16255046))) (.lf 21444762 21444762))) (.spC (.spT (.lf 26677030 26677030) (.lf 29194258 29343370)) (.spT (.lf 26664082 26664082) (.lf 29180010 29329122)))) (.spT (.spC (.spT (.spC (.spT (.lf 14915244 14915244) (.lf 16169563 16247166)) (.spT (.lf 14911696 14911696) (.lf 16169563 16247166))) (.lf 21434492 21434492)) (.spT (.spC (.spT (.lf 14908173 14908173) (.lf 16161667 16239276)) (.spT (.lf 14904675 14904675) (.lf 16161667 16239276))) (.lf 21424365 21424365))) (.spC (.spT (.lf 26651312 26651312) (.lf 29165762 29314858)) (.spT (.lf 26638721 26638721) (.lf 29151521 29300617))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14901201 14901201) (.lf 16153780 16231410)) (.spT (.lf 14897752 14897752) (.lf 16153780 16231410))) (.lf 21414380 21414380)) (.spT (.spC (.spT (.lf 14894328 14894328) (.lf 16153776 16223527)) (.spT (.lf 14890929 14890929) (.lf 16145892 16215643))) (.lf 21404538 21404538))) (.spC (.spT (.lf 26626306 26626306) (.lf 29137293 29282259)) (.spT (.lf 26614068 26614068) (.lf 29123066 29268032)))) (.spT (.spC (.spT (.spC (.spT (.lf 14887554 14887554) (.lf 16145892 16214123)) (.spT (.lf 14884204 14884204) (.lf 16138012 16214123))) (.lf 21394837 21394837)) (.spT (.spC (.spT (.lf 14880878 14880878) (.lf 16138012 16207512)) (.spT (.lf 14877577 14877577) (.lf 16138012 16207512))) (.lf 21385277 21385277))) (.spC (.spT (.lf 26602005 26602005) (.lf 29123066 29260401)) (.spT (.lf 26590119 26590119) (.lf 29108853 29246188)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423241709767182703402023760429056, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14874300 14874300) (.lf 16130163 16198441)) (.spT (.lf 14871047 14871047) (.lf 16130163 16198441))) (.lf 21375857 21375857)) (.spT (.spC (.spT (.lf 14867819 14867819) (.lf 16122291 16191836)) (.spT (.lf 14864616 14864616) (.lf 16122291 16191836))) (.lf 21366579 21366579))) (.spC (.spT (.lf 26578407 26578407) (.lf 29094695 29232010)) (.spT (.lf 26566870 26566870) (.lf 29080496 29217810)))) (.spT (.spC (.spT (.spC (.spT (.lf 14861436 14861436) (.lf 16114419 16183002)) (.spT (.lf 14858281 14858281) (.lf 16114419 16183002))) (.lf 21357439 21357439)) (.spT (.spC (.spT (.lf 14855151 14855151) (.lf 16106550 16175137)) (.spT (.lf 14852044 14852044) (.lf 16106550 16175137))) (.lf 21348440 21348440))) (.spC (.spT (.lf 26555506 26555506) (.lf 29066296 29199517)) (.spT (.lf 26544316 26544316) (.lf 29052104 29185325))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14848962 14848962) (.lf 16106547 16175153)) (.spT (.lf 14845903 14845903) (.lf 16098686 16167293))) (.lf 21339579 21339579)) (.spT (.spC (.spT (.lf 14842869 14842869) (.lf 16098682 16167293)) (.spT (.lf 14839859 14839859) (.lf 16098682 16159436))) (.lf 21330858 21330858))) (.spC (.spT (.lf 26533299 26533299) (.lf 29052097 29171100)) (.spT (.lf 26522455 26522455) (.lf 29037918 29156921)))) (.spT (.spC (.spT (.spC (.spT (.lf 14836873 14836873) (.lf 16090825 16155367)) (.spT (.lf 14833911 14833911) (.lf 16090825 16155367))) (.lf 21322274 21322274)) (.spT (.spC (.spT (.lf 14830973 14830973) (.lf 16082968 16147516)) (.spT (.lf 14828059 14828059) (.lf 16082968 16147516))) (.lf 21313828 21313828))) (.spC (.spT (.lf 26511782 26511782) (.lf 29023739 29149327)) (.spT (.lf 26501281 26501281) (.lf 29009568 29135155)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14825168 14825168) (.lf 16076928 16140420)) (.spT (.lf 14822302 14822302) (.lf 16076928 16140420))) (.lf 21305520 21305520)) (.spT (.spC (.spT (.lf 14819459 14819459) (.lf 16076925 16140421)) (.spT (.lf 14816641 14816641) (.lf 16069078 16132575))) (.lf 21297349 21297349))) (.spC (.spT (.lf 26490951 26490951) (.lf 29012832 29124135)) (.spT (.lf 26480791 26480791) (.lf 28998673 29109975)))) (.spT (.spC (.spT (.spC (.spT (.lf 14813846 14813846) (.lf 16069078 16126992)) (.spT (.lf 14811075 14811075) (.lf 16069078 16126992))) (.lf 21289315 21289315)) (.spT (.spC (.spT (.lf 14808327 14808327) (.lf 16061236 16119153)) (.spT (.lf 14805603 14805603) (.lf 16061236 16119153))) (.lf 21281418 21281418))) (.spC (.spT (.lf 26470802 26470802) (.lf 28984513 29095798)) (.spT (.lf 26460982 26460982) (.lf 28970368 29081652))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14802903 14802903) (.lf 16061244 16118202)) (.spT (.lf 14800227 14800227) (.lf 16053405 16110363))) (.lf 21273656 21273656)) (.spT (.spC (.spT (.lf 14797574 14797574) (.lf 16053405 16110363)) (.spT (.lf 14794945 14794945) (.lf 16053405 16110363))) (.lf 21266031 21266031))) (.spC (.spT (.lf 26451332 26451332) (.lf 28970382 29077595)) (.spT (.lf 26441850 26441850) (.lf 28956243 29063456)))) (.spT (.spC (.spT (.spC (.spT (.lf 14792339 14792339) (.lf 16045566 16100994)) (.spT (.lf 14789757 14789757) (.lf 16045566 16100994))) (.lf 21258541 21258541)) (.spT (.spC (.spT (.lf 14787198 14787198) (.lf 16045563 16100994)) (.spT (.lf 14784663 14784663) (.lf 16037732 16093163))) (.lf 21251186 21251186))) (.spC (.spT (.lf 26432537 26432537) (.lf 28942104 29055883)) (.spT (.lf 26423392 26423392) (.lf 28942104 29041751)))))) = true) ∧
    (evalC4Tree fn4_B0c_s2_1 ⟨6277101735386680763835789423242947707221988782298659553280, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14782151 14782151) (.lf 16037732 16089676)) (.spT (.lf 14779663 14779663) (.lf 16037732 16089676))) (.lf 21243965 21243965)) (.spT (.spC (.spT (.lf 14777198 14777198) (.lf 16029893 16085635)) (.spT (.lf 14774756 14774756) (.lf 16029893 16085635))) (.lf 21236880 21236880))) (.spC (.spT (.lf 26414414 26414414) (.lf 28927972 29037677)) (.spT (.lf 26405604 26405604) (.lf 28927972 29023552)))) (.spT (.spC (.spT (.spC (.spT (.lf 14772338 14772338) (.lf 16029901 16077543)) (.spT (.lf 14769943 14769943) (.lf 16029901 16077543))) (.lf 21229928 21229928)) (.spT (.spC (.spT (.lf 14767571 14767571) (.lf 16022077 16076284)) (.spT (.lf 14765222 14765222) (.lf 16022077 16068461))) (.lf 21223110 21223110))) (.spC (.spT (.lf 26396961 26396961) (.lf 28913847 29009413)) (.spT (.lf 26388484 26388484) (.lf 28899736 28995302))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14762897 14762897) (.lf 16022077 16074059)) (.spT (.lf 14760595 14760595) (.lf 16014258 16066240))) (.lf 21216426 21216426)) (.spT (.spC (.spT (.lf 14758316 14758316) (.lf 16014258 16059679)) (.spT (.lf 14756060 14756060) (.lf 16014258 16059679))) (.lf 21209876 21209876))) (.spC (.spT (.lf 26380173 26380173) (.lf 28899736 28995289)) (.spT (.lf 26372028 26372028) (.lf 28885632 28981185)))) (.spT (.spC (.spT (.spC (.spT (.lf 14753828 14753828) (.lf 16014254 16058148)) (.spT (.lf 14751618 14751618) (.lf 16006439 16058148))) (.lf 21203458 21203458)) (.spT (.spC (.spT (.lf 14749432 14749432) (.lf 16006439 16050333)) (.spT (.lf 14747269 14747269) (.lf 16006439 16050333))) (.lf 21197173 21197173))) (.spC (.spT (.lf 26364048 26364048) (.lf 28885625 28969580)) (.spT (.lf 26356233 26356233) (.lf 28871527 28955482)))))) = true) :=
  ⟨c4_B0c_sub_195, c4_B0c_sub_196, c4_B0c_sub_197, c4_B0c_sub_198⟩
