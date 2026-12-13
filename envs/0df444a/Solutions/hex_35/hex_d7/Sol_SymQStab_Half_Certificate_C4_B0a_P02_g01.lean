-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:46:55.862653+00:00
-- url     : https://prove2.me/submissions/249080a8-43f1-4d2c-8c0b-d9710849f4db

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

private theorem c4_B0a_sub_42_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11673434 11673434) (.lf 12796894 12846844)) (.spT (.lf 11648125 11648125) (.lf 12771937 12821886))) (.lf 17403989 17403989)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11622957 11622957) (.lf 12746958 12794715)) (.spT (.lf 11597928 11597928) (.lf 12722086 12769843))) (.lf 17358182 17358182)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21998571 21998571) (.lf 24230458 24366719)) (.spT (.lf 21956387 21956387) (.lf 24183133 24319394))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11573036 11573036) (.lf 12696156 12744657)) (.spT (.lf 11548282 11548282) (.lf 12677604 12726104))) (.lf 17312917 17312917)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11523663 11523663) (.lf 12652903 12700333)) (.spT (.lf 11499178 11499178) (.lf 12628238 12675668))) (.lf 17268185 17268185)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩ ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21914737 21914737) (.lf 24147777 24279388)) (.spT (.lf 21873611 21873611) (.lf 24112422 24244032))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11474827 11474827) (.lf 12603621 12650559)) (.spT (.lf 11450608 11450608) (.lf 12579029 12625966))) (.lf 17223979 17223979)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11426521 11426521) (.lf 12552257 12604253)) (.spT (.lf 11402563 11402563) (.lf 12533888 12579761))) (.lf 17180288 17180288)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩ ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21833000 21833000) (.lf 24077169 24209111)) (.spT (.lf 21792897 21792897) (.lf 24041985 24162200))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11378735 11378735) (.lf 12507907 12559567)) (.spT (.lf 11355035 11355035) (.lf 12483489 12535149))) (.lf 17137104 17137104)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11331461 11331461) (.lf 12463002 12509739)) (.spT (.lf 11308014 11308014) (.lf 12438695 12485433))) (.lf 17094420 17094420)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_42_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21753293 21753293) (.lf 24000602 24122792)) (.spT (.lf 21714179 21714179) (.lf 23953726 24087635))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_42 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11673434 11673434) (.lf 12796894 12846844)) (.spT (.lf 11648125 11648125) (.lf 12771937 12821886))) (.lf 17403989 17403989)) (.spT (.spC (.spT (.lf 11622957 11622957) (.lf 12746958 12794715)) (.spT (.lf 11597928 11597928) (.lf 12722086 12769843))) (.lf 17358182 17358182))) (.spC (.spT (.lf 21998571 21998571) (.lf 24230458 24366719)) (.spT (.lf 21956387 21956387) (.lf 24183133 24319394)))) (.spT (.spC (.spT (.spC (.spT (.lf 11573036 11573036) (.lf 12696156 12744657)) (.spT (.lf 11548282 11548282) (.lf 12677604 12726104))) (.lf 17312917 17312917)) (.spT (.spC (.spT (.lf 11523663 11523663) (.lf 12652903 12700333)) (.spT (.lf 11499178 11499178) (.lf 12628238 12675668))) (.lf 17268185 17268185))) (.spC (.spT (.lf 21914737 21914737) (.lf 24147777 24279388)) (.spT (.lf 21873611 21873611) (.lf 24112422 24244032))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11474827 11474827) (.lf 12603621 12650559)) (.spT (.lf 11450608 11450608) (.lf 12579029 12625966))) (.lf 17223979 17223979)) (.spT (.spC (.spT (.lf 11426521 11426521) (.lf 12552257 12604253)) (.spT (.lf 11402563 11402563) (.lf 12533888 12579761))) (.lf 17180288 17180288))) (.spC (.spT (.lf 21833000 21833000) (.lf 24077169 24209111)) (.spT (.lf 21792897 21792897) (.lf 24041985 24162200)))) (.spT (.spC (.spT (.spC (.spT (.lf 11378735 11378735) (.lf 12507907 12559567)) (.spT (.lf 11355035 11355035) (.lf 12483489 12535149))) (.lf 17137104 17137104)) (.spT (.spC (.spT (.lf 11331461 11331461) (.lf 12463002 12509739)) (.spT (.lf 11308014 11308014) (.lf 12438695 12485433))) (.lf 17094420 17094420))) (.spC (.spT (.lf 21753293 21753293) (.lf 24000602 24122792)) (.spT (.lf 21714179 21714179) (.lf 23953726 24087635)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209407269282600510475611406336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209387926469486676408816107520, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209378255062929759375418458112, 0, true⟩) (by decide +kernel) c4_B0a_sub_42_p0 c4_B0a_sub_42_p1) c4_B0a_sub_42_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209397597876043593442213756928, 0, true⟩) (by decide +kernel) c4_B0a_sub_42_p3 c4_B0a_sub_42_p4) c4_B0a_sub_42_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209426612095714344542406705152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209416940689157427509009055744, 0, true⟩) (by decide +kernel) c4_B0a_sub_42_p6 c4_B0a_sub_42_p7) c4_B0a_sub_42_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209436283502271261575804354560, 0, true⟩) (by decide +kernel) c4_B0a_sub_42_p9 c4_B0a_sub_42_p10) c4_B0a_sub_42_p11)))

private theorem c4_B0a_sub_43_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11284691 11284691) (.lf 12414767 12465163)) (.spT (.lf 11261493 11261493) (.lf 12390531 12440927))) (.lf 17052227 17052227)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11238417 11238417) (.lf 12367841 12418301)) (.spT (.lf 11215464 11215464) (.lf 12349759 12400219))) (.lf 17010517 17010517)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21675547 21675547) (.lf 23919348 24050949)) (.spT (.lf 21637390 21637390) (.lf 23884344 24015945))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11192631 11192631) (.lf 12325524 12373954)) (.spT (.lf 11169919 11169919) (.lf 12301532 12349963))) (.lf 16969282 16969282)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11147325 11147325) (.lf 12277480 12333082)) (.spT (.lf 11124850 11124850) (.lf 12259548 12309173))) (.lf 16928515 16928515)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩ ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21599699 21599699) (.lf 23849340 23983002)) (.spT (.lf 21562468 21562468) (.lf 23814472 23948135))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11102492 11102492) (.lf 12233994 12284067)) (.spT (.lf 11080250 11080250) (.lf 12216108 12266181))) (.lf 16888208 16888208)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11058124 11058124) (.lf 12192289 12242377)) (.spT (.lf 11036112 11036112) (.lf 12174446 12224535))) (.lf 16848354 16848354)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩ ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21525688 21525688) (.lf 23784846 23906619)) (.spT (.lf 21489353 21489353) (.lf 23738391 23871778))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11014214 11014214) (.lf 12154878 12198902)) (.spT (.lf 10992428 10992428) (.lf 12131161 12181115))) (.lf 16808945 16808945)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10970755 10970755) (.lf 12107548 12156426)) (.spT (.lf 10949192 10949192) (.lf 12083901 12132779))) (.lf 16769976 16769976)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_43_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21453456 21453456) (.lf 23715254 23834325)) (.spT (.lf 21417989 21417989) (.lf 23680549 23799620))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_43 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11284691 11284691) (.lf 12414767 12465163)) (.spT (.lf 11261493 11261493) (.lf 12390531 12440927))) (.lf 17052227 17052227)) (.spT (.spC (.spT (.lf 11238417 11238417) (.lf 12367841 12418301)) (.spT (.lf 11215464 11215464) (.lf 12349759 12400219))) (.lf 17010517 17010517))) (.spC (.spT (.lf 21675547 21675547) (.lf 23919348 24050949)) (.spT (.lf 21637390 21637390) (.lf 23884344 24015945)))) (.spT (.spC (.spT (.spC (.spT (.lf 11192631 11192631) (.lf 12325524 12373954)) (.spT (.lf 11169919 11169919) (.lf 12301532 12349963))) (.lf 16969282 16969282)) (.spT (.spC (.spT (.lf 11147325 11147325) (.lf 12277480 12333082)) (.spT (.lf 11124850 11124850) (.lf 12259548 12309173))) (.lf 16928515 16928515))) (.spC (.spT (.lf 21599699 21599699) (.lf 23849340 23983002)) (.spT (.lf 21562468 21562468) (.lf 23814472 23948135))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11102492 11102492) (.lf 12233994 12284067)) (.spT (.lf 11080250 11080250) (.lf 12216108 12266181))) (.lf 16888208 16888208)) (.spT (.spC (.spT (.lf 11058124 11058124) (.lf 12192289 12242377)) (.spT (.lf 11036112 11036112) (.lf 12174446 12224535))) (.lf 16848354 16848354))) (.spC (.spT (.lf 21525688 21525688) (.lf 23784846 23906619)) (.spT (.lf 21489353 21489353) (.lf 23738391 23871778)))) (.spT (.spC (.spT (.spC (.spT (.lf 11014214 11014214) (.lf 12154878 12198902)) (.spT (.lf 10992428 10992428) (.lf 12131161 12181115))) (.lf 16808945 16808945)) (.spT (.spC (.spT (.lf 10970755 10970755) (.lf 12107548 12156426)) (.spT (.lf 10949192 10949192) (.lf 12083901 12132779))) (.lf 16769976 16769976))) (.spC (.spT (.lf 21453456 21453456) (.lf 23715254 23834325)) (.spT (.lf 21417989 21417989) (.lf 23680549 23799620)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209484640535055846742792601600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209465297721942012675997302784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209455626315385095642599653376, 0, true⟩) (by decide +kernel) c4_B0a_sub_43_p0 c4_B0a_sub_43_p1) c4_B0a_sub_43_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209474969128498929709394952192, 0, true⟩) (by decide +kernel) c4_B0a_sub_43_p3 c4_B0a_sub_43_p4) c4_B0a_sub_43_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209503983348169680809587900416, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209494311941612763776190251008, 0, true⟩) (by decide +kernel) c4_B0a_sub_43_p6 c4_B0a_sub_43_p7) c4_B0a_sub_43_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209513654754726597842985549824, 0, true⟩) (by decide +kernel) c4_B0a_sub_43_p9 c4_B0a_sub_43_p10) c4_B0a_sub_43_p11)))

private theorem c4_B0a_sub_44_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10927739 10927739) (.lf 12062732 12112625)) (.spT (.lf 10906396 10906396) (.lf 12050940 12094937))) (.lf 16731439 16731439)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10885161 10885161) (.lf 12022943 12072864)) (.spT (.lf 10864034 10864034) (.lf 12005340 12049394))) (.lf 16693327 16693327)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21382946 21382946) (.lf 23653105 23774029)) (.spT (.lf 21348321 21348321) (.lf 23618491 23739415))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10843013 10843013) (.lf 11985995 12032671)) (.spT (.lf 10822099 10822099) (.lf 11962596 12009273))) (.lf 16655633 16655633)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10801289 10801289) (.lf 11940548 11987285)) (.spT (.lf 10780584 10780584) (.lf 11923091 11969828))) (.lf 16618352 16618352)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩ ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21314106 21314106) (.lf 23572378 23693175)) (.spT (.lf 21280295 21280295) (.lf 23549380 23670178))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10759983 10759983) (.lf 11903764 11948293)) (.spT (.lf 10739484 10739484) (.lf 11886352 11930882))) (.lf 16581477 16581477)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10719087 10719087) (.lf 11863207 11907765)) (.spT (.lf 10698792 10698792) (.lf 11845838 11890396))) (.lf 16545002 16545002)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩ ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21246882 21246882) (.lf 23517338 23637991)) (.spT (.lf 21213862 21213862) (.lf 23482922 23603575))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10678597 10678597) (.lf 11822736 11869769)) (.spT (.lf 10658502 10658502) (.lf 11799644 11846678))) (.lf 16508920 16508920)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10638506 10638506) (.lf 11782382 11829444)) (.spT (.lf 10618608 10618608) (.lf 11765106 11812168))) (.lf 16473227 16473227)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_44_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21181227 21181227) (.lf 23462398 23582925)) (.spT (.lf 21148972 21148972) (.lf 23428046 23548573))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_44 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10927739 10927739) (.lf 12062732 12112625)) (.spT (.lf 10906396 10906396) (.lf 12050940 12094937))) (.lf 16731439 16731439)) (.spT (.spC (.spT (.lf 10885161 10885161) (.lf 12022943 12072864)) (.spT (.lf 10864034 10864034) (.lf 12005340 12049394))) (.lf 16693327 16693327))) (.spC (.spT (.lf 21382946 21382946) (.lf 23653105 23774029)) (.spT (.lf 21348321 21348321) (.lf 23618491 23739415)))) (.spT (.spC (.spT (.spC (.spT (.lf 10843013 10843013) (.lf 11985995 12032671)) (.spT (.lf 10822099 10822099) (.lf 11962596 12009273))) (.lf 16655633 16655633)) (.spT (.spC (.spT (.lf 10801289 10801289) (.lf 11940548 11987285)) (.spT (.lf 10780584 10780584) (.lf 11923091 11969828))) (.lf 16618352 16618352))) (.spC (.spT (.lf 21314106 21314106) (.lf 23572378 23693175)) (.spT (.lf 21280295 21280295) (.lf 23549380 23670178))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10759983 10759983) (.lf 11903764 11948293)) (.spT (.lf 10739484 10739484) (.lf 11886352 11930882))) (.lf 16581477 16581477)) (.spT (.spC (.spT (.lf 10719087 10719087) (.lf 11863207 11907765)) (.spT (.lf 10698792 10698792) (.lf 11845838 11890396))) (.lf 16545002 16545002))) (.spC (.spT (.lf 21246882 21246882) (.lf 23517338 23637991)) (.spT (.lf 21213862 21213862) (.lf 23482922 23603575)))) (.spT (.spC (.spT (.spC (.spT (.lf 10678597 10678597) (.lf 11822736 11869769)) (.spT (.lf 10658502 10658502) (.lf 11799644 11846678))) (.lf 16508920 16508920)) (.spT (.spC (.spT (.lf 10638506 10638506) (.lf 11782382 11829444)) (.spT (.lf 10618608 10618608) (.lf 11765106 11812168))) (.lf 16473227 16473227))) (.spC (.spT (.lf 21181227 21181227) (.lf 23462398 23582925)) (.spT (.lf 21148972 21148972) (.lf 23428046 23548573)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209562011787511183009973796864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209542668974397348943178498048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209532997567840431909780848640, 0, true⟩) (by decide +kernel) c4_B0a_sub_44_p0 c4_B0a_sub_44_p1) c4_B0a_sub_44_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209552340380954265976576147456, 0, true⟩) (by decide +kernel) c4_B0a_sub_44_p3 c4_B0a_sub_44_p4) c4_B0a_sub_44_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209581354600625017076769095680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209571683194068100043371446272, 0, true⟩) (by decide +kernel) c4_B0a_sub_44_p6 c4_B0a_sub_44_p7) c4_B0a_sub_44_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209591026007181934110166745088, 0, true⟩) (by decide +kernel) c4_B0a_sub_44_p9 c4_B0a_sub_44_p10) c4_B0a_sub_44_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11673434 11673434) (.lf 12796894 12846844)) (.spT (.lf 11648125 11648125) (.lf 12771937 12821886))) (.lf 17403989 17403989)) (.spT (.spC (.spT (.lf 11622957 11622957) (.lf 12746958 12794715)) (.spT (.lf 11597928 11597928) (.lf 12722086 12769843))) (.lf 17358182 17358182))) (.spC (.spT (.lf 21998571 21998571) (.lf 24230458 24366719)) (.spT (.lf 21956387 21956387) (.lf 24183133 24319394)))) (.spT (.spC (.spT (.spC (.spT (.lf 11573036 11573036) (.lf 12696156 12744657)) (.spT (.lf 11548282 11548282) (.lf 12677604 12726104))) (.lf 17312917 17312917)) (.spT (.spC (.spT (.lf 11523663 11523663) (.lf 12652903 12700333)) (.spT (.lf 11499178 11499178) (.lf 12628238 12675668))) (.lf 17268185 17268185))) (.spC (.spT (.lf 21914737 21914737) (.lf 24147777 24279388)) (.spT (.lf 21873611 21873611) (.lf 24112422 24244032))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11474827 11474827) (.lf 12603621 12650559)) (.spT (.lf 11450608 11450608) (.lf 12579029 12625966))) (.lf 17223979 17223979)) (.spT (.spC (.spT (.lf 11426521 11426521) (.lf 12552257 12604253)) (.spT (.lf 11402563 11402563) (.lf 12533888 12579761))) (.lf 17180288 17180288))) (.spC (.spT (.lf 21833000 21833000) (.lf 24077169 24209111)) (.spT (.lf 21792897 21792897) (.lf 24041985 24162200)))) (.spT (.spC (.spT (.spC (.spT (.lf 11378735 11378735) (.lf 12507907 12559567)) (.spT (.lf 11355035 11355035) (.lf 12483489 12535149))) (.lf 17137104 17137104)) (.spT (.spC (.spT (.lf 11331461 11331461) (.lf 12463002 12509739)) (.spT (.lf 11308014 11308014) (.lf 12438695 12485433))) (.lf 17094420 17094420))) (.spC (.spT (.lf 21753293 21753293) (.lf 24000602 24122792)) (.spT (.lf 21714179 21714179) (.lf 23953726 24087635)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209445954908828178609202003968, 0, true⟩ ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11284691 11284691) (.lf 12414767 12465163)) (.spT (.lf 11261493 11261493) (.lf 12390531 12440927))) (.lf 17052227 17052227)) (.spT (.spC (.spT (.lf 11238417 11238417) (.lf 12367841 12418301)) (.spT (.lf 11215464 11215464) (.lf 12349759 12400219))) (.lf 17010517 17010517))) (.spC (.spT (.lf 21675547 21675547) (.lf 23919348 24050949)) (.spT (.lf 21637390 21637390) (.lf 23884344 24015945)))) (.spT (.spC (.spT (.spC (.spT (.lf 11192631 11192631) (.lf 12325524 12373954)) (.spT (.lf 11169919 11169919) (.lf 12301532 12349963))) (.lf 16969282 16969282)) (.spT (.spC (.spT (.lf 11147325 11147325) (.lf 12277480 12333082)) (.spT (.lf 11124850 11124850) (.lf 12259548 12309173))) (.lf 16928515 16928515))) (.spC (.spT (.lf 21599699 21599699) (.lf 23849340 23983002)) (.spT (.lf 21562468 21562468) (.lf 23814472 23948135))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11102492 11102492) (.lf 12233994 12284067)) (.spT (.lf 11080250 11080250) (.lf 12216108 12266181))) (.lf 16888208 16888208)) (.spT (.spC (.spT (.lf 11058124 11058124) (.lf 12192289 12242377)) (.spT (.lf 11036112 11036112) (.lf 12174446 12224535))) (.lf 16848354 16848354))) (.spC (.spT (.lf 21525688 21525688) (.lf 23784846 23906619)) (.spT (.lf 21489353 21489353) (.lf 23738391 23871778)))) (.spT (.spC (.spT (.spC (.spT (.lf 11014214 11014214) (.lf 12154878 12198902)) (.spT (.lf 10992428 10992428) (.lf 12131161 12181115))) (.lf 16808945 16808945)) (.spT (.spC (.spT (.lf 10970755 10970755) (.lf 12107548 12156426)) (.spT (.lf 10949192 10949192) (.lf 12083901 12132779))) (.lf 16769976 16769976))) (.spC (.spT (.lf 21453456 21453456) (.lf 23715254 23834325)) (.spT (.lf 21417989 21417989) (.lf 23680549 23799620)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209523326161283514876383199232, 0, true⟩ ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10927739 10927739) (.lf 12062732 12112625)) (.spT (.lf 10906396 10906396) (.lf 12050940 12094937))) (.lf 16731439 16731439)) (.spT (.spC (.spT (.lf 10885161 10885161) (.lf 12022943 12072864)) (.spT (.lf 10864034 10864034) (.lf 12005340 12049394))) (.lf 16693327 16693327))) (.spC (.spT (.lf 21382946 21382946) (.lf 23653105 23774029)) (.spT (.lf 21348321 21348321) (.lf 23618491 23739415)))) (.spT (.spC (.spT (.spC (.spT (.lf 10843013 10843013) (.lf 11985995 12032671)) (.spT (.lf 10822099 10822099) (.lf 11962596 12009273))) (.lf 16655633 16655633)) (.spT (.spC (.spT (.lf 10801289 10801289) (.lf 11940548 11987285)) (.spT (.lf 10780584 10780584) (.lf 11923091 11969828))) (.lf 16618352 16618352))) (.spC (.spT (.lf 21314106 21314106) (.lf 23572378 23693175)) (.spT (.lf 21280295 21280295) (.lf 23549380 23670178))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10759983 10759983) (.lf 11903764 11948293)) (.spT (.lf 10739484 10739484) (.lf 11886352 11930882))) (.lf 16581477 16581477)) (.spT (.spC (.spT (.lf 10719087 10719087) (.lf 11863207 11907765)) (.spT (.lf 10698792 10698792) (.lf 11845838 11890396))) (.lf 16545002 16545002))) (.spC (.spT (.lf 21246882 21246882) (.lf 23517338 23637991)) (.spT (.lf 21213862 21213862) (.lf 23482922 23603575)))) (.spT (.spC (.spT (.spC (.spT (.lf 10678597 10678597) (.lf 11822736 11869769)) (.spT (.lf 10658502 10658502) (.lf 11799644 11846678))) (.lf 16508920 16508920)) (.spT (.spC (.spT (.lf 10638506 10638506) (.lf 11782382 11829444)) (.spT (.lf 10618608 10618608) (.lf 11765106 11812168))) (.lf 16473227 16473227))) (.spC (.spT (.lf 21181227 21181227) (.lf 23462398 23582925)) (.spT (.lf 21148972 21148972) (.lf 23428046 23548573)))))) = true) :=
  ⟨c4_B0a_sub_42, c4_B0a_sub_43, c4_B0a_sub_44⟩
