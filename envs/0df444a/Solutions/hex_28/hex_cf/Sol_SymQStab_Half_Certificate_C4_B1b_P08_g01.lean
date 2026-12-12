-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1b_P08_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:43:14.269904+00:00
-- url     : https://prove2.me/submissions/0ea67780-593c-40af-be1c-4b5ea7c34f2f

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
import Definitions.hex_d4.hex_e0.Def_YuHalf_Cert_Data_C4_B1b_Base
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

private theorem c4_B1b_sub_154_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 120104932 120104932) (.lf 128689589 133668556)) (.spT (.lf 119476772 119476772) (.lf 128063667 132854857))) (.lf 178408125 178408125)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_154_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 118869319 118869319) (.lf 127484454 132100103)) (.spT (.lf 118281970 118281970) (.lf 126863790 131355306))) (.lf 176598465 176598465)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_154_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 117714156 117714156) (.lf 126371555 130702863)) (.spT (.lf 117165330 117165330) (.lf 125756309 130026092))) (.lf 174906898 174906898)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_154_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 116634978 116634978) (.lf 125221681 129415596)) (.spT (.lf 116122607 116122607) (.lf 124795343 128745635))) (.lf 173326940 173326940)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_154_p4 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 115627749 115627749) (.lf 124251830 128169950)) (.spT (.lf 115149960 115149960) (.lf 123828793 127565613))) (.lf 171852730 171852730)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_154_p5 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 114688818 114688818) (.lf 123448636 127044247)) (.spT (.lf 114243919 114243919) (.lf 122967354 126502806))) (.lf 170478963 170478963)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_154_p6 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113814880 113814880) (.lf 122488512 125926175)) (.spT (.lf 113401337 113401337) (.lf 122130009 125448171))) (.lf 169200839 169200839)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_154_p7 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spT (.spC (.spT (.lf 113002944 113002944) (.lf 121772902 124916270)) (.spT (.lf 112619371 112619371) (.lf 121416494 124500460))) (.lf 168014012 168014012)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_154 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 120104932 120104932) (.lf 128689589 133668556)) (.spT (.lf 119476772 119476772) (.lf 128063667 132854857))) (.lf 178408125 178408125)) (.spT (.spC (.spT (.lf 118869319 118869319) (.lf 127484454 132100103)) (.spT (.lf 118281970 118281970) (.lf 126863790 131355306))) (.lf 176598465 176598465))) (.spC (.spT (.spC (.spT (.lf 117714156 117714156) (.lf 126371555 130702863)) (.spT (.lf 117165330 117165330) (.lf 125756309 130026092))) (.lf 174906898 174906898)) (.spT (.spC (.spT (.lf 116634978 116634978) (.lf 125221681 129415596)) (.spT (.lf 116122607 116122607) (.lf 124795343 128745635))) (.lf 173326940 173326940)))) (.spC (.spC (.spT (.spC (.spT (.lf 115627749 115627749) (.lf 124251830 128169950)) (.spT (.lf 115149960 115149960) (.lf 123828793 127565613))) (.lf 171852730 171852730)) (.spT (.spC (.spT (.lf 114688818 114688818) (.lf 123448636 127044247)) (.spT (.lf 114243919 114243919) (.lf 122967354 126502806))) (.lf 170478963 170478963))) (.spC (.spT (.spC (.spT (.lf 113814880 113814880) (.lf 122488512 125926175)) (.spT (.lf 113401337 113401337) (.lf 122130009 125448171))) (.lf 169200839 169200839)) (.spT (.spC (.spT (.lf 113002944 113002944) (.lf 121772902 124916270)) (.spT (.lf 112619371 112619371) (.lf 121416494 124500460))) (.lf 168014012 168014012))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233044186907705740099466559488, 0, true⟩) (by decide +kernel) c4_B1b_sub_154_p0 c4_B1b_sub_154_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234282126946991120374365683712, 0, true⟩) (by decide +kernel) c4_B1b_sub_154_p2 c4_B1b_sub_154_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423235520066986276500649264807936, 0, true⟩) (by decide +kernel) c4_B1b_sub_154_p4 c4_B1b_sub_154_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236758007025561880924163932160, 0, true⟩) (by decide +kernel) c4_B1b_sub_154_p6 c4_B1b_sub_154_p7)))

private theorem c4_B1b_sub_155_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 225304046 225304046) (.lf 241523064 252297843)) (.spT (.lf 223018703 223018703) (.lf 239406503 249475763))) (.lf 340777402 340777402)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_155_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 220882495 220882495) (.lf 237318600 246806623)) (.spT (.lf 218887233 218887233) (.lf 235238885 244149209))) (.lf 334278670 334278670)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_155_p2 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 217025516 217025516) (.lf 233648679 241913024)) (.spT (.lf 215290644 215290644) (.lf 232056136 239865470))) (.lf 328615153 328615153)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_155_p3 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 213676555 213676555) (.lf 230475080 237872718)) (.spT (.lf 212177762 212177762) (.lf 229127273 235963324))) (.lf 323705069 323705069)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_155 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 225304046 225304046) (.lf 241523064 252297843)) (.spT (.lf 223018703 223018703) (.lf 239406503 249475763))) (.lf 340777402 340777402)) (.spT (.spC (.spT (.lf 220882495 220882495) (.lf 237318600 246806623)) (.spT (.lf 218887233 218887233) (.lf 235238885 244149209))) (.lf 334278670 334278670))) (.spC (.spT (.spC (.spT (.lf 217025516 217025516) (.lf 233648679 241913024)) (.spT (.lf 215290644 215290644) (.lf 232056136 239865470))) (.lf 328615153 328615153)) (.spT (.spC (.spT (.lf 213676555 213676555) (.lf 230475080 237872718)) (.spT (.lf 212177762 212177762) (.lf 229127273 235963324))) (.lf 323705069 323705069)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423233663156927348430236916121600, 0, true⟩) (by decide +kernel) c4_B1b_sub_155_p0 c4_B1b_sub_155_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423236139037005919190786714370048, 0, true⟩) (by decide +kernel) c4_B1b_sub_155_p2 c4_B1b_sub_155_p3))

private theorem c4_B1b_sub_156_p0 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 417753677 439944817) (.lf 461965190 487765432)) (.spT (.lf 411289404 430850505) (.lf 454816792 477042836))) (.spC (.lf 629856942 668765351) (.lf 629856942 668765351))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_156_p1 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 405398358 422559598) (.lf 448302287 468090299)) (.spT (.lf 400311313 414909169) (.lf 442676873 459868539))) (.lf 612899255 642174847)) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_156 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 417753677 439944817) (.lf 461965190 487765432)) (.spT (.lf 411289404 430850505) (.lf 454816792 477042836))) (.spC (.lf 629856942 668765351) (.lf 629856942 668765351))) (.spT (.spC (.spT (.lf 405398358 422559598) (.lf 448302287 468090299)) (.spT (.lf 400311313 414909169) (.lf 442676873 459868539))) (.lf 612899255 642174847))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423234901096966633810511815245824, 0, true⟩) (by decide +kernel) c4_B1b_sub_156_p0 c4_B1b_sub_156_p1)

theorem c4_B1b_sub_157 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 798101793 854853617) (.lf 880664048 947736153)) (.spT (.lf 776614437 818401852) (.lf 856953862 908783705))) (.spC (.lf 1184254788 1281309615) (.lf 1170376802 1253553644))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_158 :
    evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1480751605 1626705861) (.lf 1480751605 1626705861)) (.lf 1759183531 1955761773)) (.spT (.spC (.lf 2030626078 2321749258) (.lf 2010987528 2266761318)) (.spC (.spT (.lf 2265086253 2629450416) (.lf 2323806509 2704947888)) (.lf 2248309037 2566535856)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_bot_s2_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1b_sub_160_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17091607 17091607) (.lf 22589550 22589550)) (.spT (.lf 17077712 17077712) (.lf 22571185 22571185))) (.spC (.spT (.lf 28087493 28087493) (.lf 30369973 31020698)) (.spT (.lf 28064659 28064659) (.lf 30355122 30990996)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_160_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩ ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17063952 17063952) (.lf 22552999 22552999)) (.spT (.lf 17050327 17050327) (.lf 22534991 22534991))) (.spC (.spT (.lf 28042046 28042046) (.lf 30325529 30963894)) (.spT (.lf 28019656 28019656) (.lf 30310700 30949065)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_160_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩ ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17036835 17036835) (.lf 22517160 22517160)) (.spT (.lf 17023478 17023478) (.lf 22499505 22499505))) (.spC (.spT (.lf 27997485 27997485) (.lf 30291764 30915131)) (.spT (.lf 27975533 27975533) (.lf 30262197 30885563)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_160_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩ ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17010252 17010252) (.lf 22482026 22482026)) (.spT (.lf 16997159 16997159) (.lf 22464721 22464721))) (.spC (.spT (.lf 27953800 27953800) (.lf 30247413 30855854)) (.spT (.lf 27932283 27932283) (.lf 30217889 30826330)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_160_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩ ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16984198 16984198) (.lf 22447590 22447590)) (.spT (.lf 16971367 16971367) (.lf 22430632 22430632))) (.spC (.spT (.lf 27910983 27910983) (.lf 30207408 30806184)) (.spT (.lf 27889897 27889897) (.lf 30177880 30776655)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_160_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩ ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16958666 16958666) (.lf 22413845 22413845)) (.spT (.lf 16946094 16946094) (.lf 22397230 22397230))) (.spC (.spT (.lf 27869025 27869025) (.lf 30158999 30757587)) (.spT (.lf 27848365 27848365) (.lf 30144280 30728149)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_160_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩ ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16933652 16933652) (.lf 22380785 22380785)) (.spT (.lf 16921337 16921337) (.lf 22364509 22364509))) (.spC (.spT (.lf 27827918 27827918) (.lf 30114850 30701215)) (.spT (.lf 27807681 27807681) (.lf 30100145 30686510)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_160_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16909151 16909151) (.lf 22348402 22348402)) (.spT (.lf 16897091 16897091) (.lf 22332464 22332464))) (.spC (.spT (.lf 27787654 27787654) (.lf 30085441 30659564)) (.spT (.lf 27767836 27767836) (.lf 30070758 30630198)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_160 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17091607 17091607) (.lf 22589550 22589550)) (.spT (.lf 17077712 17077712) (.lf 22571185 22571185))) (.spC (.spT (.lf 28087493 28087493) (.lf 30369973 31020698)) (.spT (.lf 28064659 28064659) (.lf 30355122 30990996)))) (.spT (.spC (.spT (.lf 17063952 17063952) (.lf 22552999 22552999)) (.spT (.lf 17050327 17050327) (.lf 22534991 22534991))) (.spC (.spT (.lf 28042046 28042046) (.lf 30325529 30963894)) (.spT (.lf 28019656 28019656) (.lf 30310700 30949065))))) (.spC (.spT (.spC (.spT (.lf 17036835 17036835) (.lf 22517160 22517160)) (.spT (.lf 17023478 17023478) (.lf 22499505 22499505))) (.spC (.spT (.lf 27997485 27997485) (.lf 30291764 30915131)) (.spT (.lf 27975533 27975533) (.lf 30262197 30885563)))) (.spT (.spC (.spT (.lf 17010252 17010252) (.lf 22482026 22482026)) (.spT (.lf 16997159 16997159) (.lf 22464721 22464721))) (.spC (.spT (.lf 27953800 27953800) (.lf 30247413 30855854)) (.spT (.lf 27932283 27932283) (.lf 30217889 30826330)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16984198 16984198) (.lf 22447590 22447590)) (.spT (.lf 16971367 16971367) (.lf 22430632 22430632))) (.spC (.spT (.lf 27910983 27910983) (.lf 30207408 30806184)) (.spT (.lf 27889897 27889897) (.lf 30177880 30776655)))) (.spT (.spC (.spT (.lf 16958666 16958666) (.lf 22413845 22413845)) (.spT (.lf 16946094 16946094) (.lf 22397230 22397230))) (.spC (.spT (.lf 27869025 27869025) (.lf 30158999 30757587)) (.spT (.lf 27848365 27848365) (.lf 30144280 30728149))))) (.spC (.spT (.spC (.spT (.lf 16933652 16933652) (.lf 22380785 22380785)) (.spT (.lf 16921337 16921337) (.lf 22364509 22364509))) (.spC (.spT (.lf 27827918 27827918) (.lf 30114850 30701215)) (.spT (.lf 27807681 27807681) (.lf 30100145 30686510)))) (.spT (.spC (.spT (.lf 16909151 16909151) (.lf 22348402 22348402)) (.spT (.lf 16897091 16897091) (.lf 22332464 22332464))) (.spC (.spT (.lf 27787654 27787654) (.lf 30085441 30659564)) (.spT (.lf 27767836 27767836) (.lf 30070758 30630198))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237995947064847261199063056384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237686462055025916130338275328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237531719550115243595975884800, 0, true⟩) (by decide +kernel) c4_B1b_sub_160_p0 c4_B1b_sub_160_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423237841204559936588664700665856, 0, true⟩) (by decide +kernel) c4_B1b_sub_160_p2 c4_B1b_sub_160_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238305432074668606267787837440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238150689569757933733425446912, 0, true⟩) (by decide +kernel) c4_B1b_sub_160_p4 c4_B1b_sub_160_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238460174579579278802150227968, 0, true⟩) (by decide +kernel) c4_B1b_sub_160_p6 c4_B1b_sub_160_p7)))

private theorem c4_B1b_sub_161_p0 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16885158 16885158) (.lf 22316692 22316692)) (.spT (.lf 16873351 16873351) (.lf 22301086 22301086))) (.spC (.spT (.lf 27748226 27748226) (.lf 30041074 30602932)) (.spT (.lf 27728822 27728822) (.lf 30026406 30588263)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_161_p1 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩ ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16861669 16861669) (.lf 22285647 22285647)) (.spT (.lf 16850112 16850112) (.lf 22270372 22270372))) (.spC (.spT (.lf 27709625 27709625) (.lf 30011759 30558807)) (.spT (.lf 27690632 27690632) (.lf 29997112 30544160)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_161_p2 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩ ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16838679 16838679) (.lf 22255261 22255261)) (.spT (.lf 16827369 16827369) (.lf 22240314 22240314))) (.spC (.spT (.lf 27671844 27671844) (.lf 29982436 30517335)) (.spT (.lf 27653259 27653259) (.lf 29953171 30488070)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_161_p3 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩ ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16816183 16816183) (.lf 22225530 22225530)) (.spT (.lf 16805120 16805120) (.lf 22210907 22210907))) (.spC (.spT (.lf 27634876 27634876) (.lf 29938538 30461276)) (.spT (.lf 27616695 27616695) (.lf 29923927 30446665)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_161_p4 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩ ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16794178 16794178) (.lf 22196446 22196446)) (.spT (.lf 16783359 16783359) (.lf 22182146 22182146))) (.spC (.spT (.lf 27598715 27598715) (.lf 29913576 30417451)) (.spT (.lf 27580934 27580934) (.lf 29884349 30402838)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_161_p5 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩ ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16772660 16772660) (.lf 22168006 22168006)) (.spT (.lf 16762081 16762081) (.lf 22154025 22154025))) (.spC (.spT (.lf 27563352 27563352) (.lf 29865638 30378803)) (.spT (.lf 27545968 27545968) (.lf 29851055 30349637)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_161_p6 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩ ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16751623 16751623) (.lf 22140202 22140202)) (.spT (.lf 16741284 16741284) (.lf 22126538 22126538))) (.spC (.spT (.lf 27528781 27528781) (.lf 29836486 30334975)) (.spT (.lf 27511791 27511791) (.lf 29821918 30305838)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1b_sub_161_p7 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16731065 16731065) (.lf 22113031 22113031)) (.spT (.lf 16720964 16720964) (.lf 22099680 22099680))) (.spC (.spT (.lf 27494997 27494997) (.lf 29807363 30293791)) (.spT (.lf 27478397 27478397) (.lf 29792809 30264683)))) = true :=
  (evalC4Tree_of_params p_fn4_B1b_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1b_sub_161 :
    evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16885158 16885158) (.lf 22316692 22316692)) (.spT (.lf 16873351 16873351) (.lf 22301086 22301086))) (.spC (.spT (.lf 27748226 27748226) (.lf 30041074 30602932)) (.spT (.lf 27728822 27728822) (.lf 30026406 30588263)))) (.spT (.spC (.spT (.lf 16861669 16861669) (.lf 22285647 22285647)) (.spT (.lf 16850112 16850112) (.lf 22270372 22270372))) (.spC (.spT (.lf 27709625 27709625) (.lf 30011759 30558807)) (.spT (.lf 27690632 27690632) (.lf 29997112 30544160))))) (.spC (.spT (.spC (.spT (.lf 16838679 16838679) (.lf 22255261 22255261)) (.spT (.lf 16827369 16827369) (.lf 22240314 22240314))) (.spC (.spT (.lf 27671844 27671844) (.lf 29982436 30517335)) (.spT (.lf 27653259 27653259) (.lf 29953171 30488070)))) (.spT (.spC (.spT (.lf 16816183 16816183) (.lf 22225530 22225530)) (.spT (.lf 16805120 16805120) (.lf 22210907 22210907))) (.spC (.spT (.lf 27634876 27634876) (.lf 29938538 30461276)) (.spT (.lf 27616695 27616695) (.lf 29923927 30446665)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16794178 16794178) (.lf 22196446 22196446)) (.spT (.lf 16783359 16783359) (.lf 22182146 22182146))) (.spC (.spT (.lf 27598715 27598715) (.lf 29913576 30417451)) (.spT (.lf 27580934 27580934) (.lf 29884349 30402838)))) (.spT (.spC (.spT (.lf 16772660 16772660) (.lf 22168006 22168006)) (.spT (.lf 16762081 16762081) (.lf 22154025 22154025))) (.spC (.spT (.lf 27563352 27563352) (.lf 29865638 30378803)) (.spT (.lf 27545968 27545968) (.lf 29851055 30349637))))) (.spC (.spT (.spC (.spT (.lf 16751623 16751623) (.lf 22140202 22140202)) (.spT (.lf 16741284 16741284) (.lf 22126538 22126538))) (.spC (.spT (.lf 27528781 27528781) (.lf 29836486 30334975)) (.spT (.lf 27511791 27511791) (.lf 29821918 30305838)))) (.spT (.spC (.spT (.lf 16731065 16731065) (.lf 22113031 22113031)) (.spT (.lf 16720964 16720964) (.lf 22099680 22099680))) (.spC (.spT (.lf 27494997 27494997) (.lf 29807363 30293791)) (.spT (.lf 27478397 27478397) (.lf 29792809 30264683))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239233887104132641473962180608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238924402094311296405237399552, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238769659589400623870875009024, 0, true⟩) (by decide +kernel) c4_B1b_sub_161_p0 c4_B1b_sub_161_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239079144599221968939599790080, 0, true⟩) (by decide +kernel) c4_B1b_sub_161_p2 c4_B1b_sub_161_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239543372113953986542686961664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239388629609043314008324571136, 0, true⟩) (by decide +kernel) c4_B1b_sub_161_p4 c4_B1b_sub_161_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239698114618864659077049352192, 0, true⟩) (by decide +kernel) c4_B1b_sub_161_p6 c4_B1b_sub_161_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 120104932 120104932) (.lf 128689589 133668556)) (.spT (.lf 119476772 119476772) (.lf 128063667 132854857))) (.lf 178408125 178408125)) (.spT (.spC (.spT (.lf 118869319 118869319) (.lf 127484454 132100103)) (.spT (.lf 118281970 118281970) (.lf 126863790 131355306))) (.lf 176598465 176598465))) (.spC (.spT (.spC (.spT (.lf 117714156 117714156) (.lf 126371555 130702863)) (.spT (.lf 117165330 117165330) (.lf 125756309 130026092))) (.lf 174906898 174906898)) (.spT (.spC (.spT (.lf 116634978 116634978) (.lf 125221681 129415596)) (.spT (.lf 116122607 116122607) (.lf 124795343 128745635))) (.lf 173326940 173326940)))) (.spC (.spC (.spT (.spC (.spT (.lf 115627749 115627749) (.lf 124251830 128169950)) (.spT (.lf 115149960 115149960) (.lf 123828793 127565613))) (.lf 171852730 171852730)) (.spT (.spC (.spT (.lf 114688818 114688818) (.lf 123448636 127044247)) (.spT (.lf 114243919 114243919) (.lf 122967354 126502806))) (.lf 170478963 170478963))) (.spC (.spT (.spC (.spT (.lf 113814880 113814880) (.lf 122488512 125926175)) (.spT (.lf 113401337 113401337) (.lf 122130009 125448171))) (.lf 169200839 169200839)) (.spT (.spC (.spT (.lf 113002944 113002944) (.lf 121772902 124916270)) (.spT (.lf 112619371 112619371) (.lf 121416494 124500460))) (.lf 168014012 168014012))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 225304046 225304046) (.lf 241523064 252297843)) (.spT (.lf 223018703 223018703) (.lf 239406503 249475763))) (.lf 340777402 340777402)) (.spT (.spC (.spT (.lf 220882495 220882495) (.lf 237318600 246806623)) (.spT (.lf 218887233 218887233) (.lf 235238885 244149209))) (.lf 334278670 334278670))) (.spC (.spT (.spC (.spT (.lf 217025516 217025516) (.lf 233648679 241913024)) (.spT (.lf 215290644 215290644) (.lf 232056136 239865470))) (.lf 328615153 328615153)) (.spT (.spC (.spT (.lf 213676555 213676555) (.lf 230475080 237872718)) (.spT (.lf 212177762 212177762) (.lf 229127273 235963324))) (.lf 323705069 323705069)))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 417753677 439944817) (.lf 461965190 487765432)) (.spT (.lf 411289404 430850505) (.lf 454816792 477042836))) (.spC (.lf 629856942 668765351) (.lf 629856942 668765351))) (.spT (.spC (.spT (.lf 405398358 422559598) (.lf 448302287 468090299)) (.spT (.lf 400311313 414909169) (.lf 442676873 459868539))) (.lf 612899255 642174847))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 798101793 854853617) (.lf 880664048 947736153)) (.spT (.lf 776614437 818401852) (.lf 856953862 908783705))) (.spC (.lf 1184254788 1281309615) (.lf 1170376802 1253553644))) = true) ∧
    (evalC4Tree fn4_B1b_s2_0 ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1480751605 1626705861) (.lf 1480751605 1626705861)) (.lf 1759183531 1955761773)) (.spT (.spC (.lf 2030626078 2321749258) (.lf 2010987528 2266761318)) (.spC (.spT (.lf 2265086253 2629450416) (.lf 2323806509 2704947888)) (.lf 2248309037 2566535856)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 3 8)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.zero) (B.ofRat 3 8)) (B.ofRat 3 8)))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 17091607 17091607) (.lf 22589550 22589550)) (.spT (.lf 17077712 17077712) (.lf 22571185 22571185))) (.spC (.spT (.lf 28087493 28087493) (.lf 30369973 31020698)) (.spT (.lf 28064659 28064659) (.lf 30355122 30990996)))) (.spT (.spC (.spT (.lf 17063952 17063952) (.lf 22552999 22552999)) (.spT (.lf 17050327 17050327) (.lf 22534991 22534991))) (.spC (.spT (.lf 28042046 28042046) (.lf 30325529 30963894)) (.spT (.lf 28019656 28019656) (.lf 30310700 30949065))))) (.spC (.spT (.spC (.spT (.lf 17036835 17036835) (.lf 22517160 22517160)) (.spT (.lf 17023478 17023478) (.lf 22499505 22499505))) (.spC (.spT (.lf 27997485 27997485) (.lf 30291764 30915131)) (.spT (.lf 27975533 27975533) (.lf 30262197 30885563)))) (.spT (.spC (.spT (.lf 17010252 17010252) (.lf 22482026 22482026)) (.spT (.lf 16997159 16997159) (.lf 22464721 22464721))) (.spC (.spT (.lf 27953800 27953800) (.lf 30247413 30855854)) (.spT (.lf 27932283 27932283) (.lf 30217889 30826330)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16984198 16984198) (.lf 22447590 22447590)) (.spT (.lf 16971367 16971367) (.lf 22430632 22430632))) (.spC (.spT (.lf 27910983 27910983) (.lf 30207408 30806184)) (.spT (.lf 27889897 27889897) (.lf 30177880 30776655)))) (.spT (.spC (.spT (.lf 16958666 16958666) (.lf 22413845 22413845)) (.spT (.lf 16946094 16946094) (.lf 22397230 22397230))) (.spC (.spT (.lf 27869025 27869025) (.lf 30158999 30757587)) (.spT (.lf 27848365 27848365) (.lf 30144280 30728149))))) (.spC (.spT (.spC (.spT (.lf 16933652 16933652) (.lf 22380785 22380785)) (.spT (.lf 16921337 16921337) (.lf 22364509 22364509))) (.spC (.spT (.lf 27827918 27827918) (.lf 30114850 30701215)) (.spT (.lf 27807681 27807681) (.lf 30100145 30686510)))) (.spT (.spC (.spT (.lf 16909151 16909151) (.lf 22348402 22348402)) (.spT (.lf 16897091 16897091) (.lf 22332464 22332464))) (.spC (.spT (.lf 27787654 27787654) (.lf 30085441 30659564)) (.spT (.lf 27767836 27767836) (.lf 30070758 30630198))))))) = true) ∧
    (evalC4Tree fn4_B1b_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16885158 16885158) (.lf 22316692 22316692)) (.spT (.lf 16873351 16873351) (.lf 22301086 22301086))) (.spC (.spT (.lf 27748226 27748226) (.lf 30041074 30602932)) (.spT (.lf 27728822 27728822) (.lf 30026406 30588263)))) (.spT (.spC (.spT (.lf 16861669 16861669) (.lf 22285647 22285647)) (.spT (.lf 16850112 16850112) (.lf 22270372 22270372))) (.spC (.spT (.lf 27709625 27709625) (.lf 30011759 30558807)) (.spT (.lf 27690632 27690632) (.lf 29997112 30544160))))) (.spC (.spT (.spC (.spT (.lf 16838679 16838679) (.lf 22255261 22255261)) (.spT (.lf 16827369 16827369) (.lf 22240314 22240314))) (.spC (.spT (.lf 27671844 27671844) (.lf 29982436 30517335)) (.spT (.lf 27653259 27653259) (.lf 29953171 30488070)))) (.spT (.spC (.spT (.lf 16816183 16816183) (.lf 22225530 22225530)) (.spT (.lf 16805120 16805120) (.lf 22210907 22210907))) (.spC (.spT (.lf 27634876 27634876) (.lf 29938538 30461276)) (.spT (.lf 27616695 27616695) (.lf 29923927 30446665)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16794178 16794178) (.lf 22196446 22196446)) (.spT (.lf 16783359 16783359) (.lf 22182146 22182146))) (.spC (.spT (.lf 27598715 27598715) (.lf 29913576 30417451)) (.spT (.lf 27580934 27580934) (.lf 29884349 30402838)))) (.spT (.spC (.spT (.lf 16772660 16772660) (.lf 22168006 22168006)) (.spT (.lf 16762081 16762081) (.lf 22154025 22154025))) (.spC (.spT (.lf 27563352 27563352) (.lf 29865638 30378803)) (.spT (.lf 27545968 27545968) (.lf 29851055 30349637))))) (.spC (.spT (.spC (.spT (.lf 16751623 16751623) (.lf 22140202 22140202)) (.spT (.lf 16741284 16741284) (.lf 22126538 22126538))) (.spC (.spT (.lf 27528781 27528781) (.lf 29836486 30334975)) (.spT (.lf 27511791 27511791) (.lf 29821918 30305838)))) (.spT (.spC (.spT (.lf 16731065 16731065) (.lf 22113031 22113031)) (.spT (.lf 16720964 16720964) (.lf 22099680 22099680))) (.spC (.spT (.lf 27494997 27494997) (.lf 29807363 30293791)) (.spT (.lf 27478397 27478397) (.lf 29792809 30264683))))))) = true) :=
  ⟨c4_B1b_sub_154, c4_B1b_sub_155, c4_B1b_sub_156, c4_B1b_sub_157, c4_B1b_sub_158, c4_B1b_bot_s2_1, c4_B1b_sub_160, c4_B1b_sub_161⟩
