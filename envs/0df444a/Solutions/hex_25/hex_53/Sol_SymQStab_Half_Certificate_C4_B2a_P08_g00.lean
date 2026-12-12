-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P08_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:05:27.503298+00:00
-- url     : https://prove2.me/submissions/1804c717-bfa9-4ea5-8350-51de10aa27bb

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_153_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 122450131 126183279) (.lf 170103067 170103067)) (.spT (.spC (.lf 122133518 125729486) (.lf 122133518 125729486)) (.lf 169068017 169068017))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_153_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 121540056 124930628) (.lf 121540056 124930628)) (.lf 168115108 168115108)) (.spT (.spC (.lf 121066216 124111189) (.lf 121066216 124111189)) (.lf 167241392 167241392))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_153_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.spC (.lf 120594190 123365796) (.lf 120594190 123365796)) (.lf 166444218 166444218)) (.spT (.lf 120241576 122600719) (.lf 165721211 165721211))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_153_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spT (.lf 119890333 121976915) (.lf 165070252 165070252)) (.spT (.lf 119265603 121353524) (.lf 164489463 164489463))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_153_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 118984305 120799940) (.lf 163977189 163977189)) (.spT (.lf 118810096 120352738) (.lf 163531992 163531992))) (.spC (.spT (.lf 118421437 119896329) (.lf 163152631 163152631)) (.spT (.lf 118305904 119508202) (.lf 162838060 162838060)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_153_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 118463037 119189491) (.lf 162587421 162587421)) (.spT (.lf 118463037 119121409) (.lf 162400031 162400031))) (.spC (.spT (.lf 118463009 118917233) (.lf 162275384 162275384)) (.spT (.lf 118578752 118692399) (.lf 162213145 162213145)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_153 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 122450131 126183279) (.lf 170103067 170103067)) (.spT (.spC (.lf 122133518 125729486) (.lf 122133518 125729486)) (.lf 169068017 169068017))) (.spC (.spT (.spC (.lf 121540056 124930628) (.lf 121540056 124930628)) (.lf 168115108 168115108)) (.spT (.spC (.lf 121066216 124111189) (.lf 121066216 124111189)) (.lf 167241392 167241392)))) (.spC (.spC (.spT (.spC (.lf 120594190 123365796) (.lf 120594190 123365796)) (.lf 166444218 166444218)) (.spT (.lf 120241576 122600719) (.lf 165721211 165721211))) (.spC (.spT (.lf 119890333 121976915) (.lf 165070252 165070252)) (.spT (.lf 119265603 121353524) (.lf 164489463 164489463))))) (.spC (.spC (.spC (.spT (.lf 118984305 120799940) (.lf 163977189 163977189)) (.spT (.lf 118810096 120352738) (.lf 163531992 163531992))) (.spC (.spT (.lf 118421437 119896329) (.lf 163152631 163152631)) (.spT (.lf 118305904 119508202) (.lf 162838060 162838060)))) (.spC (.spC (.spT (.lf 118463037 119189491) (.lf 162587421 162587421)) (.spT (.lf 118463037 119121409) (.lf 162400031 162400031))) (.spC (.spT (.lf 118463009 118917233) (.lf 162275384 162275384)) (.spT (.lf 118578752 118692399) (.lf 162213145 162213145)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B2a_sub_153_p0 c4_B2a_sub_153_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B2a_sub_153_p2 c4_B2a_sub_153_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B2a_sub_153_p4 c4_B2a_sub_153_p5))

private theorem c4_B2a_sub_154_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 214561777 214561777) (.lf 229922084 238032628)) (.spT (.lf 213256202 213256202) (.lf 229025701 236239863))) (.lf 324697573 324697573)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_154_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 212054238 212054238) (.lf 227826559 234624439)) (.spT (.lf 210952165 210952165) (.lf 226939211 233293417))) (.lf 321046956 321046956)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_154_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 209946639 209946639) (.lf 226136779 231825219)) (.spT (.lf 209034664 209034664) (.lf 225474915 230611802))) (.lf 317993007 317993007)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_154_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 208213568 208213568) (.lf 224816915 229497679)) (.spT (.lf 207480982 207480982) (.lf 224268581 228401011))) (.lf 315499233 315499233)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_154_p4 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 206834820 206834820) (.lf 223742568 227390430)) (.spT (.lf 206273263 206273263) (.lf 223414820 226516436))) (.lf 313536772 313536772)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_154_p5 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205794751 205794751) (.lf 223224220 225878043)) (.spT (.lf 205397964 205397964) (.lf 222897869 225116556))) (.lf 312083492 312083492)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_154_p6 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205081817 205081817) (.lf 222789085 224470395)) (.spT (.lf 204845450 204845450) (.lf 222789085 223927007))) (.lf 311123331 311123331)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_154_p7 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 204688225 204688225) (.lf 222897869 223525939)) (.spT (.lf 204609718 204609718) (.lf 223006599 223308478))) (.lf 310645830 310645830)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_154 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 214561777 214561777) (.lf 229922084 238032628)) (.spT (.lf 213256202 213256202) (.lf 229025701 236239863))) (.lf 324697573 324697573)) (.spT (.spC (.spT (.lf 212054238 212054238) (.lf 227826559 234624439)) (.spT (.lf 210952165 210952165) (.lf 226939211 233293417))) (.lf 321046956 321046956))) (.spC (.spT (.spC (.spT (.lf 209946639 209946639) (.lf 226136779 231825219)) (.spT (.lf 209034664 209034664) (.lf 225474915 230611802))) (.lf 317993007 317993007)) (.spT (.spC (.spT (.lf 208213568 208213568) (.lf 224816915 229497679)) (.spT (.lf 207480982 207480982) (.lf 224268581 228401011))) (.lf 315499233 315499233)))) (.spC (.spC (.spT (.spC (.spT (.lf 206834820 206834820) (.lf 223742568 227390430)) (.spT (.lf 206273263 206273263) (.lf 223414820 226516436))) (.lf 313536772 313536772)) (.spT (.spC (.spT (.lf 205794751 205794751) (.lf 223224220 225878043)) (.spT (.lf 205397964 205397964) (.lf 222897869 225116556))) (.lf 312083492 312083492))) (.spC (.spT (.spC (.spT (.lf 205081817 205081817) (.lf 222789085 224470395)) (.spT (.lf 204845450 204845450) (.lf 222789085 223927007))) (.lf 311123331 311123331)) (.spT (.spC (.spT (.lf 204688225 204688225) (.lf 222897869 223525939)) (.spT (.lf 204609718 204609718) (.lf 223006599 223308478))) (.lf 310645830 310645830))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423238614917084489951336512618496, 0, true⟩) (by decide +kernel) c4_B2a_sub_154_p0 c4_B2a_sub_154_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423241090797163060711886310866944, 0, true⟩) (by decide +kernel) c4_B2a_sub_154_p2 c4_B2a_sub_154_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423243566677241631472436109115392, 0, true⟩) (by decide +kernel) c4_B2a_sub_154_p4 c4_B2a_sub_154_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423246042557320202232985907363840, 0, true⟩) (by decide +kernel) c4_B2a_sub_154_p6 c4_B2a_sub_154_p7)))

private theorem c4_B2a_sub_155_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 398843137 414313032) (.lf 441053318 459107509)) (.spT (.lf 395823942 408749685) (.lf 436771247 452256196))) (.lf 603680401 628179608)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_155_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 392658042 403710085) (.lf 434213645 446961835)) (.spT (.lf 390366263 399316272) (.lf 431679324 442315580))) (.lf 595475036 613836060)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_155_p2 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 389259586 396319273) (.lf 430455525 438355945)) (.spT (.lf 388500795 393254611) (.lf 429616430 435209340))) (.lf 593470139 604318122)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_155_p3 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 388311283 391591389) (.lf 429406861 432686968)) (.spT (.lf 388500795 389685212) (.lf 429616430 430800847))) (.lf 592891143 595752112)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_155 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 398843137 414313032) (.lf 441053318 459107509)) (.spT (.lf 395823942 408749685) (.lf 436771247 452256196))) (.lf 603680401 628179608)) (.spT (.spC (.spT (.lf 392658042 403710085) (.lf 434213645 446961835)) (.spT (.lf 390366263 399316272) (.lf 431679324 442315580))) (.lf 595475036 613836060))) (.spC (.spT (.spC (.spT (.lf 389259586 396319273) (.lf 430455525 438355945)) (.spT (.lf 388500795 393254611) (.lf 429616430 435209340))) (.lf 593470139 604318122)) (.spT (.spC (.spT (.lf 388311283 391591389) (.lf 429406861 432686968)) (.spT (.lf 388500795 389685212) (.lf 429616430 430800847))) (.lf 592891143 595752112)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423239852857123775331611411742720, 0, true⟩) (by decide +kernel) c4_B2a_sub_155_p0 c4_B2a_sub_155_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423244804617280916852711008239616, 0, true⟩) (by decide +kernel) c4_B2a_sub_155_p2 c4_B2a_sub_155_p3))

private theorem c4_B2a_sub_156_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 765876185 803419945) (.lf 845104756 887600302)) (.spT (.lf 756953356 783058331) (.lf 835258875 864626580))) (.spC (.lf 1143580804 1206132774) (.lf 1143580804 1206132774))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_156_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.lf 753300356 767853180) (.lf 831227979 849027787)) (.spT (.lf 752411641 758023356) (.lf 832040519 837652233))) (.lf 1140203674 1157281225)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_156 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 765876185 803419945) (.lf 845104756 887600302)) (.spT (.lf 756953356 783058331) (.lf 835258875 864626580))) (.spC (.lf 1143580804 1206132774) (.lf 1143580804 1206132774))) (.spT (.spC (.spT (.lf 753300356 767853180) (.lf 831227979 849027787)) (.spT (.lf 752411641 758023356) (.lf 832040519 837652233))) (.lf 1140203674 1157281225))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423242328737202346092161209991168, 0, true⟩) (by decide +kernel) c4_B2a_sub_156_p0 c4_B2a_sub_156_p1)

private theorem c4_B2a_sub_157_p0 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩
      (.spC (.spT (.lf 1436103913 1524161150) (.lf 1713463038 1826174419)) (.spT (.lf 1431912948 1460154507) (.lf 1708462659 1745922541))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_157_p1 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spC (.spT (.lf 1968126380 2115524531) (.spC (.lf 2206748957 2388818764) (.lf 2206748957 2388818764))) (.spT (.lf 1971719422 2019173655) (.lf 2215369070 2273060683))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s2_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_157 :
    evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1436103913 1524161150) (.lf 1713463038 1826174419)) (.spT (.lf 1431912948 1460154507) (.lf 1708462659 1745922541))) (.spC (.spT (.lf 1968126380 2115524531) (.spC (.lf 2206748957 2388818764) (.lf 2206748957 2388818764))) (.spT (.lf 1971719422 2019173655) (.lf 2215369070 2273060683)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423267087537988053697659192475648, 0, true⟩) (by decide +kernel) c4_B2a_sub_157_p0 c4_B2a_sub_157_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 122450131 126183279) (.lf 170103067 170103067)) (.spT (.spC (.lf 122133518 125729486) (.lf 122133518 125729486)) (.lf 169068017 169068017))) (.spC (.spT (.spC (.lf 121540056 124930628) (.lf 121540056 124930628)) (.lf 168115108 168115108)) (.spT (.spC (.lf 121066216 124111189) (.lf 121066216 124111189)) (.lf 167241392 167241392)))) (.spC (.spC (.spT (.spC (.lf 120594190 123365796) (.lf 120594190 123365796)) (.lf 166444218 166444218)) (.spT (.lf 120241576 122600719) (.lf 165721211 165721211))) (.spC (.spT (.lf 119890333 121976915) (.lf 165070252 165070252)) (.spT (.lf 119265603 121353524) (.lf 164489463 164489463))))) (.spC (.spC (.spC (.spT (.lf 118984305 120799940) (.lf 163977189 163977189)) (.spT (.lf 118810096 120352738) (.lf 163531992 163531992))) (.spC (.spT (.lf 118421437 119896329) (.lf 163152631 163152631)) (.spT (.lf 118305904 119508202) (.lf 162838060 162838060)))) (.spC (.spC (.spT (.lf 118463037 119189491) (.lf 162587421 162587421)) (.spT (.lf 118463037 119121409) (.lf 162400031 162400031))) (.spC (.spT (.lf 118463009 118917233) (.lf 162275384 162275384)) (.spT (.lf 118578752 118692399) (.lf 162213145 162213145)))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 214561777 214561777) (.lf 229922084 238032628)) (.spT (.lf 213256202 213256202) (.lf 229025701 236239863))) (.lf 324697573 324697573)) (.spT (.spC (.spT (.lf 212054238 212054238) (.lf 227826559 234624439)) (.spT (.lf 210952165 210952165) (.lf 226939211 233293417))) (.lf 321046956 321046956))) (.spC (.spT (.spC (.spT (.lf 209946639 209946639) (.lf 226136779 231825219)) (.spT (.lf 209034664 209034664) (.lf 225474915 230611802))) (.lf 317993007 317993007)) (.spT (.spC (.spT (.lf 208213568 208213568) (.lf 224816915 229497679)) (.spT (.lf 207480982 207480982) (.lf 224268581 228401011))) (.lf 315499233 315499233)))) (.spC (.spC (.spT (.spC (.spT (.lf 206834820 206834820) (.lf 223742568 227390430)) (.spT (.lf 206273263 206273263) (.lf 223414820 226516436))) (.lf 313536772 313536772)) (.spT (.spC (.spT (.lf 205794751 205794751) (.lf 223224220 225878043)) (.spT (.lf 205397964 205397964) (.lf 222897869 225116556))) (.lf 312083492 312083492))) (.spC (.spT (.spC (.spT (.lf 205081817 205081817) (.lf 222789085 224470395)) (.spT (.lf 204845450 204845450) (.lf 222789085 223927007))) (.lf 311123331 311123331)) (.spT (.spC (.spT (.lf 204688225 204688225) (.lf 222897869 223525939)) (.spT (.lf 204609718 204609718) (.lf 223006599 223308478))) (.lf 310645830 310645830))))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 398843137 414313032) (.lf 441053318 459107509)) (.spT (.lf 395823942 408749685) (.lf 436771247 452256196))) (.lf 603680401 628179608)) (.spT (.spC (.spT (.lf 392658042 403710085) (.lf 434213645 446961835)) (.spT (.lf 390366263 399316272) (.lf 431679324 442315580))) (.lf 595475036 613836060))) (.spC (.spT (.spC (.spT (.lf 389259586 396319273) (.lf 430455525 438355945)) (.spT (.lf 388500795 393254611) (.lf 429616430 435209340))) (.lf 593470139 604318122)) (.spT (.spC (.spT (.lf 388311283 391591389) (.lf 429406861 432686968)) (.spT (.lf 388500795 389685212) (.lf 429616430 430800847))) (.lf 592891143 595752112)))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 765876185 803419945) (.lf 845104756 887600302)) (.spT (.lf 756953356 783058331) (.lf 835258875 864626580))) (.spC (.lf 1143580804 1206132774) (.lf 1143580804 1206132774))) (.spT (.spC (.spT (.lf 753300356 767853180) (.lf 831227979 849027787)) (.spT (.lf 752411641 758023356) (.lf 832040519 837652233))) (.lf 1140203674 1157281225))) = true) ∧
    (evalC4Tree fn4_B2a_s2_1 ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1436103913 1524161150) (.lf 1713463038 1826174419)) (.spT (.lf 1431912948 1460154507) (.lf 1708462659 1745922541))) (.spC (.spT (.lf 1968126380 2115524531) (.spC (.lf 2206748957 2388818764) (.lf 2206748957 2388818764))) (.spT (.lf 1971719422 2019173655) (.lf 2215369070 2273060683)))) = true) :=
  ⟨c4_B2a_sub_153, c4_B2a_sub_154, c4_B2a_sub_155, c4_B2a_sub_156, c4_B2a_sub_157⟩
