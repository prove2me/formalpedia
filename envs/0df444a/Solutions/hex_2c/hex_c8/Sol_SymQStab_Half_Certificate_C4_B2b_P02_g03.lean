-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:33.460133+00:00
-- url     : https://prove2.me/submissions/9a9a48ae-6076-430b-9123-9d6659680a12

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_50_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10257123 10257123) (.lf 10839748 12425421)) (.spT (.lf 10243245 10243245) (.lf 10829131 12414804))) (.lf 17468196 17468196)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10229423 10229423) (.lf 10818535 12404993)) (.spT (.lf 10215658 10215658) (.lf 10807939 12383801))) (.lf 17446864 17446864)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23242611 23242611) (.lf 24180704 27791940)) (.spT (.lf 23226329 23226329) (.lf 24180704 27780122))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10201949 10201949) (.lf 10795227 12371490)) (.spT (.lf 10188296 10188296) (.lf 10784648 12360911))) (.lf 17425749 17425749)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10174699 10174699) (.lf 10768904 12337787)) (.spT (.lf 10161156 10161156) (.lf 10758336 12327219))) (.lf 17404846 17404846)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23210255 23210255) (.lf 24157119 27757966)) (.spT (.lf 23194386 23194386) (.lf 24157119 27746165))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10147669 10147669) (.lf 10748178 12314781)) (.spT (.lf 10134236 10134236) (.lf 10742927 12304279))) (.lf 17384153 17384153)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10120857 10120857) (.lf 10722067 12284193)) (.spT (.lf 10107532 10107532) (.lf 10716827 12273712))) (.lf 17363669 17363669)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23178719 23178719) (.lf 24135935 27712156)) (.spT (.lf 23163253 23163253) (.lf 24135935 27712156))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10094260 10094260) (.lf 10701143 12259738)) (.spT (.lf 10081042 10081042) (.lf 10695911 12244039))) (.lf 17343389 17343389)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10067877 10067877) (.lf 10685547 12231895)) (.spT (.lf 10054764 10054764) (.lf 10669879 12216227))) (.lf 17323313 17323313)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_50_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23147985 23147985) (.lf 24124219 27680942)) (.spT (.lf 23132912 23132912) (.lf 24124219 27680942))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_50 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10257123 10257123) (.lf 10839748 12425421)) (.spT (.lf 10243245 10243245) (.lf 10829131 12414804))) (.lf 17468196 17468196)) (.spT (.spC (.spT (.lf 10229423 10229423) (.lf 10818535 12404993)) (.spT (.lf 10215658 10215658) (.lf 10807939 12383801))) (.lf 17446864 17446864))) (.spC (.spT (.lf 23242611 23242611) (.lf 24180704 27791940)) (.spT (.lf 23226329 23226329) (.lf 24180704 27780122)))) (.spT (.spC (.spT (.spC (.spT (.lf 10201949 10201949) (.lf 10795227 12371490)) (.spT (.lf 10188296 10188296) (.lf 10784648 12360911))) (.lf 17425749 17425749)) (.spT (.spC (.spT (.lf 10174699 10174699) (.lf 10768904 12337787)) (.spT (.lf 10161156 10161156) (.lf 10758336 12327219))) (.lf 17404846 17404846))) (.spC (.spT (.lf 23210255 23210255) (.lf 24157119 27757966)) (.spT (.lf 23194386 23194386) (.lf 24157119 27746165))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10147669 10147669) (.lf 10748178 12314781)) (.spT (.lf 10134236 10134236) (.lf 10742927 12304279))) (.lf 17384153 17384153)) (.spT (.spC (.spT (.lf 10120857 10120857) (.lf 10722067 12284193)) (.spT (.lf 10107532 10107532) (.lf 10716827 12273712))) (.lf 17363669 17363669))) (.spC (.spT (.lf 23178719 23178719) (.lf 24135935 27712156)) (.spT (.lf 23163253 23163253) (.lf 24135935 27712156)))) (.spT (.spC (.spT (.spC (.spT (.lf 10094260 10094260) (.lf 10701143 12259738)) (.spT (.lf 10081042 10081042) (.lf 10695911 12244039))) (.lf 17343389 17343389)) (.spT (.spC (.spT (.lf 10067877 10067877) (.lf 10685547 12231895)) (.spT (.lf 10054764 10054764) (.lf 10669879 12216227))) (.lf 17323313 17323313))) (.spC (.spT (.lf 23147985 23147985) (.lf 24124219 27680942)) (.spT (.lf 23132912 23132912) (.lf 24124219 27680942)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B2b_sub_50_p0 c4_B2b_sub_50_p1) c4_B2b_sub_50_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B2b_sub_50_p3 c4_B2b_sub_50_p4) c4_B2b_sub_50_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B2b_sub_50_p6 c4_B2b_sub_50_p7) c4_B2b_sub_50_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B2b_sub_50_p9 c4_B2b_sub_50_p10) c4_B2b_sub_50_p11)))

private theorem c4_B2b_sub_51_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10041704 10041704) (.lf 10655142 12203422)) (.spT (.lf 10028695 10028695) (.lf 10644757 12193037))) (.lf 17303436 17303436)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10015738 10015738) (.lf 10634502 12175494)) (.spT (.lf 10002833 10002833) (.lf 10624127 12159931))) (.lf 17283758 17283758)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23118031 23118031) (.lf 24112451 27673287)) (.spT (.lf 23103342 23103342) (.lf 24100666 27649717))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9989978 9989978) (.lf 10618939 12147365)) (.spT (.lf 9977175 9977175) (.lf 10608579 12137006))) (.lf 17264276 17264276)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9964421 9964421) (.lf 10598349 12124872)) (.spT (.lf 9951718 9951718) (.lf 10577649 12104172))) (.lf 17244987 17244987)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23088840 23088840) (.lf 24077164 27632509)) (.spT (.lf 23074525 23074525) (.lf 24077164 27608973))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9939065 9939065) (.lf 10572717 12097219)) (.spT (.lf 9926462 9926462) (.lf 10562402 12081747))) (.lf 17225889 17225889)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9913908 9913908) (.lf 10551682 12068903)) (.spT (.lf 9901403 9901403) (.lf 10541418 12053506))) (.lf 17206980 17206980)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23060394 23060394) (.lf 24065414 27586922)) (.spT (.lf 23046444 23046444) (.lf 24065414 27586922))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9888946 9888946) (.lf 10530233 12044679)) (.spT (.lf 9876538 9876538) (.lf 10514935 12024281))) (.lf 17188257 17188257)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9864179 9864179) (.lf 10509865 12019989)) (.spT (.lf 9851867 9851867) (.lf 10494596 12004720))) (.lf 17169719 17169719)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_51_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23032674 23032674) (.lf 24053663 27567514)) (.spT (.lf 23019082 23019082) (.lf 24053663 27555780))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_51 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10041704 10041704) (.lf 10655142 12203422)) (.spT (.lf 10028695 10028695) (.lf 10644757 12193037))) (.lf 17303436 17303436)) (.spT (.spC (.spT (.lf 10015738 10015738) (.lf 10634502 12175494)) (.spT (.lf 10002833 10002833) (.lf 10624127 12159931))) (.lf 17283758 17283758))) (.spC (.spT (.lf 23118031 23118031) (.lf 24112451 27673287)) (.spT (.lf 23103342 23103342) (.lf 24100666 27649717)))) (.spT (.spC (.spT (.spC (.spT (.lf 9989978 9989978) (.lf 10618939 12147365)) (.spT (.lf 9977175 9977175) (.lf 10608579 12137006))) (.lf 17264276 17264276)) (.spT (.spC (.spT (.lf 9964421 9964421) (.lf 10598349 12124872)) (.spT (.lf 9951718 9951718) (.lf 10577649 12104172))) (.lf 17244987 17244987))) (.spC (.spT (.lf 23088840 23088840) (.lf 24077164 27632509)) (.spT (.lf 23074525 23074525) (.lf 24077164 27608973))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9939065 9939065) (.lf 10572717 12097219)) (.spT (.lf 9926462 9926462) (.lf 10562402 12081747))) (.lf 17225889 17225889)) (.spT (.spC (.spT (.lf 9913908 9913908) (.lf 10551682 12068903)) (.spT (.lf 9901403 9901403) (.lf 10541418 12053506))) (.lf 17206980 17206980))) (.spC (.spT (.lf 23060394 23060394) (.lf 24065414 27586922)) (.spT (.lf 23046444 23046444) (.lf 24065414 27586922)))) (.spT (.spC (.spT (.spC (.spT (.lf 9888946 9888946) (.lf 10530233 12044679)) (.spT (.lf 9876538 9876538) (.lf 10514935 12024281))) (.lf 17188257 17188257)) (.spT (.spC (.spT (.lf 9864179 9864179) (.lf 10509865 12019989)) (.spT (.lf 9851867 9851867) (.lf 10494596 12004720))) (.lf 17169719 17169719))) (.spC (.spT (.lf 23032674 23032674) (.lf 24053663 27567514)) (.spT (.lf 23019082 23019082) (.lf 24053663 27555780)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B2b_sub_51_p0 c4_B2b_sub_51_p1) c4_B2b_sub_51_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B2b_sub_51_p3 c4_B2b_sub_51_p4) c4_B2b_sub_51_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B2b_sub_51_p6 c4_B2b_sub_51_p7) c4_B2b_sub_51_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B2b_sub_51_p9 c4_B2b_sub_51_p10) c4_B2b_sub_51_p11)))

private theorem c4_B2b_sub_52_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 40362704 40362704) (.lf 41494783 49151618)) (.spT (.lf 40240026 40240026) (.lf 41413818 48989688))) (.spC (.spT (.lf 40122329 40122329) (.lf 41333167 48868791)) (.spT (.lf 40009388 40009388) (.lf 41252517 48747816)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_52_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39900991 39900991) (.lf 41171788 48626683)) (.spT (.lf 39796938 39796938) (.lf 41091453 48506180))) (.spC (.spT (.lf 39697040 39697040) (.lf 41031260 48405820)) (.spT (.lf 39601120 39601120) (.lf 40971185 48305695)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_52_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39509009 39509009) (.lf 40911883 48186997)) (.spT (.lf 39420548 39420548) (.lf 40852012 48107168))) (.spC (.spT (.lf 39335588 39335588) (.lf 40792141 48027301)) (.spT (.lf 39253985 39253985) (.lf 40752344 47927808)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_52_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 39175606 39175606) (.lf 40692890 47828780)) (.spT (.lf 39100323 39100323) (.lf 40653190 47769230))) (.spC (.spT (.lf 39028014 39028014) (.lf 40613489 47689868)) (.spT (.lf 38958565 38958565) (.lf 40573866 47610622)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_52_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38891866 38891866) (.lf 40517504 47535859)) (.spT (.lf 38827814 38827814) (.lf 40477955 47456762))) (.spC (.spT (.lf 38766310 38766310) (.lf 40458210 47397545)) (.spT (.lf 38707260 38707260) (.lf 40418719 47338309)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_52_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38650574 38650574) (.lf 40379200 47279063)) (.spT (.lf 38596168 38596168) (.lf 40359483 47219914))) (.spC (.spT (.lf 38543960 38543960) (.lf 40339796 47160832)) (.spT (.lf 38493873 38493873) (.lf 40300421 47101770)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_52_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38445833 38445833) (.lf 40280906 47062547)) (.spT (.lf 38399769 38399769) (.lf 40261247 47003571))) (.spC (.spT (.lf 38355614 38355614) (.lf 40241569 46964234)) (.spT (.lf 38313303 38313303) (.lf 40221929 46924955)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_52_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 38272775 38272775) (.lf 40202309 46866036)) (.spT (.lf 38233971 38233971) (.lf 40182688 46826795))) (.spC (.spT (.lf 38196835 38196835) (.lf 40163068 46787545)) (.spT (.lf 38161312 38161312) (.lf 40163068 46767934)))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_52 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40362704 40362704) (.lf 41494783 49151618)) (.spT (.lf 40240026 40240026) (.lf 41413818 48989688))) (.spC (.spT (.lf 40122329 40122329) (.lf 41333167 48868791)) (.spT (.lf 40009388 40009388) (.lf 41252517 48747816)))) (.spC (.spC (.spT (.lf 39900991 39900991) (.lf 41171788 48626683)) (.spT (.lf 39796938 39796938) (.lf 41091453 48506180))) (.spC (.spT (.lf 39697040 39697040) (.lf 41031260 48405820)) (.spT (.lf 39601120 39601120) (.lf 40971185 48305695))))) (.spC (.spC (.spC (.spT (.lf 39509009 39509009) (.lf 40911883 48186997)) (.spT (.lf 39420548 39420548) (.lf 40852012 48107168))) (.spC (.spT (.lf 39335588 39335588) (.lf 40792141 48027301)) (.spT (.lf 39253985 39253985) (.lf 40752344 47927808)))) (.spC (.spC (.spT (.lf 39175606 39175606) (.lf 40692890 47828780)) (.spT (.lf 39100323 39100323) (.lf 40653190 47769230))) (.spC (.spT (.lf 39028014 39028014) (.lf 40613489 47689868)) (.spT (.lf 38958565 38958565) (.lf 40573866 47610622)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38891866 38891866) (.lf 40517504 47535859)) (.spT (.lf 38827814 38827814) (.lf 40477955 47456762))) (.spC (.spT (.lf 38766310 38766310) (.lf 40458210 47397545)) (.spT (.lf 38707260 38707260) (.lf 40418719 47338309)))) (.spC (.spC (.spT (.lf 38650574 38650574) (.lf 40379200 47279063)) (.spT (.lf 38596168 38596168) (.lf 40359483 47219914))) (.spC (.spT (.lf 38543960 38543960) (.lf 40339796 47160832)) (.spT (.lf 38493873 38493873) (.lf 40300421 47101770))))) (.spC (.spC (.spC (.spT (.lf 38445833 38445833) (.lf 40280906 47062547)) (.spT (.lf 38399769 38399769) (.lf 40261247 47003571))) (.spC (.spT (.lf 38355614 38355614) (.lf 40241569 46964234)) (.spT (.lf 38313303 38313303) (.lf 40221929 46924955)))) (.spC (.spC (.spT (.lf 38272775 38272775) (.lf 40202309 46866036)) (.spT (.lf 38233971 38233971) (.lf 40182688 46826795))) (.spC (.spT (.lf 38196835 38196835) (.lf 40163068 46787545)) (.spT (.lf 38161312 38161312) (.lf 40163068 46767934))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) c4_B2b_sub_52_p0 c4_B2b_sub_52_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) c4_B2b_sub_52_p2 c4_B2b_sub_52_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) c4_B2b_sub_52_p4 c4_B2b_sub_52_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) c4_B2b_sub_52_p6 c4_B2b_sub_52_p7)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10257123 10257123) (.lf 10839748 12425421)) (.spT (.lf 10243245 10243245) (.lf 10829131 12414804))) (.lf 17468196 17468196)) (.spT (.spC (.spT (.lf 10229423 10229423) (.lf 10818535 12404993)) (.spT (.lf 10215658 10215658) (.lf 10807939 12383801))) (.lf 17446864 17446864))) (.spC (.spT (.lf 23242611 23242611) (.lf 24180704 27791940)) (.spT (.lf 23226329 23226329) (.lf 24180704 27780122)))) (.spT (.spC (.spT (.spC (.spT (.lf 10201949 10201949) (.lf 10795227 12371490)) (.spT (.lf 10188296 10188296) (.lf 10784648 12360911))) (.lf 17425749 17425749)) (.spT (.spC (.spT (.lf 10174699 10174699) (.lf 10768904 12337787)) (.spT (.lf 10161156 10161156) (.lf 10758336 12327219))) (.lf 17404846 17404846))) (.spC (.spT (.lf 23210255 23210255) (.lf 24157119 27757966)) (.spT (.lf 23194386 23194386) (.lf 24157119 27746165))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10147669 10147669) (.lf 10748178 12314781)) (.spT (.lf 10134236 10134236) (.lf 10742927 12304279))) (.lf 17384153 17384153)) (.spT (.spC (.spT (.lf 10120857 10120857) (.lf 10722067 12284193)) (.spT (.lf 10107532 10107532) (.lf 10716827 12273712))) (.lf 17363669 17363669))) (.spC (.spT (.lf 23178719 23178719) (.lf 24135935 27712156)) (.spT (.lf 23163253 23163253) (.lf 24135935 27712156)))) (.spT (.spC (.spT (.spC (.spT (.lf 10094260 10094260) (.lf 10701143 12259738)) (.spT (.lf 10081042 10081042) (.lf 10695911 12244039))) (.lf 17343389 17343389)) (.spT (.spC (.spT (.lf 10067877 10067877) (.lf 10685547 12231895)) (.spT (.lf 10054764 10054764) (.lf 10669879 12216227))) (.lf 17323313 17323313))) (.spC (.spT (.lf 23147985 23147985) (.lf 24124219 27680942)) (.spT (.lf 23132912 23132912) (.lf 24124219 27680942)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10041704 10041704) (.lf 10655142 12203422)) (.spT (.lf 10028695 10028695) (.lf 10644757 12193037))) (.lf 17303436 17303436)) (.spT (.spC (.spT (.lf 10015738 10015738) (.lf 10634502 12175494)) (.spT (.lf 10002833 10002833) (.lf 10624127 12159931))) (.lf 17283758 17283758))) (.spC (.spT (.lf 23118031 23118031) (.lf 24112451 27673287)) (.spT (.lf 23103342 23103342) (.lf 24100666 27649717)))) (.spT (.spC (.spT (.spC (.spT (.lf 9989978 9989978) (.lf 10618939 12147365)) (.spT (.lf 9977175 9977175) (.lf 10608579 12137006))) (.lf 17264276 17264276)) (.spT (.spC (.spT (.lf 9964421 9964421) (.lf 10598349 12124872)) (.spT (.lf 9951718 9951718) (.lf 10577649 12104172))) (.lf 17244987 17244987))) (.spC (.spT (.lf 23088840 23088840) (.lf 24077164 27632509)) (.spT (.lf 23074525 23074525) (.lf 24077164 27608973))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9939065 9939065) (.lf 10572717 12097219)) (.spT (.lf 9926462 9926462) (.lf 10562402 12081747))) (.lf 17225889 17225889)) (.spT (.spC (.spT (.lf 9913908 9913908) (.lf 10551682 12068903)) (.spT (.lf 9901403 9901403) (.lf 10541418 12053506))) (.lf 17206980 17206980))) (.spC (.spT (.lf 23060394 23060394) (.lf 24065414 27586922)) (.spT (.lf 23046444 23046444) (.lf 24065414 27586922)))) (.spT (.spC (.spT (.spC (.spT (.lf 9888946 9888946) (.lf 10530233 12044679)) (.spT (.lf 9876538 9876538) (.lf 10514935 12024281))) (.lf 17188257 17188257)) (.spT (.spC (.spT (.lf 9864179 9864179) (.lf 10509865 12019989)) (.spT (.lf 9851867 9851867) (.lf 10494596 12004720))) (.lf 17169719 17169719))) (.spC (.spT (.lf 23032674 23032674) (.lf 24053663 27567514)) (.spT (.lf 23019082 23019082) (.lf 24053663 27555780)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 40362704 40362704) (.lf 41494783 49151618)) (.spT (.lf 40240026 40240026) (.lf 41413818 48989688))) (.spC (.spT (.lf 40122329 40122329) (.lf 41333167 48868791)) (.spT (.lf 40009388 40009388) (.lf 41252517 48747816)))) (.spC (.spC (.spT (.lf 39900991 39900991) (.lf 41171788 48626683)) (.spT (.lf 39796938 39796938) (.lf 41091453 48506180))) (.spC (.spT (.lf 39697040 39697040) (.lf 41031260 48405820)) (.spT (.lf 39601120 39601120) (.lf 40971185 48305695))))) (.spC (.spC (.spC (.spT (.lf 39509009 39509009) (.lf 40911883 48186997)) (.spT (.lf 39420548 39420548) (.lf 40852012 48107168))) (.spC (.spT (.lf 39335588 39335588) (.lf 40792141 48027301)) (.spT (.lf 39253985 39253985) (.lf 40752344 47927808)))) (.spC (.spC (.spT (.lf 39175606 39175606) (.lf 40692890 47828780)) (.spT (.lf 39100323 39100323) (.lf 40653190 47769230))) (.spC (.spT (.lf 39028014 39028014) (.lf 40613489 47689868)) (.spT (.lf 38958565 38958565) (.lf 40573866 47610622)))))) (.spC (.spC (.spC (.spC (.spT (.lf 38891866 38891866) (.lf 40517504 47535859)) (.spT (.lf 38827814 38827814) (.lf 40477955 47456762))) (.spC (.spT (.lf 38766310 38766310) (.lf 40458210 47397545)) (.spT (.lf 38707260 38707260) (.lf 40418719 47338309)))) (.spC (.spC (.spT (.lf 38650574 38650574) (.lf 40379200 47279063)) (.spT (.lf 38596168 38596168) (.lf 40359483 47219914))) (.spC (.spT (.lf 38543960 38543960) (.lf 40339796 47160832)) (.spT (.lf 38493873 38493873) (.lf 40300421 47101770))))) (.spC (.spC (.spC (.spT (.lf 38445833 38445833) (.lf 40280906 47062547)) (.spT (.lf 38399769 38399769) (.lf 40261247 47003571))) (.spC (.spT (.lf 38355614 38355614) (.lf 40241569 46964234)) (.spT (.lf 38313303 38313303) (.lf 40221929 46924955)))) (.spC (.spC (.spT (.lf 38272775 38272775) (.lf 40202309 46866036)) (.spT (.lf 38233971 38233971) (.lf 40182688 46826795))) (.spC (.spT (.lf 38196835 38196835) (.lf 40163068 46787545)) (.spT (.lf 38161312 38161312) (.lf 40163068 46767934))))))) = true) :=
  ⟨c4_B2b_sub_50, c4_B2b_sub_51, c4_B2b_sub_52⟩
