-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P01_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:04.644405+00:00
-- url     : https://prove2.me/submissions/5693a1d2-dd58-4639-81b2-897db4f9173d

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
import Definitions.hex_4b.hex_86.Def_YuHalf_Cert_Data_C4_B3_Base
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

private theorem c4_B3_sub_20_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 103507733 103507733) (.lf 103835093 138718676)) (.spT (.lf 103148514 103148514) (.lf 103733692 138211668))) (.spC (.spT (.lf 102871189 102871189) (.lf 103683139 137806681)) (.spT (.lf 102661630 102661630) (.lf 103683139 137502922)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_20_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102508643 102508643) (.lf 103733716 137249789)) (.spT (.lf 102403250 102403250) (.lf 103835068 137097761))) (.spC (.spT (.lf 102338176 102338176) (.lf 103936296 136945733)) (.spT (.lf 102307470 102307470) (.lf 104088696 136844134)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_20_p2 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102306223 102306223) (.lf 104238598 136790974)) (.spT (.lf 102330350 102330350) (.lf 104442388 136790974))) (.spC (.spT (.lf 102376434 102376434) (.lf 104595405 136790974)) (.spT (.lf 102441592 102441592) (.lf 104799892 136842096)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_20_p3 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 102523381 102523381) (.lf 105055405 136892819)) (.spT (.lf 102619718 102619718) (.lf 105260692 136995462))) (.spC (.spT (.lf 102728819 102728819) (.lf 105466732 137046985)) (.spT (.lf 102849146 102849146) (.lf 105724597 137150131)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_20 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 103507733 103507733) (.lf 103835093 138718676)) (.spT (.lf 103148514 103148514) (.lf 103733692 138211668))) (.spC (.spT (.lf 102871189 102871189) (.lf 103683139 137806681)) (.spT (.lf 102661630 102661630) (.lf 103683139 137502922)))) (.spC (.spC (.spT (.lf 102508643 102508643) (.lf 103733716 137249789)) (.spT (.lf 102403250 102403250) (.lf 103835068 137097761))) (.spC (.spT (.lf 102338176 102338176) (.lf 103936296 136945733)) (.spT (.lf 102307470 102307470) (.lf 104088696 136844134))))) (.spC (.spC (.spC (.spT (.lf 102306223 102306223) (.lf 104238598 136790974)) (.spT (.lf 102330350 102330350) (.lf 104442388 136790974))) (.spC (.spT (.lf 102376434 102376434) (.lf 104595405 136790974)) (.spT (.lf 102441592 102441592) (.lf 104799892 136842096)))) (.spC (.spC (.spT (.lf 102523381 102523381) (.lf 105055405 136892819)) (.spT (.lf 102619718 102619718) (.lf 105260692 136995462))) (.spC (.spT (.lf 102728819 102728819) (.lf 105466732 137046985)) (.spT (.lf 102849146 102849146) (.lf 105724597 137150131)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) c4_B3_sub_20_p0 c4_B3_sub_20_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) c4_B3_sub_20_p2 c4_B3_sub_20_p3))

private theorem c4_B3_sub_21_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 163783120 222310197) (.lf 193218797 264576808)) (.spT (.lf 164285986 221703098) (.lf 194259642 264576808))) (.spC (.spT (.lf 165171421 222041986) (.lf 195306622 264765310)) (.spT (.lf 165919767 222130906) (.lf 196645649 265339178)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_21_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 166888958 222546991) (.lf 197794321 266007658)) (.spT (.lf 168034275 223121354) (.lf 199151733 266880280))) (.spC (.spT (.lf 168796318 223798119) (.lf 200519060 267661664)) (.spT (.lf 169870928 224500844) (.lf 201795626 268643638)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_21 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 163783120 222310197) (.lf 193218797 264576808)) (.spT (.lf 164285986 221703098) (.lf 194259642 264576808))) (.spC (.spT (.lf 165171421 222041986) (.lf 195306622 264765310)) (.spT (.lf 165919767 222130906) (.lf 196645649 265339178)))) (.spC (.spC (.spT (.lf 166888958 222546991) (.lf 197794321 266007658)) (.spT (.lf 168034275 223121354) (.lf 199151733 266880280))) (.spC (.spT (.lf 168796318 223798119) (.lf 200519060 267661664)) (.spT (.lf 169870928 224500844) (.lf 201795626 268643638))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B3_sub_21_p0 c4_B3_sub_21_p1)

private theorem c4_B3_sub_22_p0 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 311744411 438968954) (.lf 311744411 438968954)) (.lf 367772209 529475396)) (.spT (.spC (.lf 315816224 442088693) (.lf 315816224 442088693)) (.lf 374300710 532739646))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_22_p1 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 320948189 444662839) (.lf 380383038 536786856)) (.spT (.lf 326000005 449399647) (.lf 386370376 541464464))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_22 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 311744411 438968954) (.lf 311744411 438968954)) (.lf 367772209 529475396)) (.spT (.spC (.lf 315816224 442088693) (.lf 315816224 442088693)) (.lf 374300710 532739646))) (.spC (.spT (.lf 320948189 444662839) (.lf 380383038 536786856)) (.spT (.lf 326000005 449399647) (.lf 386370376 541464464)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B3_sub_22_p0 c4_B3_sub_22_p1)

theorem c4_B3_sub_23 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 597343838 909560700) (.lf 597343838 909560700)) (.lf 701467993 1112328792)) (.spT (.spC (.lf 617108651 925739354) (.lf 617108651 925739354)) (.lf 728017579 1130494298))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_24 :
    evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1125027367 2009004065) (.lf 1125027367 2009004065)) (.lf 1321133055 2514750313)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_bot_s0_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B3_sub_26_p0 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 17183454 21814405) (.spT (.lf 17174992 17174992) (.lf 17149893 21747283))) (.lf 21354196 27069540)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p1 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩ ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17076875 17076875) (.lf 17066381 21614760)) (.spT (.lf 16980243 16980243) (.lf 16999781 21514860))) (.lf 21188015 26861814)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p2 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩ ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16885062 16885062) (.lf 16917560 21411708)) (.spT (.lf 16791299 16791299) (.lf 16835276 21296511))) (.lf 21044115 26656200)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p3 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩ ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16698923 16698923) (.lf 16753329 21193676)) (.spT (.lf 16607903 16607903) (.lf 16687950 21095608))) (.lf 20900819 26451490)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p4 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩ ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16518209 16518209) (.lf 16605955 20997236)) (.spT (.lf 16429812 16429812) (.lf 16541341 20892237))) (.lf 20757761 26268078)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p5 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩ ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16342685 16342685) (.lf 16460683 20798954)) (.spT (.lf 16256800 16256800) (.lf 16396508 20702693))) (.lf 20616277 26065957)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p6 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩ ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16172131 16172131) (.lf 16332065 20600547)) (.spT (.lf 16088652 16088652) (.lf 16260642 20513252))) (.lf 20496024 25885382)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p7 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩ ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16006338 16006338) (.lf 16197699 20423382)) (.spT (.lf 15925165 15925165) (.lf 16118454 20328288))) (.lf 20366302 25705767)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p8 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15845109 15845109) (.lf 16063262 20245876)) (.spT (.lf 15766148 15766148) (.lf 15993083 20152304))) (.lf 20238814 25528239)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p9 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15688258 15688258) (.lf 15922812 20056943)) (.spT (.lf 15611418 15611418) (.lf 15860795 19979422))) (.lf 20120459 25370432)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p10 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15535608 15535608) (.lf 15798894 19890027)) (.spT (.lf 15460806 15460806) (.lf 15729499 19805211))) (.lf 20012588 25213582)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p11 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15386992 15386992) (.lf 15675979 19724361)) (.spT (.lf 15314148 15314148) (.lf 15614625 19647668))) (.lf 19905465 25057766)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p12 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15242254 15242254) (.lf 15550924 19567092)) (.spT (.lf 15171291 15171291) (.lf 15505630 19491602))) (.lf 19789230 24902720)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p13 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15101242 15101242) (.lf 15445165 19408868)) (.spT (.lf 15032089 15032089) (.lf 15385067 19326233))) (.lf 19692886 24748568)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p14 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14963815 14963815) (.lf 15325202 19256998)) (.spT (.lf 14896403 14896403) (.lf 15280391 19182314))) (.lf 19578020 24595426)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_26_p15 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14829837 14829837) (.lf 15228193 19105689)) (.spT (.lf 14764102 14764102) (.lf 15168765 19031406))) (.lf 19473070 24461853)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_26 :
    evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17183454 21814405) (.spT (.lf 17174992 17174992) (.lf 17149893 21747283))) (.lf 21354196 27069540)) (.spT (.spC (.spT (.lf 17076875 17076875) (.lf 17066381 21614760)) (.spT (.lf 16980243 16980243) (.lf 16999781 21514860))) (.lf 21188015 26861814))) (.spC (.spT (.spC (.spT (.lf 16885062 16885062) (.lf 16917560 21411708)) (.spT (.lf 16791299 16791299) (.lf 16835276 21296511))) (.lf 21044115 26656200)) (.spT (.spC (.spT (.lf 16698923 16698923) (.lf 16753329 21193676)) (.spT (.lf 16607903 16607903) (.lf 16687950 21095608))) (.lf 20900819 26451490)))) (.spC (.spC (.spT (.spC (.spT (.lf 16518209 16518209) (.lf 16605955 20997236)) (.spT (.lf 16429812 16429812) (.lf 16541341 20892237))) (.lf 20757761 26268078)) (.spT (.spC (.spT (.lf 16342685 16342685) (.lf 16460683 20798954)) (.spT (.lf 16256800 16256800) (.lf 16396508 20702693))) (.lf 20616277 26065957))) (.spC (.spT (.spC (.spT (.lf 16172131 16172131) (.lf 16332065 20600547)) (.spT (.lf 16088652 16088652) (.lf 16260642 20513252))) (.lf 20496024 25885382)) (.spT (.spC (.spT (.lf 16006338 16006338) (.lf 16197699 20423382)) (.spT (.lf 15925165 15925165) (.lf 16118454 20328288))) (.lf 20366302 25705767))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15845109 15845109) (.lf 16063262 20245876)) (.spT (.lf 15766148 15766148) (.lf 15993083 20152304))) (.lf 20238814 25528239)) (.spT (.spC (.spT (.lf 15688258 15688258) (.lf 15922812 20056943)) (.spT (.lf 15611418 15611418) (.lf 15860795 19979422))) (.lf 20120459 25370432))) (.spC (.spT (.spC (.spT (.lf 15535608 15535608) (.lf 15798894 19890027)) (.spT (.lf 15460806 15460806) (.lf 15729499 19805211))) (.lf 20012588 25213582)) (.spT (.spC (.spT (.lf 15386992 15386992) (.lf 15675979 19724361)) (.spT (.lf 15314148 15314148) (.lf 15614625 19647668))) (.lf 19905465 25057766)))) (.spC (.spC (.spT (.spC (.spT (.lf 15242254 15242254) (.lf 15550924 19567092)) (.spT (.lf 15171291 15171291) (.lf 15505630 19491602))) (.lf 19789230 24902720)) (.spT (.spC (.spT (.lf 15101242 15101242) (.lf 15445165 19408868)) (.spT (.lf 15032089 15032089) (.lf 15385067 19326233))) (.lf 19692886 24748568))) (.spC (.spT (.spC (.spT (.lf 14963815 14963815) (.lf 15325202 19256998)) (.spT (.lf 14896403 14896403) (.lf 15280391 19182314))) (.lf 19578020 24595426)) (.spT (.spC (.spT (.lf 14829837 14829837) (.lf 15228193 19105689)) (.spT (.lf 14764102 14764102) (.lf 15168765 19031406))) (.lf 19473070 24461853)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208981727394096161006114832384, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208943041767868492872524234752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208923698954754658805728935936, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p0 c4_B3_sub_26_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208962384580982326939319533568, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p2 c4_B3_sub_26_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209020413020323829139705430016, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209001070207209995072910131200, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p4 c4_B3_sub_26_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209039755833437663206500728832, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p6 c4_B3_sub_26_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p8 c4_B3_sub_26_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p10 c4_B3_sub_26_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p12 c4_B3_sub_26_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) c4_B3_sub_26_p14 c4_B3_sub_26_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 103507733 103507733) (.lf 103835093 138718676)) (.spT (.lf 103148514 103148514) (.lf 103733692 138211668))) (.spC (.spT (.lf 102871189 102871189) (.lf 103683139 137806681)) (.spT (.lf 102661630 102661630) (.lf 103683139 137502922)))) (.spC (.spC (.spT (.lf 102508643 102508643) (.lf 103733716 137249789)) (.spT (.lf 102403250 102403250) (.lf 103835068 137097761))) (.spC (.spT (.lf 102338176 102338176) (.lf 103936296 136945733)) (.spT (.lf 102307470 102307470) (.lf 104088696 136844134))))) (.spC (.spC (.spC (.spT (.lf 102306223 102306223) (.lf 104238598 136790974)) (.spT (.lf 102330350 102330350) (.lf 104442388 136790974))) (.spC (.spT (.lf 102376434 102376434) (.lf 104595405 136790974)) (.spT (.lf 102441592 102441592) (.lf 104799892 136842096)))) (.spC (.spC (.spT (.lf 102523381 102523381) (.lf 105055405 136892819)) (.spT (.lf 102619718 102619718) (.lf 105260692 136995462))) (.spC (.spT (.lf 102728819 102728819) (.lf 105466732 137046985)) (.spT (.lf 102849146 102849146) (.lf 105724597 137150131)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 163783120 222310197) (.lf 193218797 264576808)) (.spT (.lf 164285986 221703098) (.lf 194259642 264576808))) (.spC (.spT (.lf 165171421 222041986) (.lf 195306622 264765310)) (.spT (.lf 165919767 222130906) (.lf 196645649 265339178)))) (.spC (.spC (.spT (.lf 166888958 222546991) (.lf 197794321 266007658)) (.spT (.lf 168034275 223121354) (.lf 199151733 266880280))) (.spC (.spT (.lf 168796318 223798119) (.lf 200519060 267661664)) (.spT (.lf 169870928 224500844) (.lf 201795626 268643638))))) = true) ∧
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 311744411 438968954) (.lf 311744411 438968954)) (.lf 367772209 529475396)) (.spT (.spC (.lf 315816224 442088693) (.lf 315816224 442088693)) (.lf 374300710 532739646))) (.spC (.spT (.lf 320948189 444662839) (.lf 380383038 536786856)) (.spT (.lf 326000005 449399647) (.lf 386370376 541464464)))) = true) ∧
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 597343838 909560700) (.lf 597343838 909560700)) (.lf 701467993 1112328792)) (.spT (.spC (.lf 617108651 925739354) (.lf 617108651 925739354)) (.lf 728017579 1130494298))) = true) ∧
    (evalC4Tree fn4_B3_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1125027367 2009004065) (.lf 1125027367 2009004065)) (.lf 1321133055 2514750313)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 64)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 64)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B3_s0_3 ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 17183454 21814405) (.spT (.lf 17174992 17174992) (.lf 17149893 21747283))) (.lf 21354196 27069540)) (.spT (.spC (.spT (.lf 17076875 17076875) (.lf 17066381 21614760)) (.spT (.lf 16980243 16980243) (.lf 16999781 21514860))) (.lf 21188015 26861814))) (.spC (.spT (.spC (.spT (.lf 16885062 16885062) (.lf 16917560 21411708)) (.spT (.lf 16791299 16791299) (.lf 16835276 21296511))) (.lf 21044115 26656200)) (.spT (.spC (.spT (.lf 16698923 16698923) (.lf 16753329 21193676)) (.spT (.lf 16607903 16607903) (.lf 16687950 21095608))) (.lf 20900819 26451490)))) (.spC (.spC (.spT (.spC (.spT (.lf 16518209 16518209) (.lf 16605955 20997236)) (.spT (.lf 16429812 16429812) (.lf 16541341 20892237))) (.lf 20757761 26268078)) (.spT (.spC (.spT (.lf 16342685 16342685) (.lf 16460683 20798954)) (.spT (.lf 16256800 16256800) (.lf 16396508 20702693))) (.lf 20616277 26065957))) (.spC (.spT (.spC (.spT (.lf 16172131 16172131) (.lf 16332065 20600547)) (.spT (.lf 16088652 16088652) (.lf 16260642 20513252))) (.lf 20496024 25885382)) (.spT (.spC (.spT (.lf 16006338 16006338) (.lf 16197699 20423382)) (.spT (.lf 15925165 15925165) (.lf 16118454 20328288))) (.lf 20366302 25705767))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15845109 15845109) (.lf 16063262 20245876)) (.spT (.lf 15766148 15766148) (.lf 15993083 20152304))) (.lf 20238814 25528239)) (.spT (.spC (.spT (.lf 15688258 15688258) (.lf 15922812 20056943)) (.spT (.lf 15611418 15611418) (.lf 15860795 19979422))) (.lf 20120459 25370432))) (.spC (.spT (.spC (.spT (.lf 15535608 15535608) (.lf 15798894 19890027)) (.spT (.lf 15460806 15460806) (.lf 15729499 19805211))) (.lf 20012588 25213582)) (.spT (.spC (.spT (.lf 15386992 15386992) (.lf 15675979 19724361)) (.spT (.lf 15314148 15314148) (.lf 15614625 19647668))) (.lf 19905465 25057766)))) (.spC (.spC (.spT (.spC (.spT (.lf 15242254 15242254) (.lf 15550924 19567092)) (.spT (.lf 15171291 15171291) (.lf 15505630 19491602))) (.lf 19789230 24902720)) (.spT (.spC (.spT (.lf 15101242 15101242) (.lf 15445165 19408868)) (.spT (.lf 15032089 15032089) (.lf 15385067 19326233))) (.lf 19692886 24748568))) (.spC (.spT (.spC (.spT (.lf 14963815 14963815) (.lf 15325202 19256998)) (.spT (.lf 14896403 14896403) (.lf 15280391 19182314))) (.lf 19578020 24595426)) (.spT (.spC (.spT (.lf 14829837 14829837) (.lf 15228193 19105689)) (.spT (.lf 14764102 14764102) (.lf 15168765 19031406))) (.lf 19473070 24461853)))))) = true) :=
  ⟨c4_B3_sub_20, c4_B3_sub_21, c4_B3_sub_22, c4_B3_sub_23, c4_B3_sub_24, c4_B3_bot_s0_3, c4_B3_sub_26⟩
