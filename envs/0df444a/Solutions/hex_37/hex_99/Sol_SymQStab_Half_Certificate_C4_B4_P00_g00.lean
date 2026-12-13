-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:42.093899+00:00
-- url     : https://prove2.me/submissions/229eb721-99fd-4f53-a2cf-a96ced4cf453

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

theorem c4_B4_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B4_sub_1_p0 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 16115162 22764807) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p1 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 15469188 21847854) (.spC (.lf 15167056 21424868) (.spC (.lf 15018940 21217506) (.spC (.spT (.lf 13587187 13587187) (.lf 14989492 21173333)) (.spT (.lf 13506147 13506147) (.lf 14916443 21071066)))))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p2 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13426547 13426547) (.lf 14847357 20974710)) (.spT (.lf 13348349 13348349) (.lf 14789473 20887884))) (.spC (.spT (.lf 13271518 13271518) (.lf 14731814 20801395)) (.spT (.lf 13196017 13196017) (.lf 14660021 20715244)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p3 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13121812 13121812) (.lf 14602583 20629213)) (.spT (.lf 13048870 13048870) (.lf 14545653 20543817))) (.spC (.spT (.lf 12977159 12977159) (.lf 14488972 20458879)) (.spT (.lf 12906648 12906648) (.lf 14418431 20374230)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p4 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12837308 12837308) (.lf 14362895 20290623)) (.spT (.lf 12769109 12769109) (.lf 14306899 20206630))) (.spC (.spT (.lf 12702024 12702024) (.lf 14251121 20136908)) (.spT (.lf 12636025 12636025) (.lf 14195561 20053568)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p5 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12571086 12571086) (.lf 14153996 19984275)) (.spT (.lf 12507182 12507182) (.lf 14098868 19901584))) (.spC (.spT (.lf 12444288 12444288) (.lf 14043929 19832983)) (.spT (.lf 12382381 12382381) (.lf 13989176 19757699)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p6 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 31050607 44032736) (.spC (.lf 29837693 42334656) (.spC (.lf 29371479 41635335) (.spC (.lf 29142014 41291138) (.lf 29142014 41291138))))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p7 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 53401675 76116369) (.spC (.lf 52150074 74343267) (.spC (.lf 51742651 73732133) (.spC (.lf 51540531 73428953) (.lf 51540531 73428953))))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p8 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 97748516 140862594) (.spC (.lf 96603026 139144359) (.spC (.lf 96036993 138389647) (.lf 96036993 138389647)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p9 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 185167915 272633047) (.spC (.lf 184082946 271186423) (.lf 184082946 271186423))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p10 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 355127045 545412511) (.lf 355127045 545412511)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p11 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 674434210 1123627168) (.lf 674434210 1123627168)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_1_p12 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1234058216 2365563118) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_1 :
    evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16115162 22764807) (.spC (.spC (.lf 15469188 21847854) (.spC (.lf 15167056 21424868) (.spC (.lf 15018940 21217506) (.spC (.spT (.lf 13587187 13587187) (.lf 14989492 21173333)) (.spT (.lf 13506147 13506147) (.lf 14916443 21071066)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13426547 13426547) (.lf 14847357 20974710)) (.spT (.lf 13348349 13348349) (.lf 14789473 20887884))) (.spC (.spT (.lf 13271518 13271518) (.lf 14731814 20801395)) (.spT (.lf 13196017 13196017) (.lf 14660021 20715244)))) (.spC (.spC (.spT (.lf 13121812 13121812) (.lf 14602583 20629213)) (.spT (.lf 13048870 13048870) (.lf 14545653 20543817))) (.spC (.spT (.lf 12977159 12977159) (.lf 14488972 20458879)) (.spT (.lf 12906648 12906648) (.lf 14418431 20374230))))) (.spC (.spC (.spC (.spT (.lf 12837308 12837308) (.lf 14362895 20290623)) (.spT (.lf 12769109 12769109) (.lf 14306899 20206630))) (.spC (.spT (.lf 12702024 12702024) (.lf 14251121 20136908)) (.spT (.lf 12636025 12636025) (.lf 14195561 20053568)))) (.spC (.spC (.spT (.lf 12571086 12571086) (.lf 14153996 19984275)) (.spT (.lf 12507182 12507182) (.lf 14098868 19901584))) (.spC (.spT (.lf 12444288 12444288) (.lf 14043929 19832983)) (.spT (.lf 12382381 12382381) (.lf 13989176 19757699)))))))) (.spC (.lf 31050607 44032736) (.spC (.lf 29837693 42334656) (.spC (.lf 29371479 41635335) (.spC (.lf 29142014 41291138) (.lf 29142014 41291138)))))) (.spC (.lf 53401675 76116369) (.spC (.lf 52150074 74343267) (.spC (.lf 51742651 73732133) (.spC (.lf 51540531 73428953) (.lf 51540531 73428953)))))) (.spC (.lf 97748516 140862594) (.spC (.lf 96603026 139144359) (.spC (.lf 96036993 138389647) (.lf 96036993 138389647))))) (.spC (.lf 185167915 272633047) (.spC (.lf 184082946 271186423) (.lf 184082946 271186423)))) (.spC (.lf 355127045 545412511) (.lf 355127045 545412511))) (.spC (.lf 674434210 1123627168) (.lf 674434210 1123627168))) (.lf 1234058216 2365563118)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B4_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B4_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B4_sub_1_p2 c4_B4_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B4_sub_1_p4 c4_B4_sub_1_p5)))) c4_B4_sub_1_p6) c4_B4_sub_1_p7) c4_B4_sub_1_p8) c4_B4_sub_1_p9) c4_B4_sub_1_p10) c4_B4_sub_1_p11) c4_B4_sub_1_p12)

theorem c4_B4_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B4_sub_3_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16582333 23404541) (.lf 20311374 28720409)) (.spT (.lf 19795828 19795828) (.lf 20114177 28404892))) (.spC (.spT (.lf 19567727 19567727) (.lf 19918355 28131032)) (.spT (.lf 16041977 22576715) (.lf 19743972 27859770)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15826527 22317778) (.lf 19572903 27593287)) (.spT (.lf 15627501 22054493) (.lf 19420584 27364809))) (.spC (.spT (.lf 15505883 21850074) (.lf 19269447 27119063)) (.spT (.lf 15370131 21577911) (.lf 19100745 26875384)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p2 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15176339 21323203) (.lf 18951916 26653430)) (.spT (.lf 15072898 21138090) (.lf 18822740 26431986))) (.spC (.spT (.lf 14955595 20959562) (.lf 18676256 26212258)) (.spT (.lf 14766823 20655823) (.lf 18530915 26012415)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p3 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14652384 20499980) (.lf 18387305 25815061)) (.spT (.lf 14409745 20339108) (.lf 18261855 25617926))) (.spC (.spT (.lf 14453334 20179304) (.lf 18137517 25422180)) (.spT (.lf 14214182 19880192) (.lf 18014013 25228102)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p4 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14124872 19733653) (.lf 17900828 25047962)) (.spT (.lf 14035474 19592986) (.lf 17787532 24873659))) (.spC (.spT (.lf 13946770 19453427) (.lf 17675114 24700727)) (.spT (.lf 13851709 19317088) (.lf 17554641 24528622)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p5 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 13634505 19057652) (.lf 17452167 24375109)) (.spT (.lf 13561416 18933067) (.lf 17358612 24222019))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p6 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 13475657 18814217) (.lf 17248841 24069723)) (.spT (.spC (.lf 13403419 18682678) (.lf 13403419 18682678)) (.lf 17156376 23910012))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p7 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 13200248 18437607) (.lf 17066988 23771041)) (.spT (.spC (.lf 13123129 18319202) (.lf 13123129 18319202)) (.lf 16967278 23621476))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p8 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 13046459 18209796) (.lf 13059200 18146092)) (.lf 16868149 23481092)) (.spT (.spC (.spT (.lf 13324615 13324615) (.lf 13008299 18083171)) (.spT (.lf 13267334 13267334) (.lf 12957584 18019777))) (.lf 16786026 23341482))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p9 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13210702 13210702) (.lf 12919417 17940354)) (.spT (.lf 13154707 13154707) (.lf 12868999 17877332))) (.lf 16687596 23209973)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p10 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13099339 13099339) (.lf 12826057 17817591)) (.spT (.lf 13044587 13044587) (.lf 12788771 17755449))) (.lf 16622537 23079856)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p11 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12990442 12990442) (.lf 12738888 17682142)) (.spT (.lf 12936893 12936893) (.lf 12701821 17620363))) (.lf 16525580 22950780)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_3_p12 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12883930 12883930) (.lf 12652217 17554372)) (.spT (.lf 12831543 12831543) (.lf 12615330 17505189))) (.lf 16445046 22821926)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_3 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 16582333 23404541) (.lf 20311374 28720409)) (.spT (.lf 19795828 19795828) (.lf 20114177 28404892))) (.spC (.spT (.lf 19567727 19567727) (.lf 19918355 28131032)) (.spT (.lf 16041977 22576715) (.lf 19743972 27859770)))) (.spC (.spC (.spT (.lf 15826527 22317778) (.lf 19572903 27593287)) (.spT (.lf 15627501 22054493) (.lf 19420584 27364809))) (.spC (.spT (.lf 15505883 21850074) (.lf 19269447 27119063)) (.spT (.lf 15370131 21577911) (.lf 19100745 26875384))))) (.spC (.spC (.spC (.spT (.lf 15176339 21323203) (.lf 18951916 26653430)) (.spT (.lf 15072898 21138090) (.lf 18822740 26431986))) (.spC (.spT (.lf 14955595 20959562) (.lf 18676256 26212258)) (.spT (.lf 14766823 20655823) (.lf 18530915 26012415)))) (.spC (.spC (.spT (.lf 14652384 20499980) (.lf 18387305 25815061)) (.spT (.lf 14409745 20339108) (.lf 18261855 25617926))) (.spC (.spT (.lf 14453334 20179304) (.lf 18137517 25422180)) (.spT (.lf 14214182 19880192) (.lf 18014013 25228102)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14124872 19733653) (.lf 17900828 25047962)) (.spT (.lf 14035474 19592986) (.lf 17787532 24873659))) (.spC (.spT (.lf 13946770 19453427) (.lf 17675114 24700727)) (.spT (.lf 13851709 19317088) (.lf 17554641 24528622)))) (.spC (.spC (.spT (.lf 13634505 19057652) (.lf 17452167 24375109)) (.spT (.lf 13561416 18933067) (.lf 17358612 24222019))) (.spC (.spT (.lf 13475657 18814217) (.lf 17248841 24069723)) (.spT (.spC (.lf 13403419 18682678) (.lf 13403419 18682678)) (.lf 17156376 23910012))))) (.spC (.spC (.spC (.spT (.lf 13200248 18437607) (.lf 17066988 23771041)) (.spT (.spC (.lf 13123129 18319202) (.lf 13123129 18319202)) (.lf 16967278 23621476))) (.spC (.spT (.spC (.lf 13046459 18209796) (.lf 13059200 18146092)) (.lf 16868149 23481092)) (.spT (.spC (.spT (.lf 13324615 13324615) (.lf 13008299 18083171)) (.spT (.lf 13267334 13267334) (.lf 12957584 18019777))) (.lf 16786026 23341482)))) (.spC (.spC (.spT (.spC (.spT (.lf 13210702 13210702) (.lf 12919417 17940354)) (.spT (.lf 13154707 13154707) (.lf 12868999 17877332))) (.lf 16687596 23209973)) (.spT (.spC (.spT (.lf 13099339 13099339) (.lf 12826057 17817591)) (.spT (.lf 13044587 13044587) (.lf 12788771 17755449))) (.lf 16622537 23079856))) (.spC (.spT (.spC (.spT (.lf 12990442 12990442) (.lf 12738888 17682142)) (.spT (.lf 12936893 12936893) (.lf 12701821 17620363))) (.lf 16525580 22950780)) (.spT (.spC (.spT (.lf 12883930 12883930) (.lf 12652217 17554372)) (.spT (.lf 12831543 12831543) (.lf 12615330 17505189))) (.lf 16445046 22821926))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B4_sub_3_p0 c4_B4_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B4_sub_3_p2 c4_B4_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B4_sub_3_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) c4_B4_sub_3_p5 c4_B4_sub_3_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) c4_B4_sub_3_p7 c4_B4_sub_3_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B4_sub_3_p9 c4_B4_sub_3_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B4_sub_3_p11 c4_B4_sub_3_p12)))))

private theorem c4_B4_sub_4_p0 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12779724 12779724) (.lf 12579171 17435196)) (.spT (.lf 12728464 12728464) (.lf 12530225 17374013))) (.lf 16366008 22713518)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p1 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12677752 12677752) (.lf 12493515 17315043)) (.spT (.lf 12627581 12627581) (.lf 12456984 17254158))) (.lf 16286251 22585908)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p2 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12577941 12577941) (.lf 12408525 17193329)) (.spT (.lf 12528825 12528825) (.lf 12372172 17132741))) (.lf 16207053 22474915)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p3 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12480224 12480224) (.lf 12341984 17079832)) (.spT (.lf 12432129 12432129) (.lf 12305791 17025541))) (.lf 16135900 22356327)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p4 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12384534 12384534) (.lf 12264096 16970874)) (.spT (.lf 12337430 12337430) (.lf 12222055 16910815))) (.lf 16065478 22254371)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p5 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12290810 12290810) (.lf 12198213 16863550)) (.spT (.lf 12244666 12244666) (.lf 12150842 16804336))) (.lf 16002845 22144763)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p6 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12198992 12198992) (.lf 12115081 16744709)) (.spT (.lf 12153779 12153779) (.lf 12079726 16691676))) (.lf 15924705 22035489)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p7 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12109021 12109021) (.lf 12044417 16639165)) (.spT (.lf 12064711 12064711) (.lf 12009199 16586338))) (.lf 15862681 21926947)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p8 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12020843 12020843) (.lf 11974297 16539062)) (.spT (.lf 11977409 11977409) (.lf 11939251 16480651))) (.lf 15785719 21818713)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p9 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11934404 11934404) (.lf 11900862 16434731)) (.spT (.lf 11891821 11891821) (.lf 11871920 16382636))) (.lf 15724176 21726399)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p10 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11849654 11849654) (.lf 11831401 16334578)) (.spT (.lf 11807897 11807897) (.lf 11802572 16282685))) (.lf 15662873 21634444)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p11 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11766543 11766543) (.lf 11773788 16236891)) (.spT (.lf 11725588 11725588) (.lf 11739328 16190945))) (.lf 15601809 21527582)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p12 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11685025 11685025) (.lf 11704925 16136382)) (.spT (.lf 11644848 11644848) (.lf 11676335 16090637))) (.lf 15533288 21435923)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p13 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11605053 11605053) (.lf 11644220 16046373)) (.spT (.lf 11565634 11565634) (.lf 11610205 15995351))) (.lf 15480274 21345041)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p14 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11526585 11526585) (.lf 11581705 15953671)) (.spT (.lf 11487901 11487901) (.lf 11553470 15908496))) (.lf 15419686 21254188)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_4_p15 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11449577 11449577) (.lf 11519677 15863538)) (.spT (.lf 11411609 11411609) (.lf 11485928 15812914))) (.lf 15359570 21164014)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_4 :
    evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12779724 12779724) (.lf 12579171 17435196)) (.spT (.lf 12728464 12728464) (.lf 12530225 17374013))) (.lf 16366008 22713518)) (.spT (.spC (.spT (.lf 12677752 12677752) (.lf 12493515 17315043)) (.spT (.lf 12627581 12627581) (.lf 12456984 17254158))) (.lf 16286251 22585908))) (.spC (.spT (.spC (.spT (.lf 12577941 12577941) (.lf 12408525 17193329)) (.spT (.lf 12528825 12528825) (.lf 12372172 17132741))) (.lf 16207053 22474915)) (.spT (.spC (.spT (.lf 12480224 12480224) (.lf 12341984 17079832)) (.spT (.lf 12432129 12432129) (.lf 12305791 17025541))) (.lf 16135900 22356327)))) (.spC (.spC (.spT (.spC (.spT (.lf 12384534 12384534) (.lf 12264096 16970874)) (.spT (.lf 12337430 12337430) (.lf 12222055 16910815))) (.lf 16065478 22254371)) (.spT (.spC (.spT (.lf 12290810 12290810) (.lf 12198213 16863550)) (.spT (.lf 12244666 12244666) (.lf 12150842 16804336))) (.lf 16002845 22144763))) (.spC (.spT (.spC (.spT (.lf 12198992 12198992) (.lf 12115081 16744709)) (.spT (.lf 12153779 12153779) (.lf 12079726 16691676))) (.lf 15924705 22035489)) (.spT (.spC (.spT (.lf 12109021 12109021) (.lf 12044417 16639165)) (.spT (.lf 12064711 12064711) (.lf 12009199 16586338))) (.lf 15862681 21926947))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12020843 12020843) (.lf 11974297 16539062)) (.spT (.lf 11977409 11977409) (.lf 11939251 16480651))) (.lf 15785719 21818713)) (.spT (.spC (.spT (.lf 11934404 11934404) (.lf 11900862 16434731)) (.spT (.lf 11891821 11891821) (.lf 11871920 16382636))) (.lf 15724176 21726399))) (.spC (.spT (.spC (.spT (.lf 11849654 11849654) (.lf 11831401 16334578)) (.spT (.lf 11807897 11807897) (.lf 11802572 16282685))) (.lf 15662873 21634444)) (.spT (.spC (.spT (.lf 11766543 11766543) (.lf 11773788 16236891)) (.spT (.lf 11725588 11725588) (.lf 11739328 16190945))) (.lf 15601809 21527582)))) (.spC (.spC (.spT (.spC (.spT (.lf 11685025 11685025) (.lf 11704925 16136382)) (.spT (.lf 11644848 11644848) (.lf 11676335 16090637))) (.lf 15533288 21435923)) (.spT (.spC (.spT (.lf 11605053 11605053) (.lf 11644220 16046373)) (.spT (.lf 11565634 11565634) (.lf 11610205 15995351))) (.lf 15480274 21345041))) (.spC (.spT (.spC (.spT (.lf 11526585 11526585) (.lf 11581705 15953671)) (.spT (.lf 11487901 11487901) (.lf 11553470 15908496))) (.lf 15419686 21254188)) (.spT (.spC (.spT (.lf 11449577 11449577) (.lf 11519677 15863538)) (.spT (.lf 11411609 11411609) (.lf 11485928 15812914))) (.lf 15359570 21164014)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p0 c4_B4_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p2 c4_B4_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p4 c4_B4_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p6 c4_B4_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p8 c4_B4_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p10 c4_B4_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p12 c4_B4_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B4_sub_4_p14 c4_B4_sub_4_p15))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B4_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16115162 22764807) (.spC (.spC (.lf 15469188 21847854) (.spC (.lf 15167056 21424868) (.spC (.lf 15018940 21217506) (.spC (.spT (.lf 13587187 13587187) (.lf 14989492 21173333)) (.spT (.lf 13506147 13506147) (.lf 14916443 21071066)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13426547 13426547) (.lf 14847357 20974710)) (.spT (.lf 13348349 13348349) (.lf 14789473 20887884))) (.spC (.spT (.lf 13271518 13271518) (.lf 14731814 20801395)) (.spT (.lf 13196017 13196017) (.lf 14660021 20715244)))) (.spC (.spC (.spT (.lf 13121812 13121812) (.lf 14602583 20629213)) (.spT (.lf 13048870 13048870) (.lf 14545653 20543817))) (.spC (.spT (.lf 12977159 12977159) (.lf 14488972 20458879)) (.spT (.lf 12906648 12906648) (.lf 14418431 20374230))))) (.spC (.spC (.spC (.spT (.lf 12837308 12837308) (.lf 14362895 20290623)) (.spT (.lf 12769109 12769109) (.lf 14306899 20206630))) (.spC (.spT (.lf 12702024 12702024) (.lf 14251121 20136908)) (.spT (.lf 12636025 12636025) (.lf 14195561 20053568)))) (.spC (.spC (.spT (.lf 12571086 12571086) (.lf 14153996 19984275)) (.spT (.lf 12507182 12507182) (.lf 14098868 19901584))) (.spC (.spT (.lf 12444288 12444288) (.lf 14043929 19832983)) (.spT (.lf 12382381 12382381) (.lf 13989176 19757699)))))))) (.spC (.lf 31050607 44032736) (.spC (.lf 29837693 42334656) (.spC (.lf 29371479 41635335) (.spC (.lf 29142014 41291138) (.lf 29142014 41291138)))))) (.spC (.lf 53401675 76116369) (.spC (.lf 52150074 74343267) (.spC (.lf 51742651 73732133) (.spC (.lf 51540531 73428953) (.lf 51540531 73428953)))))) (.spC (.lf 97748516 140862594) (.spC (.lf 96603026 139144359) (.spC (.lf 96036993 138389647) (.lf 96036993 138389647))))) (.spC (.lf 185167915 272633047) (.spC (.lf 184082946 271186423) (.lf 184082946 271186423)))) (.spC (.lf 355127045 545412511) (.lf 355127045 545412511))) (.spC (.lf 674434210 1123627168) (.lf 674434210 1123627168))) (.lf 1234058216 2365563118)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 16582333 23404541) (.lf 20311374 28720409)) (.spT (.lf 19795828 19795828) (.lf 20114177 28404892))) (.spC (.spT (.lf 19567727 19567727) (.lf 19918355 28131032)) (.spT (.lf 16041977 22576715) (.lf 19743972 27859770)))) (.spC (.spC (.spT (.lf 15826527 22317778) (.lf 19572903 27593287)) (.spT (.lf 15627501 22054493) (.lf 19420584 27364809))) (.spC (.spT (.lf 15505883 21850074) (.lf 19269447 27119063)) (.spT (.lf 15370131 21577911) (.lf 19100745 26875384))))) (.spC (.spC (.spC (.spT (.lf 15176339 21323203) (.lf 18951916 26653430)) (.spT (.lf 15072898 21138090) (.lf 18822740 26431986))) (.spC (.spT (.lf 14955595 20959562) (.lf 18676256 26212258)) (.spT (.lf 14766823 20655823) (.lf 18530915 26012415)))) (.spC (.spC (.spT (.lf 14652384 20499980) (.lf 18387305 25815061)) (.spT (.lf 14409745 20339108) (.lf 18261855 25617926))) (.spC (.spT (.lf 14453334 20179304) (.lf 18137517 25422180)) (.spT (.lf 14214182 19880192) (.lf 18014013 25228102)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14124872 19733653) (.lf 17900828 25047962)) (.spT (.lf 14035474 19592986) (.lf 17787532 24873659))) (.spC (.spT (.lf 13946770 19453427) (.lf 17675114 24700727)) (.spT (.lf 13851709 19317088) (.lf 17554641 24528622)))) (.spC (.spC (.spT (.lf 13634505 19057652) (.lf 17452167 24375109)) (.spT (.lf 13561416 18933067) (.lf 17358612 24222019))) (.spC (.spT (.lf 13475657 18814217) (.lf 17248841 24069723)) (.spT (.spC (.lf 13403419 18682678) (.lf 13403419 18682678)) (.lf 17156376 23910012))))) (.spC (.spC (.spC (.spT (.lf 13200248 18437607) (.lf 17066988 23771041)) (.spT (.spC (.lf 13123129 18319202) (.lf 13123129 18319202)) (.lf 16967278 23621476))) (.spC (.spT (.spC (.lf 13046459 18209796) (.lf 13059200 18146092)) (.lf 16868149 23481092)) (.spT (.spC (.spT (.lf 13324615 13324615) (.lf 13008299 18083171)) (.spT (.lf 13267334 13267334) (.lf 12957584 18019777))) (.lf 16786026 23341482)))) (.spC (.spC (.spT (.spC (.spT (.lf 13210702 13210702) (.lf 12919417 17940354)) (.spT (.lf 13154707 13154707) (.lf 12868999 17877332))) (.lf 16687596 23209973)) (.spT (.spC (.spT (.lf 13099339 13099339) (.lf 12826057 17817591)) (.spT (.lf 13044587 13044587) (.lf 12788771 17755449))) (.lf 16622537 23079856))) (.spC (.spT (.spC (.spT (.lf 12990442 12990442) (.lf 12738888 17682142)) (.spT (.lf 12936893 12936893) (.lf 12701821 17620363))) (.lf 16525580 22950780)) (.spT (.spC (.spT (.lf 12883930 12883930) (.lf 12652217 17554372)) (.spT (.lf 12831543 12831543) (.lf 12615330 17505189))) (.lf 16445046 22821926))))))) = true) ∧
    (evalC4Tree fn4_B4_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12779724 12779724) (.lf 12579171 17435196)) (.spT (.lf 12728464 12728464) (.lf 12530225 17374013))) (.lf 16366008 22713518)) (.spT (.spC (.spT (.lf 12677752 12677752) (.lf 12493515 17315043)) (.spT (.lf 12627581 12627581) (.lf 12456984 17254158))) (.lf 16286251 22585908))) (.spC (.spT (.spC (.spT (.lf 12577941 12577941) (.lf 12408525 17193329)) (.spT (.lf 12528825 12528825) (.lf 12372172 17132741))) (.lf 16207053 22474915)) (.spT (.spC (.spT (.lf 12480224 12480224) (.lf 12341984 17079832)) (.spT (.lf 12432129 12432129) (.lf 12305791 17025541))) (.lf 16135900 22356327)))) (.spC (.spC (.spT (.spC (.spT (.lf 12384534 12384534) (.lf 12264096 16970874)) (.spT (.lf 12337430 12337430) (.lf 12222055 16910815))) (.lf 16065478 22254371)) (.spT (.spC (.spT (.lf 12290810 12290810) (.lf 12198213 16863550)) (.spT (.lf 12244666 12244666) (.lf 12150842 16804336))) (.lf 16002845 22144763))) (.spC (.spT (.spC (.spT (.lf 12198992 12198992) (.lf 12115081 16744709)) (.spT (.lf 12153779 12153779) (.lf 12079726 16691676))) (.lf 15924705 22035489)) (.spT (.spC (.spT (.lf 12109021 12109021) (.lf 12044417 16639165)) (.spT (.lf 12064711 12064711) (.lf 12009199 16586338))) (.lf 15862681 21926947))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12020843 12020843) (.lf 11974297 16539062)) (.spT (.lf 11977409 11977409) (.lf 11939251 16480651))) (.lf 15785719 21818713)) (.spT (.spC (.spT (.lf 11934404 11934404) (.lf 11900862 16434731)) (.spT (.lf 11891821 11891821) (.lf 11871920 16382636))) (.lf 15724176 21726399))) (.spC (.spT (.spC (.spT (.lf 11849654 11849654) (.lf 11831401 16334578)) (.spT (.lf 11807897 11807897) (.lf 11802572 16282685))) (.lf 15662873 21634444)) (.spT (.spC (.spT (.lf 11766543 11766543) (.lf 11773788 16236891)) (.spT (.lf 11725588 11725588) (.lf 11739328 16190945))) (.lf 15601809 21527582)))) (.spC (.spC (.spT (.spC (.spT (.lf 11685025 11685025) (.lf 11704925 16136382)) (.spT (.lf 11644848 11644848) (.lf 11676335 16090637))) (.lf 15533288 21435923)) (.spT (.spC (.spT (.lf 11605053 11605053) (.lf 11644220 16046373)) (.spT (.lf 11565634 11565634) (.lf 11610205 15995351))) (.lf 15480274 21345041))) (.spC (.spT (.spC (.spT (.lf 11526585 11526585) (.lf 11581705 15953671)) (.spT (.lf 11487901 11487901) (.lf 11553470 15908496))) (.lf 15419686 21254188)) (.spT (.spC (.spT (.lf 11449577 11449577) (.lf 11519677 15863538)) (.spT (.lf 11411609 11411609) (.lf 11485928 15812914))) (.lf 15359570 21164014)))))) = true) :=
  ⟨c4_B4_bot_s0_0, c4_B4_sub_1, c4_B4_bot_s0_1, c4_B4_sub_3, c4_B4_sub_4⟩
