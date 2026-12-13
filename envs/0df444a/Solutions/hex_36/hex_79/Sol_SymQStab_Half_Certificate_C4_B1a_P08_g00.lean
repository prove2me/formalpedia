-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P08_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:17:32.394003+00:00
-- url     : https://prove2.me/submissions/3c3061c9-bd6e-4171-99ef-37f25e26beb3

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_138_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 198778978 198778978) (.lf 211933219 225169141)) (.spT (.lf 199573896 199573896) (.lf 212970075 225791254))) (.spC (.lf 290995354 311320294) (.lf 290995354 311320294))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_138_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 200485931 200485931) (.lf 214219185 226676996)) (.spT (.lf 201505876 201505876) (.lf 215478064 227621155))) (.spC (.lf 294422189 313057830) (.lf 294422189 313057830))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_138_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 202625972 202625972) (.lf 216845141 228678271)) (.spT (.lf 203839669 203839669) (.lf 218547557 229955083))) (.spC (.lf 298616244 316289604) (.lf 298616244 316289604))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_138_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spT (.spC (.spT (.lf 205141438 205141438) (.lf 220101006 231312923)) (.spT (.lf 206526612 206526612) (.lf 221820545 232710049))) (.spC (.lf 303022780 320105624) (.lf 303022780 320105624))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_138 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 198778978 198778978) (.lf 211933219 225169141)) (.spT (.lf 199573896 199573896) (.lf 212970075 225791254))) (.spC (.lf 290995354 311320294) (.lf 290995354 311320294))) (.spT (.spC (.spT (.lf 200485931 200485931) (.lf 214219185 226676996)) (.spT (.lf 201505876 201505876) (.lf 215478064 227621155))) (.spC (.lf 294422189 313057830) (.lf 294422189 313057830)))) (.spC (.spT (.spC (.spT (.lf 202625972 202625972) (.lf 216845141 228678271)) (.spT (.lf 203839669 203839669) (.lf 218547557 229955083))) (.spC (.lf 298616244 316289604) (.lf 298616244 316289604))) (.spT (.spC (.spT (.lf 205141438 205141438) (.lf 220101006 231312923)) (.spT (.lf 206526612 206526612) (.lf 221820545 232710049))) (.spC (.lf 303022780 320105624) (.lf 303022780 320105624))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩) (by decide +kernel) c4_B1a_sub_138_p0 c4_B1a_sub_138_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩) (by decide +kernel) c4_B1a_sub_138_p2 c4_B1a_sub_138_p3))

private theorem c4_B1a_sub_139_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 368158727 396485873) (.lf 444329498 482971436)) (.spT (.lf 373241786 399900662) (.lf 450464224 486775905))) (.spC (.spT (.lf 519671872 568798315) (.lf 557802932 612376670)) (.lf 562195081 615670781))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_139_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spT (.spC (.spT (.lf 379094134 404227290) (.lf 418310769 448346004)) (.spT (.lf 385075896 408481560) (.lf 424911333 453296427))) (.spC (.spT (.lf 535107670 580258694) (.lf 574371336 624009635)) (.lf 578893945 629097570))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_139 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 368158727 396485873) (.lf 444329498 482971436)) (.spT (.lf 373241786 399900662) (.lf 450464224 486775905))) (.spC (.spT (.lf 519671872 568798315) (.lf 557802932 612376670)) (.lf 562195081 615670781))) (.spT (.spC (.spT (.lf 379094134 404227290) (.lf 418310769 448346004)) (.spT (.lf 385075896 408481560) (.lf 424911333 453296427))) (.spC (.spT (.lf 535107670 580258694) (.lf 574371336 624009635)) (.lf 578893945 629097570)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩) (by decide +kernel) c4_B1a_sub_139_p0 c4_B1a_sub_139_p1)

private theorem c4_B1a_sub_140_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩
      (.spC (.spT (.spC (.lf 710045156 789388520) (.lf 710045156 789388520)) (.lf 855420780 963839269)) (.spT (.spC (.lf 733290682 805213452) (.lf 733290682 805213452)) (.lf 883425627 982214651))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_140_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 996092886 1139405177) (.lf 1064717239 1226745264)) (.spT (.lf 1028561988 1159667648) (.lf 1101723300 1247891584))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_140 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 710045156 789388520) (.lf 710045156 789388520)) (.lf 855420780 963839269)) (.spT (.spC (.lf 733290682 805213452) (.lf 733290682 805213452)) (.lf 883425627 982214651))) (.spC (.spT (.lf 996092886 1139405177) (.lf 1064717239 1226745264)) (.spT (.lf 1028561988 1159667648) (.lf 1101723300 1247891584)))) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423237376977045204571061613494272, 0, true⟩) (by decide +kernel) c4_B1a_sub_140_p0 c4_B1a_sub_140_p1)

theorem c4_B1a_sub_141 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1330176801 1575904132) (.lf 1353977181 1589126566)) (.spC (.lf 1608571181 1930513974) (.lf 1608571181 1930513974))) (.spT (.spC (.lf 1835009925 2266088855) (.lf 1835009925 2266088855)) (.spC (.lf 2055820248 2597304339) (.lf 2055820248 2597304339)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_bot_s1_3 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B1a_sub_143_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 16630734 17139497) (.lf 16630734 17139497)) (.lf 22331970 22331970)) (.spT (.lf 16884482 16884482) (.lf 22311483 22311483))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27753156 27753156) (.lf 29894810 30890968)) (.spT (.lf 27738484 27738484) (.lf 29880234 30876392))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩ ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16858446 16858446) (.lf 22291289 22291289)) (.spT (.lf 16832673 16832673) (.lf 22271385 22271385))) (.spC (.spT (.lf 27724132 27724132) (.lf 29884476 30868454)) (.spT (.lf 27710098 27710098) (.lf 29869891 30853869)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩ ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16807161 16807161) (.lf 22251769 22251769)) (.spT (.lf 16781907 16781907) (.lf 22232437 22232437))) (.spC (.spT (.lf 27696377 27696377) (.lf 29869877 30841699)) (.spT (.lf 27682968 27682968) (.lf 29855306 30827128)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩ ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16449014 16981843) (.lf 22213388 22213388)) (.spT (.lf 16432958 16956519) (.lf 22194617 22194617))) (.spC (.spT (.lf 27669867 27669867) (.lf 29844873 30816415)) (.spT (.lf 27657073 27657073) (.lf 29844873 30801842)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩ ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16416879 16938020) (.lf 22176124 22176124)) (.spT (.lf 16392819 16914069) (.lf 22157905 22157905))) (.spC (.spT (.lf 27644581 27644581) (.lf 29830229 30789579)) (.spT (.lf 27632391 27632391) (.lf 29830229 30775021)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 16384838 16894359) (.lf 22139957 22139957)) (.spT (.spC (.lf 16360801 16870432) (.lf 16360801 16870432)) (.lf 22122280 22122280))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩ ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27620498 27620498) (.lf 29815670 30762901)) (.spT (.lf 27608901 27608901) (.lf 29815670 30748357))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p8 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 16344836 16854724) (.lf 16328874 16822801)) (.lf 22104869 22104869)) (.spT (.spC (.lf 16312901 16805534) (.lf 16304924 16789580)) (.lf 22087722 22087722))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p9 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩ ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27597597 27597597) (.lf 29815635 30748166)) (.spT (.lf 27586583 27586583) (.lf 29801105 30733636))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_143_p10 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16252590 16750719) (.lf 22070838 22070838)) (.spT (.lf 16228829 16727067) (.lf 22054214 22054214))) (.spC (.spT (.lf 27575858 27575858) (.lf 29794628 30715024)) (.spT (.lf 27565418 27565418) (.lf 29794628 30700462)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_143 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 16630734 17139497) (.lf 16630734 17139497)) (.lf 22331970 22331970)) (.spT (.lf 16884482 16884482) (.lf 22311483 22311483))) (.spC (.spT (.lf 27753156 27753156) (.lf 29894810 30890968)) (.spT (.lf 27738484 27738484) (.lf 29880234 30876392)))) (.spT (.spC (.spT (.lf 16858446 16858446) (.lf 22291289 22291289)) (.spT (.lf 16832673 16832673) (.lf 22271385 22271385))) (.spC (.spT (.lf 27724132 27724132) (.lf 29884476 30868454)) (.spT (.lf 27710098 27710098) (.lf 29869891 30853869))))) (.spC (.spT (.spC (.spT (.lf 16807161 16807161) (.lf 22251769 22251769)) (.spT (.lf 16781907 16781907) (.lf 22232437 22232437))) (.spC (.spT (.lf 27696377 27696377) (.lf 29869877 30841699)) (.spT (.lf 27682968 27682968) (.lf 29855306 30827128)))) (.spT (.spC (.spT (.lf 16449014 16981843) (.lf 22213388 22213388)) (.spT (.lf 16432958 16956519) (.lf 22194617 22194617))) (.spC (.spT (.lf 27669867 27669867) (.lf 29844873 30816415)) (.spT (.lf 27657073 27657073) (.lf 29844873 30801842)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16416879 16938020) (.lf 22176124 22176124)) (.spT (.lf 16392819 16914069) (.lf 22157905 22157905))) (.spC (.spT (.lf 27644581 27644581) (.lf 29830229 30789579)) (.spT (.lf 27632391 27632391) (.lf 29830229 30775021)))) (.spT (.spC (.spT (.lf 16384838 16894359) (.lf 22139957 22139957)) (.spT (.spC (.lf 16360801 16870432) (.lf 16360801 16870432)) (.lf 22122280 22122280))) (.spC (.spT (.lf 27620498 27620498) (.lf 29815670 30762901)) (.spT (.lf 27608901 27608901) (.lf 29815670 30748357))))) (.spC (.spT (.spC (.spT (.spC (.lf 16344836 16854724) (.lf 16328874 16822801)) (.lf 22104869 22104869)) (.spT (.spC (.lf 16312901 16805534) (.lf 16304924 16789580)) (.lf 22087722 22087722))) (.spC (.spT (.lf 27597597 27597597) (.lf 29815635 30748166)) (.spT (.lf 27586583 27586583) (.lf 29801105 30733636)))) (.spT (.spC (.spT (.lf 16252590 16750719) (.lf 22070838 22070838)) (.spT (.lf 16228829 16727067) (.lf 22054214 22054214))) (.spC (.spT (.lf 27575858 27575858) (.lf 29794628 30715024)) (.spT (.lf 27565418 27565418) (.lf 29794628 30700462))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228092426750564218999870062592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227782941740742873931145281536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227628199235832201396782891008, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_143_p0 c4_B1a_sub_143_p1) c4_B1a_sub_143_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227937684245653546465507672064, 0, true⟩) (by decide +kernel) c4_B1a_sub_143_p3 c4_B1a_sub_143_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228401911760385564068594843648, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228247169255474891534232453120, 0, true⟩) (by decide +kernel) c4_B1a_sub_143_p5 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_143_p6 c4_B1a_sub_143_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228556654265296236602957234176, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_143_p8 c4_B1a_sub_143_p9) c4_B1a_sub_143_p10)))

private theorem c4_B1a_sub_144_p0 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 16213161 16708941) (.lf 16213161 16708941)) (.lf 22037847 22037847)) (.spT (.spC (.lf 16197336 16693187) (.spT (.lf 15111230 15111230) (.lf 16221063 16701096))) (.lf 22021736 22021736))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p1 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27555262 27555262) (.lf 29794960 30703242)) (.spT (.lf 27545387 27545387) (.lf 29780412 30688693))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p2 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.lf 16181534 16668375) (.spT (.lf 15087600 15087600) (.lf 16197336 16676277))) (.lf 22005878 22005878)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p3 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15075867 15075867) (.lf 16189423 16659163)) (.spT (.lf 15064188 15064188) (.lf 16173629 16651266))) (.lf 21990271 21990271)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p4 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩ ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27535791 27535791) (.lf 29780426 30688536)) (.spT (.lf 27526472 27526472) (.lf 29780426 30674002))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p5 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15052564 15052564) (.lf 16171003 16641430)) (.spT (.lf 15040993 15040993) (.lf 16155227 16625654))) (.lf 21974913 21974913)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p6 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15029476 15029476) (.lf 16147392 16617899)) (.spT (.lf 15018012 15018012) (.lf 16139511 16602137))) (.lf 21959802 21959802)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p7 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩ ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27517427 27517427) (.lf 29773586 30676560)) (.spT (.lf 27508654 27508654) (.lf 29773586 30676560))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p8 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15006602 15006602) (.lf 16128541 16590429)) (.spT (.lf 14995244 14995244) (.lf 16120701 16582588))) (.lf 21944936 21944936)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p9 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14983939 14983939) (.lf 16105004 16566968)) (.spT (.lf 14972687 14972687) (.lf 16105004 16566968))) (.lf 21930312 21930312)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_144_p10 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27500151 27500151) (.lf 29759055 30650071)) (.spT (.lf 27491916 27491916) (.lf 29759055 30650071))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_144 :
    evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 16213161 16708941) (.lf 16213161 16708941)) (.lf 22037847 22037847)) (.spT (.spC (.lf 16197336 16693187) (.spT (.lf 15111230 15111230) (.lf 16221063 16701096))) (.lf 22021736 22021736))) (.spC (.spT (.lf 27555262 27555262) (.lf 29794960 30703242)) (.spT (.lf 27545387 27545387) (.lf 29780412 30688693)))) (.spT (.spC (.spT (.spC (.lf 16181534 16668375) (.spT (.lf 15087600 15087600) (.lf 16197336 16676277))) (.lf 22005878 22005878)) (.spT (.spC (.spT (.lf 15075867 15075867) (.lf 16189423 16659163)) (.spT (.lf 15064188 15064188) (.lf 16173629 16651266))) (.lf 21990271 21990271))) (.spC (.spT (.lf 27535791 27535791) (.lf 29780426 30688536)) (.spT (.lf 27526472 27526472) (.lf 29780426 30674002))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15052564 15052564) (.lf 16171003 16641430)) (.spT (.lf 15040993 15040993) (.lf 16155227 16625654))) (.lf 21974913 21974913)) (.spT (.spC (.spT (.lf 15029476 15029476) (.lf 16147392 16617899)) (.spT (.lf 15018012 15018012) (.lf 16139511 16602137))) (.lf 21959802 21959802))) (.spC (.spT (.lf 27517427 27517427) (.lf 29773586 30676560)) (.spT (.lf 27508654 27508654) (.lf 29773586 30676560)))) (.spT (.spC (.spT (.spC (.spT (.lf 15006602 15006602) (.lf 16128541 16590429)) (.spT (.lf 14995244 14995244) (.lf 16120701 16582588))) (.lf 21944936 21944936)) (.spT (.spC (.spT (.lf 14983939 14983939) (.lf 16105004 16566968)) (.spT (.lf 14972687 14972687) (.lf 16105004 16566968))) (.lf 21930312 21930312))) (.spC (.spT (.lf 27500151 27500151) (.lf 29759055 30650071)) (.spT (.lf 27491916 27491916) (.lf 29759055 30650071)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229020881780028254206044405760, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228866139275117581671682015232, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B1a_sub_144_p0 c4_B1a_sub_144_p1) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423228943510527572917938863210496, 0, true⟩) (by decide +kernel) c4_B1a_sub_144_p2 c4_B1a_sub_144_p3) c4_B1a_sub_144_p4)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229175624284938926740406796288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229098253032483590473225601024, 0, true⟩) (by decide +kernel) c4_B1a_sub_144_p5 c4_B1a_sub_144_p6) c4_B1a_sub_144_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423229252995537394263007587991552, 0, true⟩) (by decide +kernel) c4_B1a_sub_144_p8 c4_B1a_sub_144_p9) c4_B1a_sub_144_p10)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.lf 198778978 198778978) (.lf 211933219 225169141)) (.spT (.lf 199573896 199573896) (.lf 212970075 225791254))) (.spC (.lf 290995354 311320294) (.lf 290995354 311320294))) (.spT (.spC (.spT (.lf 200485931 200485931) (.lf 214219185 226676996)) (.spT (.lf 201505876 201505876) (.lf 215478064 227621155))) (.spC (.lf 294422189 313057830) (.lf 294422189 313057830)))) (.spC (.spT (.spC (.spT (.lf 202625972 202625972) (.lf 216845141 228678271)) (.spT (.lf 203839669 203839669) (.lf 218547557 229955083))) (.spC (.lf 298616244 316289604) (.lf 298616244 316289604))) (.spT (.spC (.spT (.lf 205141438 205141438) (.lf 220101006 231312923)) (.spT (.lf 206526612 206526612) (.lf 221820545 232710049))) (.spC (.lf 303022780 320105624) (.lf 303022780 320105624))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 368158727 396485873) (.lf 444329498 482971436)) (.spT (.lf 373241786 399900662) (.lf 450464224 486775905))) (.spC (.spT (.lf 519671872 568798315) (.lf 557802932 612376670)) (.lf 562195081 615670781))) (.spT (.spC (.spT (.lf 379094134 404227290) (.lf 418310769 448346004)) (.spT (.lf 385075896 408481560) (.lf 424911333 453296427))) (.spC (.spT (.lf 535107670 580258694) (.lf 574371336 624009635)) (.lf 578893945 629097570)))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spT (.spC (.spT (.spC (.lf 710045156 789388520) (.lf 710045156 789388520)) (.lf 855420780 963839269)) (.spT (.spC (.lf 733290682 805213452) (.lf 733290682 805213452)) (.lf 883425627 982214651))) (.spC (.spT (.lf 996092886 1139405177) (.lf 1064717239 1226745264)) (.spT (.lf 1028561988 1159667648) (.lf 1101723300 1247891584)))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spC (.lf 1330176801 1575904132) (.lf 1353977181 1589126566)) (.spC (.lf 1608571181 1930513974) (.lf 1608571181 1930513974))) (.spT (.spC (.lf 1835009925 2266088855) (.lf 1835009925 2266088855)) (.spC (.lf 2055820248 2597304339) (.lf 2055820248 2597304339)))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 4)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 4)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.spC (.lf 16630734 17139497) (.lf 16630734 17139497)) (.lf 22331970 22331970)) (.spT (.lf 16884482 16884482) (.lf 22311483 22311483))) (.spC (.spT (.lf 27753156 27753156) (.lf 29894810 30890968)) (.spT (.lf 27738484 27738484) (.lf 29880234 30876392)))) (.spT (.spC (.spT (.lf 16858446 16858446) (.lf 22291289 22291289)) (.spT (.lf 16832673 16832673) (.lf 22271385 22271385))) (.spC (.spT (.lf 27724132 27724132) (.lf 29884476 30868454)) (.spT (.lf 27710098 27710098) (.lf 29869891 30853869))))) (.spC (.spT (.spC (.spT (.lf 16807161 16807161) (.lf 22251769 22251769)) (.spT (.lf 16781907 16781907) (.lf 22232437 22232437))) (.spC (.spT (.lf 27696377 27696377) (.lf 29869877 30841699)) (.spT (.lf 27682968 27682968) (.lf 29855306 30827128)))) (.spT (.spC (.spT (.lf 16449014 16981843) (.lf 22213388 22213388)) (.spT (.lf 16432958 16956519) (.lf 22194617 22194617))) (.spC (.spT (.lf 27669867 27669867) (.lf 29844873 30816415)) (.spT (.lf 27657073 27657073) (.lf 29844873 30801842)))))) (.spC (.spC (.spT (.spC (.spT (.lf 16416879 16938020) (.lf 22176124 22176124)) (.spT (.lf 16392819 16914069) (.lf 22157905 22157905))) (.spC (.spT (.lf 27644581 27644581) (.lf 29830229 30789579)) (.spT (.lf 27632391 27632391) (.lf 29830229 30775021)))) (.spT (.spC (.spT (.lf 16384838 16894359) (.lf 22139957 22139957)) (.spT (.spC (.lf 16360801 16870432) (.lf 16360801 16870432)) (.lf 22122280 22122280))) (.spC (.spT (.lf 27620498 27620498) (.lf 29815670 30762901)) (.spT (.lf 27608901 27608901) (.lf 29815670 30748357))))) (.spC (.spT (.spC (.spT (.spC (.lf 16344836 16854724) (.lf 16328874 16822801)) (.lf 22104869 22104869)) (.spT (.spC (.lf 16312901 16805534) (.lf 16304924 16789580)) (.lf 22087722 22087722))) (.spC (.spT (.lf 27597597 27597597) (.lf 29815635 30748166)) (.spT (.lf 27586583 27586583) (.lf 29801105 30733636)))) (.spT (.spC (.spT (.lf 16252590 16750719) (.lf 22070838 22070838)) (.spT (.lf 16228829 16727067) (.lf 22054214 22054214))) (.spC (.spT (.lf 27575858 27575858) (.lf 29794628 30715024)) (.spT (.lf 27565418 27565418) (.lf 29794628 30700462))))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_3 ⟨6277101735386680763835789423228711396770206909137319624704, 0, true⟩ ⟨6277101735386680763835789423229330366789849599274769186816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.lf 16213161 16708941) (.lf 16213161 16708941)) (.lf 22037847 22037847)) (.spT (.spC (.lf 16197336 16693187) (.spT (.lf 15111230 15111230) (.lf 16221063 16701096))) (.lf 22021736 22021736))) (.spC (.spT (.lf 27555262 27555262) (.lf 29794960 30703242)) (.spT (.lf 27545387 27545387) (.lf 29780412 30688693)))) (.spT (.spC (.spT (.spC (.lf 16181534 16668375) (.spT (.lf 15087600 15087600) (.lf 16197336 16676277))) (.lf 22005878 22005878)) (.spT (.spC (.spT (.lf 15075867 15075867) (.lf 16189423 16659163)) (.spT (.lf 15064188 15064188) (.lf 16173629 16651266))) (.lf 21990271 21990271))) (.spC (.spT (.lf 27535791 27535791) (.lf 29780426 30688536)) (.spT (.lf 27526472 27526472) (.lf 29780426 30674002))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15052564 15052564) (.lf 16171003 16641430)) (.spT (.lf 15040993 15040993) (.lf 16155227 16625654))) (.lf 21974913 21974913)) (.spT (.spC (.spT (.lf 15029476 15029476) (.lf 16147392 16617899)) (.spT (.lf 15018012 15018012) (.lf 16139511 16602137))) (.lf 21959802 21959802))) (.spC (.spT (.lf 27517427 27517427) (.lf 29773586 30676560)) (.spT (.lf 27508654 27508654) (.lf 29773586 30676560)))) (.spT (.spC (.spT (.spC (.spT (.lf 15006602 15006602) (.lf 16128541 16590429)) (.spT (.lf 14995244 14995244) (.lf 16120701 16582588))) (.lf 21944936 21944936)) (.spT (.spC (.spT (.lf 14983939 14983939) (.lf 16105004 16566968)) (.spT (.lf 14972687 14972687) (.lf 16105004 16566968))) (.lf 21930312 21930312))) (.spC (.spT (.lf 27500151 27500151) (.lf 29759055 30650071)) (.spT (.lf 27491916 27491916) (.lf 29759055 30650071)))))) = true) :=
  ⟨c4_B1a_sub_138, c4_B1a_sub_139, c4_B1a_sub_140, c4_B1a_sub_141, c4_B1a_bot_s1_3, c4_B1a_sub_143, c4_B1a_sub_144⟩
