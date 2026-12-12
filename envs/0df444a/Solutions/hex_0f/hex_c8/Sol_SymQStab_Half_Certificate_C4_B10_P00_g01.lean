-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B10_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:44:28.15773+00:00
-- url     : https://prove2.me/submissions/550bc269-e1ab-4e64-a59c-635072700b86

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
import Definitions.hex_9e.hex_51.Def_YuHalf_Cert_Data_C4_B10_Base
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

theorem c4_B10_sub_7 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 74007984 180463856) (.lf 74007984 180463856)) (.spC (.lf 73648023 175712370) (.lf 73648023 175712370))) (.spC (.spC (.lf 73863437 172836619) (.lf 73863437 172836619)) (.spC (.lf 74297078 171029784) (.lf 74297078 171029784)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_8 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 138911142 343273959) (.lf 138911142 343273959)) (.spC (.lf 139726667 337565282) (.lf 139726667 337565282))) (.spC (.lf 141922806 333299292) (.lf 141922806 333299292))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_9 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 268402857 672009892) (.lf 268402857 672009892)) (.spC (.lf 274768142 662992405) (.lf 274768142 662992405))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_10 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 437566482 1124617986) (.lf 518597312 1355555852)) (.lf 525785790 1349394299)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_11 :
    evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 847381610 2267565518) (.lf 995090331 2702917538)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B10_sub_13_p0 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12602632 28483144) (.lf 15510931 35026818)) (.spT (.lf 12504365 28081340) (.lf 15389988 34694225))) (.spC (.spT (.lf 12431428 27820134) (.lf 15300219 34394446)) (.spT (.lf 12275384 27558742) (.lf 15181151 34081893)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_13_p1 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12120989 27182212) (.lf 15062977 33772265)) (.spT (.lf 12050244 26927621) (.lf 14975061 33479210))) (.spC (.spT (.lf 11956740 26601238) (.lf 14858862 33218074)) (.spT (.lf 11771412 26364768) (.lf 14771968 32942910)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_13_p2 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11704208 26133654) (.lf 14687634 32674241)) (.spT (.lf 11624510 25807049) (.lf 14587621 32417064))) (.spC (.spT (.lf 11545343 25596387) (.lf 14488273 32161386)) (.spT (.lf 11477826 25394720) (.lf 14403547 31921327)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_13_p3 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11410825 25082666) (.lf 14319466 31683045)) (.spT (.lf 11243891 24891526) (.lf 14249683 31459739))) (.spC (.spT (.lf 11178200 24597220) (.lf 14166432 31237734)) (.spT (.lf 11112894 24415311) (.lf 14083668 31017031)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_13_p4 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11054278 24239516) (.lf 14009382 30806413)) (.spT (.lf 10891544 23957955) (.lf 13941176 30601797))) (.spC (.spT (.lf 10838362 23786258) (.lf 13873104 30397659)) (.spT (.lf 10785595 23615820) (.lf 13805562 30195033)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_13_p5 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10722350 23358431) (.lf 13724609 30006288)) (.spT (.lf 10680548 23197073) (.lf 13671101 29819013))) (.spC (.spT (.lf 10618250 23049825) (.lf 13591360 29633140)) (.spT (.lf 10471085 22797512) (.lf 13538372 29460930)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_13_p6 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10420735 22659240) (.lf 13473274 29290617)) (.spT (.lf 10380109 22514379) (.lf 13420747 29119903))) (.spC (.spT (.lf 10329503 22376456) (.lf 13355317 28949776)) (.spT (.lf 10289232 22141949) (.lf 13303250 28793574)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_13_p7 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10145715 22012460) (.lf 13251546 28638233)) (.spT (.lf 10106160 21883302) (.lf 13199883 28483244))) (.spC (.spT (.lf 10066760 21651926) (.lf 13148421 28328858)) (.spT (.lf 10027513 21536989) (.lf 13097160 28187890)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_13 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12602632 28483144) (.lf 15510931 35026818)) (.spT (.lf 12504365 28081340) (.lf 15389988 34694225))) (.spC (.spT (.lf 12431428 27820134) (.lf 15300219 34394446)) (.spT (.lf 12275384 27558742) (.lf 15181151 34081893)))) (.spC (.spC (.spT (.lf 12120989 27182212) (.lf 15062977 33772265)) (.spT (.lf 12050244 26927621) (.lf 14975061 33479210))) (.spC (.spT (.lf 11956740 26601238) (.lf 14858862 33218074)) (.spT (.lf 11771412 26364768) (.lf 14771968 32942910))))) (.spC (.spC (.spC (.spT (.lf 11704208 26133654) (.lf 14687634 32674241)) (.spT (.lf 11624510 25807049) (.lf 14587621 32417064))) (.spC (.spT (.lf 11545343 25596387) (.lf 14488273 32161386)) (.spT (.lf 11477826 25394720) (.lf 14403547 31921327)))) (.spC (.spC (.spT (.lf 11410825 25082666) (.lf 14319466 31683045)) (.spT (.lf 11243891 24891526) (.lf 14249683 31459739))) (.spC (.spT (.lf 11178200 24597220) (.lf 14166432 31237734)) (.spT (.lf 11112894 24415311) (.lf 14083668 31017031)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11054278 24239516) (.lf 14009382 30806413)) (.spT (.lf 10891544 23957955) (.lf 13941176 30601797))) (.spC (.spT (.lf 10838362 23786258) (.lf 13873104 30397659)) (.spT (.lf 10785595 23615820) (.lf 13805562 30195033)))) (.spC (.spC (.spT (.lf 10722350 23358431) (.lf 13724609 30006288)) (.spT (.lf 10680548 23197073) (.lf 13671101 29819013))) (.spC (.spT (.lf 10618250 23049825) (.lf 13591360 29633140)) (.spT (.lf 10471085 22797512) (.lf 13538372 29460930))))) (.spC (.spC (.spC (.spT (.lf 10420735 22659240) (.lf 13473274 29290617)) (.spT (.lf 10380109 22514379) (.lf 13420747 29119903))) (.spC (.spT (.lf 10329503 22376456) (.lf 13355317 28949776)) (.spT (.lf 10289232 22141949) (.lf 13303250 28793574)))) (.spC (.spC (.spT (.lf 10145715 22012460) (.lf 13251546 28638233)) (.spT (.lf 10106160 21883302) (.lf 13199883 28483244))) (.spC (.spT (.lf 10066760 21651926) (.lf 13148421 28328858)) (.spT (.lf 10027513 21536989) (.lf 13097160 28187890))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B10_sub_13_p0 c4_B10_sub_13_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B10_sub_13_p2 c4_B10_sub_13_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B10_sub_13_p4 c4_B10_sub_13_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B10_sub_13_p6 c4_B10_sub_13_p7)))

private theorem c4_B10_sub_14_p0 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9983429 21412788) (.lf 13039581 28034450)) (.spT (.lf 9944507 21286094) (.lf 12988744 27881941))) (.spC (.spT (.lf 9905585 21083691) (.lf 12937907 27754800)) (.spT (.lf 9876622 20977097) (.lf 12900077 27628699)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_14_p1 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9838208 20864566) (.lf 12849904 27490298)) (.spT (.lf 9809413 20758593) (.lf 12812295 27364933))) (.spC (.spT (.lf 9671464 20547327) (.lf 12762344 27227617)) (.spT (.lf 9643185 20454910) (.lf 12725027 27115666)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_14_p2 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9516458 20339651) (.lf 12688611 26981345)) (.spT (.lf 9479357 20241873) (.lf 12639143 26857675))) (.spC (.spT (.lf 9451603 20064237) (.lf 12602138 26759123)) (.spT (.lf 9419392 19964345) (.lf 12559190 26636415)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_14_p3 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9387108 19876603) (.lf 12516144 26525804)) (.spT (.lf 9364235 19783014) (.lf 12485647 26416014))) (.spC (.spT (.lf 9332346 19696381) (.lf 12443128 26306793)) (.spT (.lf 9305032 19521684) (.lf 12406710 26209675)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_14 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 9983429 21412788) (.lf 13039581 28034450)) (.spT (.lf 9944507 21286094) (.lf 12988744 27881941))) (.spC (.spT (.lf 9905585 21083691) (.lf 12937907 27754800)) (.spT (.lf 9876622 20977097) (.lf 12900077 27628699)))) (.spC (.spC (.spT (.lf 9838208 20864566) (.lf 12849904 27490298)) (.spT (.lf 9809413 20758593) (.lf 12812295 27364933))) (.spC (.spT (.lf 9671464 20547327) (.lf 12762344 27227617)) (.spT (.lf 9643185 20454910) (.lf 12725027 27115666))))) (.spC (.spC (.spC (.spT (.lf 9516458 20339651) (.lf 12688611 26981345)) (.spT (.lf 9479357 20241873) (.lf 12639143 26857675))) (.spC (.spT (.lf 9451603 20064237) (.lf 12602138 26759123)) (.spT (.lf 9419392 19964345) (.lf 12559190 26636415)))) (.spC (.spC (.spT (.lf 9387108 19876603) (.lf 12516144 26525804)) (.spT (.lf 9364235 19783014) (.lf 12485647 26416014))) (.spC (.spT (.lf 9332346 19696381) (.lf 12443128 26306793)) (.spT (.lf 9305032 19521684) (.lf 12406710 26209675)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B10_sub_14_p0 c4_B10_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B10_sub_14_p2 c4_B10_sub_14_p3))

private theorem c4_B10_sub_15_p0 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 9280074 19426968) (.lf 9280074 19426968)) (.lf 12373432 26097021)) (.spT (.spC (.lf 9156528 19337845) (.lf 9156528 19284194)) (.lf 12337217 25988376))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p1 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩ ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 9038059 19161651) (.spT (.lf 7557735 15863883) (.lf 9126321 19179304))) (.lf 12307144 25892121)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p2 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7503747 15791977) (.lf 9104073 19134879)) (.spT (.lf 7489233 15750017) (.lf 9086463 19086453))) (.lf 12277141 25796112)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p3 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7517293 15708042) (.lf 9077486 19041182)) (.spT (.lf 7495483 15665039) (.lf 9051149 18988508))) (.lf 12241289 25700520)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p4 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7441932 15584977) (.lf 9029073 18935609)) (.spT (.lf 7399478 15544439) (.lf 9020316 18891822))) (.lf 12211432 25604979)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p5 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7381428 15499925) (.lf 8998313 18839143)) (.spT (.lf 7402177 15462728) (.lf 8980840 18795462))) (.lf 12181645 25509716)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p6 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7352700 15382234) (.lf 8963291 18743468)) (.spT (.lf 7331263 15339769) (.lf 8937159 18691204))) (.lf 12146026 25420669)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p7 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7327835 15303995) (.lf 8932979 18653862)) (.spT (.lf 7313578 15258340) (.lf 8915600 18619104))) (.lf 12116726 25332335)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p8 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7295749 15213465) (.lf 8893865 18566035)) (.spT (.lf 7281527 15154986) (.lf 8876528 18518358))) (.lf 12087187 25243719)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p9 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7267319 15116521) (.lf 8859208 18473330)) (.spT (.lf 7253125 15079819) (.lf 8841905 18430072))) (.lf 12063603 25155288)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p10 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7208026 15044629) (.lf 8828970 18389981)) (.spT (.lf 7193934 14999387) (.lf 8811709 18338198))) (.lf 12034179 25072902)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p11 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7183332 14938194) (.lf 8798723 18306455)) (.spT (.lf 7169275 14893130) (.lf 8781504 18254799))) (.lf 12004686 24990217)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p12 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7155286 14856626) (.lf 8764370 18211736)) (.spT (.lf 7141256 14824538) (.lf 8747185 18173069))) (.lf 11981263 24908233)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p13 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7123821 14780122) (.lf 8725829 18120478)) (.spT (.lf 7082772 14715065) (.lf 8717258 18086192))) (.lf 11952011 24826341)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_15_p14 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 7065505 14683783) (.lf 8696006 18046692)) (.spT (.lf 7055084 14645990) (.lf 8683180 18003938))) (.lf 11922874 24744758)) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_15 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 9280074 19426968) (.lf 9280074 19426968)) (.lf 12373432 26097021)) (.spT (.spC (.lf 9156528 19337845) (.lf 9156528 19284194)) (.lf 12337217 25988376))) (.spC (.spT (.spC (.lf 9038059 19161651) (.spT (.lf 7557735 15863883) (.lf 9126321 19179304))) (.lf 12307144 25892121)) (.spT (.spC (.spT (.lf 7503747 15791977) (.lf 9104073 19134879)) (.spT (.lf 7489233 15750017) (.lf 9086463 19086453))) (.lf 12277141 25796112)))) (.spC (.spC (.spT (.spC (.spT (.lf 7517293 15708042) (.lf 9077486 19041182)) (.spT (.lf 7495483 15665039) (.lf 9051149 18988508))) (.lf 12241289 25700520)) (.spT (.spC (.spT (.lf 7441932 15584977) (.lf 9029073 18935609)) (.spT (.lf 7399478 15544439) (.lf 9020316 18891822))) (.lf 12211432 25604979))) (.spC (.spT (.spC (.spT (.lf 7381428 15499925) (.lf 8998313 18839143)) (.spT (.lf 7402177 15462728) (.lf 8980840 18795462))) (.lf 12181645 25509716)) (.spT (.spC (.spT (.lf 7352700 15382234) (.lf 8963291 18743468)) (.spT (.lf 7331263 15339769) (.lf 8937159 18691204))) (.lf 12146026 25420669))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7327835 15303995) (.lf 8932979 18653862)) (.spT (.lf 7313578 15258340) (.lf 8915600 18619104))) (.lf 12116726 25332335)) (.spT (.spC (.spT (.lf 7295749 15213465) (.lf 8893865 18566035)) (.spT (.lf 7281527 15154986) (.lf 8876528 18518358))) (.lf 12087187 25243719))) (.spC (.spT (.spC (.spT (.lf 7267319 15116521) (.lf 8859208 18473330)) (.spT (.lf 7253125 15079819) (.lf 8841905 18430072))) (.lf 12063603 25155288)) (.spT (.spC (.spT (.lf 7208026 15044629) (.lf 8828970 18389981)) (.spT (.lf 7193934 14999387) (.lf 8811709 18338198))) (.lf 12034179 25072902)))) (.spC (.spC (.spT (.spC (.spT (.lf 7183332 14938194) (.lf 8798723 18306455)) (.spT (.lf 7169275 14893130) (.lf 8781504 18254799))) (.lf 12004686 24990217)) (.spT (.spC (.spT (.lf 7155286 14856626) (.lf 8764370 18211736)) (.spT (.lf 7141256 14824538) (.lf 8747185 18173069))) (.lf 11981263 24908233))) (.spC (.spT (.spC (.spT (.lf 7123821 14780122) (.lf 8725829 18120478)) (.spT (.lf 7082772 14715065) (.lf 8717258 18086192))) (.lf 11952011 24826341)) (.spT (.spC (.spT (.lf 7065505 14683783) (.lf 8696006 18046692)) (.spT (.lf 7055084 14645990) (.lf 8683180 18003938))) (.lf 11922874 24744758)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208768956449843986271366545408, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208778627856400903304764194816, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p1 c4_B10_sub_15_p2)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208797970669514737371559493632, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p3 c4_B10_sub_15_p4) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p5 c4_B10_sub_15_p6))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p7 c4_B10_sub_15_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p9 c4_B10_sub_15_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p11 c4_B10_sub_15_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B10_sub_15_p13 c4_B10_sub_15_p14))))

private theorem c4_B10_sub_16_p0 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 26838096 60309689) (.lf 26838096 60309689)) (.spC (.lf 26112742 58133627) (.lf 26112742 58133627))) (.spC (.spC (.lf 25812595 56566196) (.lf 25812595 56566196)) (.spC (.lf 25512449 55215537) (.lf 25512449 55215537)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B10_sub_16_p1 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 25274732 54162074) (.lf 25274732 54162074)) (.spC (.lf 25078041 53276967) (.lf 25078041 53276967))) (.spC (.spC (.lf 24956160 52544581) (.lf 24956160 52544581)) (.spC (.lf 24858865 51912164) (.lf 24858865 51912164)))) = true :=
  (evalC4Tree_of_params p_fn4_B10_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B10_sub_16 :
    evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 26838096 60309689) (.lf 26838096 60309689)) (.spC (.lf 26112742 58133627) (.lf 26112742 58133627))) (.spC (.spC (.lf 25812595 56566196) (.lf 25812595 56566196)) (.spC (.lf 25512449 55215537) (.lf 25512449 55215537)))) (.spC (.spC (.spC (.lf 25274732 54162074) (.lf 25274732 54162074)) (.spC (.lf 25078041 53276967) (.lf 25078041 53276967))) (.spC (.spC (.lf 24956160 52544581) (.lf 24956160 52544581)) (.spC (.lf 24858865 51912164) (.lf 24858865 51912164))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩) (by decide +kernel) c4_B10_sub_16_p0 c4_B10_sub_16_p1)

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 74007984 180463856) (.lf 74007984 180463856)) (.spC (.lf 73648023 175712370) (.lf 73648023 175712370))) (.spC (.spC (.lf 73863437 172836619) (.lf 73863437 172836619)) (.spC (.lf 74297078 171029784) (.lf 74297078 171029784)))) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 138911142 343273959) (.lf 138911142 343273959)) (.spC (.lf 139726667 337565282) (.lf 139726667 337565282))) (.spC (.lf 141922806 333299292) (.lf 141922806 333299292))) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 268402857 672009892) (.lf 268402857 672009892)) (.spC (.lf 274768142 662992405) (.lf 274768142 662992405))) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 437566482 1124617986) (.lf 518597312 1355555852)) (.lf 525785790 1349394299)) = true) ∧
    (evalC4Tree fn4_B10_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 847381610 2267565518) (.lf 995090331 2702917538)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12602632 28483144) (.lf 15510931 35026818)) (.spT (.lf 12504365 28081340) (.lf 15389988 34694225))) (.spC (.spT (.lf 12431428 27820134) (.lf 15300219 34394446)) (.spT (.lf 12275384 27558742) (.lf 15181151 34081893)))) (.spC (.spC (.spT (.lf 12120989 27182212) (.lf 15062977 33772265)) (.spT (.lf 12050244 26927621) (.lf 14975061 33479210))) (.spC (.spT (.lf 11956740 26601238) (.lf 14858862 33218074)) (.spT (.lf 11771412 26364768) (.lf 14771968 32942910))))) (.spC (.spC (.spC (.spT (.lf 11704208 26133654) (.lf 14687634 32674241)) (.spT (.lf 11624510 25807049) (.lf 14587621 32417064))) (.spC (.spT (.lf 11545343 25596387) (.lf 14488273 32161386)) (.spT (.lf 11477826 25394720) (.lf 14403547 31921327)))) (.spC (.spC (.spT (.lf 11410825 25082666) (.lf 14319466 31683045)) (.spT (.lf 11243891 24891526) (.lf 14249683 31459739))) (.spC (.spT (.lf 11178200 24597220) (.lf 14166432 31237734)) (.spT (.lf 11112894 24415311) (.lf 14083668 31017031)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11054278 24239516) (.lf 14009382 30806413)) (.spT (.lf 10891544 23957955) (.lf 13941176 30601797))) (.spC (.spT (.lf 10838362 23786258) (.lf 13873104 30397659)) (.spT (.lf 10785595 23615820) (.lf 13805562 30195033)))) (.spC (.spC (.spT (.lf 10722350 23358431) (.lf 13724609 30006288)) (.spT (.lf 10680548 23197073) (.lf 13671101 29819013))) (.spC (.spT (.lf 10618250 23049825) (.lf 13591360 29633140)) (.spT (.lf 10471085 22797512) (.lf 13538372 29460930))))) (.spC (.spC (.spC (.spT (.lf 10420735 22659240) (.lf 13473274 29290617)) (.spT (.lf 10380109 22514379) (.lf 13420747 29119903))) (.spC (.spT (.lf 10329503 22376456) (.lf 13355317 28949776)) (.spT (.lf 10289232 22141949) (.lf 13303250 28793574)))) (.spC (.spC (.spT (.lf 10145715 22012460) (.lf 13251546 28638233)) (.spT (.lf 10106160 21883302) (.lf 13199883 28483244))) (.spC (.spT (.lf 10066760 21651926) (.lf 13148421 28328858)) (.spT (.lf 10027513 21536989) (.lf 13097160 28187890))))))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 9983429 21412788) (.lf 13039581 28034450)) (.spT (.lf 9944507 21286094) (.lf 12988744 27881941))) (.spC (.spT (.lf 9905585 21083691) (.lf 12937907 27754800)) (.spT (.lf 9876622 20977097) (.lf 12900077 27628699)))) (.spC (.spC (.spT (.lf 9838208 20864566) (.lf 12849904 27490298)) (.spT (.lf 9809413 20758593) (.lf 12812295 27364933))) (.spC (.spT (.lf 9671464 20547327) (.lf 12762344 27227617)) (.spT (.lf 9643185 20454910) (.lf 12725027 27115666))))) (.spC (.spC (.spC (.spT (.lf 9516458 20339651) (.lf 12688611 26981345)) (.spT (.lf 9479357 20241873) (.lf 12639143 26857675))) (.spC (.spT (.lf 9451603 20064237) (.lf 12602138 26759123)) (.spT (.lf 9419392 19964345) (.lf 12559190 26636415)))) (.spC (.spC (.spT (.lf 9387108 19876603) (.lf 12516144 26525804)) (.spT (.lf 9364235 19783014) (.lf 12485647 26416014))) (.spC (.spT (.lf 9332346 19696381) (.lf 12443128 26306793)) (.spT (.lf 9305032 19521684) (.lf 12406710 26209675)))))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.lf 9280074 19426968) (.lf 9280074 19426968)) (.lf 12373432 26097021)) (.spT (.spC (.lf 9156528 19337845) (.lf 9156528 19284194)) (.lf 12337217 25988376))) (.spC (.spT (.spC (.lf 9038059 19161651) (.spT (.lf 7557735 15863883) (.lf 9126321 19179304))) (.lf 12307144 25892121)) (.spT (.spC (.spT (.lf 7503747 15791977) (.lf 9104073 19134879)) (.spT (.lf 7489233 15750017) (.lf 9086463 19086453))) (.lf 12277141 25796112)))) (.spC (.spC (.spT (.spC (.spT (.lf 7517293 15708042) (.lf 9077486 19041182)) (.spT (.lf 7495483 15665039) (.lf 9051149 18988508))) (.lf 12241289 25700520)) (.spT (.spC (.spT (.lf 7441932 15584977) (.lf 9029073 18935609)) (.spT (.lf 7399478 15544439) (.lf 9020316 18891822))) (.lf 12211432 25604979))) (.spC (.spT (.spC (.spT (.lf 7381428 15499925) (.lf 8998313 18839143)) (.spT (.lf 7402177 15462728) (.lf 8980840 18795462))) (.lf 12181645 25509716)) (.spT (.spC (.spT (.lf 7352700 15382234) (.lf 8963291 18743468)) (.spT (.lf 7331263 15339769) (.lf 8937159 18691204))) (.lf 12146026 25420669))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 7327835 15303995) (.lf 8932979 18653862)) (.spT (.lf 7313578 15258340) (.lf 8915600 18619104))) (.lf 12116726 25332335)) (.spT (.spC (.spT (.lf 7295749 15213465) (.lf 8893865 18566035)) (.spT (.lf 7281527 15154986) (.lf 8876528 18518358))) (.lf 12087187 25243719))) (.spC (.spT (.spC (.spT (.lf 7267319 15116521) (.lf 8859208 18473330)) (.spT (.lf 7253125 15079819) (.lf 8841905 18430072))) (.lf 12063603 25155288)) (.spT (.spC (.spT (.lf 7208026 15044629) (.lf 8828970 18389981)) (.spT (.lf 7193934 14999387) (.lf 8811709 18338198))) (.lf 12034179 25072902)))) (.spC (.spC (.spT (.spC (.spT (.lf 7183332 14938194) (.lf 8798723 18306455)) (.spT (.lf 7169275 14893130) (.lf 8781504 18254799))) (.lf 12004686 24990217)) (.spT (.spC (.spT (.lf 7155286 14856626) (.lf 8764370 18211736)) (.spT (.lf 7141256 14824538) (.lf 8747185 18173069))) (.lf 11981263 24908233))) (.spC (.spT (.spC (.spT (.lf 7123821 14780122) (.lf 8725829 18120478)) (.spT (.lf 7082772 14715065) (.lf 8717258 18086192))) (.lf 11952011 24826341)) (.spT (.spC (.spT (.lf 7065505 14683783) (.lf 8696006 18046692)) (.spT (.lf 7055084 14645990) (.lf 8683180 18003938))) (.lf 11922874 24744758)))))) = true) ∧
    (evalC4Tree fn4_B10_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 26838096 60309689) (.lf 26838096 60309689)) (.spC (.lf 26112742 58133627) (.lf 26112742 58133627))) (.spC (.spC (.lf 25812595 56566196) (.lf 25812595 56566196)) (.spC (.lf 25512449 55215537) (.lf 25512449 55215537)))) (.spC (.spC (.spC (.lf 25274732 54162074) (.lf 25274732 54162074)) (.spC (.lf 25078041 53276967) (.lf 25078041 53276967))) (.spC (.spC (.lf 24956160 52544581) (.lf 24956160 52544581)) (.spC (.lf 24858865 51912164) (.lf 24858865 51912164))))) = true) :=
  ⟨c4_B10_sub_7, c4_B10_sub_8, c4_B10_sub_9, c4_B10_sub_10, c4_B10_sub_11, c4_B10_bot_s0_2, c4_B10_sub_13, c4_B10_sub_14, c4_B10_sub_15, c4_B10_sub_16⟩
