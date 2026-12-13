-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:18:57.449733+00:00
-- url     : https://prove2.me/submissions/ab625d64-5a90-4ea6-a920-2d6cfad8c28d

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
import Definitions.hex_b9.hex_4d.Def_YuHalf_Cert_Data_C4_B12_Base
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

private theorem c4_B12_sub_6_p0 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 39177629 104957683) (.lf 39177629 104957683)) (.spC (.lf 38646149 102072508) (.lf 38646149 102072508))) (.spC (.spC (.lf 38272384 99904377) (.lf 38272384 99904377)) (.lf 38123464 98936399))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_6_p1 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 37756909 96068882) (.lf 37756909 96068882)) (.spC (.lf 37683309 94081676) (.lf 37683309 94081676))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_6 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 39177629 104957683) (.lf 39177629 104957683)) (.spC (.lf 38646149 102072508) (.lf 38646149 102072508))) (.spC (.spC (.lf 38272384 99904377) (.lf 38272384 99904377)) (.lf 38123464 98936399))) (.spC (.spC (.lf 37756909 96068882) (.lf 37756909 96068882)) (.spC (.lf 37683309 94081676) (.lf 37683309 94081676)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B12_sub_6_p0 c4_B12_sub_6_p1)

theorem c4_B12_sub_7 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 69723795 186627416) (.lf 69723795 186627416)) (.spC (.lf 69519924 181530647) (.lf 69519924 181530647))) (.spC (.spC (.lf 69722202 178410602) (.lf 69722202 178410602)) (.spC (.lf 70269043 176428304) (.lf 70269043 176428304)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_8 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 131002793 355025190) (.lf 131002793 355025190)) (.spC (.lf 131965577 348799187) (.lf 131965577 348799187))) (.spC (.lf 134039731 343603692) (.lf 134039731 343603692))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_9 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 253786351 694480271) (.lf 253786351 694480271)) (.spC (.lf 260306554 683947636) (.lf 260306554 683947636))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_10 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 413481935 1163310282) (.lf 490052664 1396851005)) (.lf 497337887 1389565782)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_11 :
    evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 804171725 2323722117) (.lf 944348447 2766385452)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_13_p0 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11923860 29369928) (.lf 14675520 36134425)) (.spT (.lf 11831067 29079951) (.lf 14561313 35791806))) (.spC (.spT (.lf 11682846 28680088) (.lf 14448351 35452753)) (.spT (.lf 11547162 28290567) (.lf 14349871 35129177)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_13_p1 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11457680 28037554) (.lf 14238671 34823170)) (.spT (.lf 11280216 27661850) (.lf 14155566 34518452))) (.spC (.spT (.lf 11213992 27411937) (.lf 14072461 34228285)) (.spT (.lf 11126724 27191199) (.lf 13962947 33954501)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_13_p2 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11062441 26949963) (.lf 13882279 33674193)) (.spT (.lf 10997875 26719127) (.lf 13801254 33404109))) (.spC (.spT (.lf 10933308 26287231) (.lf 13720229 33147346)) (.spT (.lf 10869370 26073271) (.lf 13639994 32893268)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_13_p3 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10806574 25862193) (.lf 13561190 32642789)) (.spT (.lf 10743500 25664316) (.lf 13482040 32405336))) (.spC (.spT (.lf 10680835 25467796) (.lf 13403401 32169497)) (.spT (.lf 10415274 25073333) (.lf 13331550 31947413)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_13_p4 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10363490 24890256) (.lf 13265267 31730160)) (.spT (.lf 10313034 24703976) (.lf 13200684 31510579))) (.spC (.spT (.lf 10252880 24538493) (.lf 13123687 31305394)) (.spT (.lf 10202915 24366813) (.lf 13059731 31100736)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_13_p5 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10153139 24196306) (.lf 12996018 30897378)) (.spT (.lf 10103660 23937926) (.lf 12932685 30707378))) (.spC (.spT (.lf 9963721 23674913) (.lf 12882387 30518681)) (.spT (.lf 9915212 23520077) (.lf 12819669 30330526)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_13_p6 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9867652 23369083) (.lf 12758176 30146864)) (.spT (.lf 9829144 23121991) (.lf 12708388 29972606))) (.spC (.spT (.lf 9692018 22876662) (.lf 12658963 29799533)) (.spT (.lf 9644832 22737801) (.lf 12597332 29626966)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_13_p7 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9607228 22605082) (.lf 12548216 29467388)) (.spT (.lf 9569773 22472843) (.lf 12499295 29308395))) (.spC (.spT (.lf 9532464 22341166) (.lf 12450565 29150068)) (.spT (.lf 9495300 22222091) (.lf 12402025 29004448)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_13 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 11923860 29369928) (.lf 14675520 36134425)) (.spT (.lf 11831067 29079951) (.lf 14561313 35791806))) (.spC (.spT (.lf 11682846 28680088) (.lf 14448351 35452753)) (.spT (.lf 11547162 28290567) (.lf 14349871 35129177)))) (.spC (.spC (.spT (.lf 11457680 28037554) (.lf 14238671 34823170)) (.spT (.lf 11280216 27661850) (.lf 14155566 34518452))) (.spC (.spT (.lf 11213992 27411937) (.lf 14072461 34228285)) (.spT (.lf 11126724 27191199) (.lf 13962947 33954501))))) (.spC (.spC (.spC (.spT (.lf 11062441 26949963) (.lf 13882279 33674193)) (.spT (.lf 10997875 26719127) (.lf 13801254 33404109))) (.spC (.spT (.lf 10933308 26287231) (.lf 13720229 33147346)) (.spT (.lf 10869370 26073271) (.lf 13639994 32893268)))) (.spC (.spC (.spT (.lf 10806574 25862193) (.lf 13561190 32642789)) (.spT (.lf 10743500 25664316) (.lf 13482040 32405336))) (.spC (.spT (.lf 10680835 25467796) (.lf 13403401 32169497)) (.spT (.lf 10415274 25073333) (.lf 13331550 31947413)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10363490 24890256) (.lf 13265267 31730160)) (.spT (.lf 10313034 24703976) (.lf 13200684 31510579))) (.spC (.spT (.lf 10252880 24538493) (.lf 13123687 31305394)) (.spT (.lf 10202915 24366813) (.lf 13059731 31100736)))) (.spC (.spC (.spT (.lf 10153139 24196306) (.lf 12996018 30897378)) (.spT (.lf 10103660 23937926) (.lf 12932685 30707378))) (.spC (.spT (.lf 9963721 23674913) (.lf 12882387 30518681)) (.spT (.lf 9915212 23520077) (.lf 12819669 30330526))))) (.spC (.spC (.spC (.spT (.lf 9867652 23369083) (.lf 12758176 30146864)) (.spT (.lf 9829144 23121991) (.lf 12708388 29972606))) (.spC (.spT (.lf 9692018 22876662) (.lf 12658963 29799533)) (.spT (.lf 9644832 22737801) (.lf 12597332 29626966)))) (.spC (.spC (.spT (.lf 9607228 22605082) (.lf 12548216 29467388)) (.spT (.lf 9569773 22472843) (.lf 12499295 29308395))) (.spC (.spT (.lf 9532464 22341166) (.lf 12450565 29150068)) (.spT (.lf 9495300 22222091) (.lf 12402025 29004448))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B12_sub_13_p0 c4_B12_sub_13_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B12_sub_13_p2 c4_B12_sub_13_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B12_sub_13_p4 c4_B12_sub_13_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B12_sub_13_p6 c4_B12_sub_13_p7)))

private theorem c4_B12_sub_14_p0 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9456844 21992916) (.lf 12351796 28844303)) (.spT (.lf 9429192 21868484) (.lf 12315680 28699837))) (.spC (.spT (.lf 9296643 21751386) (.lf 12267735 28556145)) (.spT (.lf 9260364 21538851) (.lf 12219861 28412523)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p1 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9233117 21427649) (.lf 12183908 28281097)) (.spT (.lf 9197121 21311866) (.lf 12136407 28138595))) (.spC (.spT (.lf 9170281 21201855) (.lf 12100989 28008662)) (.spT (.lf 9134495 21098554) (.lf 12053766 27878797)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p2 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9014267 20895596) (.lf 12019023 27750195)) (.spT (.lf 8987910 20798494) (.lf 11983880 27633051))) (.spC (.spT (.lf 8961655 20701884) (.lf 11948873 27516476)) (.spT (.lf 8926716 20507358) (.lf 11902289 27388369)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p3 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8909213 20404365) (.lf 11878950 27271884)) (.spT (.lf 8874479 20326938) (.lf 11832639 27167682))) (.spC (.spT (.lf 8848479 20219780) (.lf 11797973 27040483)) (.spT (.lf 8822582 20136151) (.lf 11763442 26936891)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p4 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 8806601 20050794) (.lf 11742135 26839216)) (.spT (.lf 8780851 19956198) (.lf 11707801 26724770))) (.spC (.spT (.lf 8572703 19690715) (.lf 11673467 26621836)) (.spT (.lf 8547636 19597205) (.lf 11639334 26508059)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p5 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩ ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 8530778 19507899) (.lf 11616378 26405124)) (.spT (.spC (.lf 8505834 19437490) (.lf 8505834 19437490)) (.lf 11582412 26314548))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p6 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩ ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 8480971 19356036) (.spT (.lf 6984223 15855772) (.lf 8514100 19314625))) (.lf 11548556 26212991)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p7 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩ ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6977376 15807286) (.lf 8505753 19262748)) (.spT (.lf 6957033 15767764) (.lf 8480955 19213152))) (.lf 11526023 26122856)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p8 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩ ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6950487 15724773) (.lf 8472974 19166919)) (.spT (.lf 6936951 15690225) (.lf 8456474 19125668))) (.lf 11503964 26022149)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p9 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩ ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6919109 15650536) (.lf 8434723 19077142)) (.spT (.lf 6919109 15600129) (.lf 8434723 19026735))) (.lf 11470327 25938055)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p10 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩ ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6902216 15563716) (.lf 8414130 18981956)) (.spT (.lf 6874717 15527051) (.lf 8380608 18931673))) (.lf 11442323 25842881)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p11 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩ ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6875032 15424671) (.lf 8380992 18894925)) (.spT (.lf 6861310 15381412) (.lf 8364263 18844739))) (.lf 11420008 25759197)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p12 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩ ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6784237 15346888) (.lf 8349830 18804239)) (.spT (.lf 6767642 15306325) (.lf 8329405 18755219))) (.lf 11392232 25664680)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p13 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩ ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6757749 15263356) (.lf 8317230 18707208)) (.spT (.lf 6744499 15229337) (.lf 8300921 18666438))) (.lf 11370003 25586879)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p14 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩ ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6728032 15188511) (.lf 8280655 18617220)) (.spT (.lf 6714814 15098145) (.lf 8264387 18584683))) (.lf 11342245 25498094)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_14_p15 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 6707613 15057980) (.lf 8255524 18540779)) (.spT (.lf 6701157 15013658) (.lf 8247578 18493105))) (.lf 11320124 25415143)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_14 :
    evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9456844 21992916) (.lf 12351796 28844303)) (.spT (.lf 9429192 21868484) (.lf 12315680 28699837))) (.spC (.spT (.lf 9296643 21751386) (.lf 12267735 28556145)) (.spT (.lf 9260364 21538851) (.lf 12219861 28412523)))) (.spC (.spC (.spT (.lf 9233117 21427649) (.lf 12183908 28281097)) (.spT (.lf 9197121 21311866) (.lf 12136407 28138595))) (.spC (.spT (.lf 9170281 21201855) (.lf 12100989 28008662)) (.spT (.lf 9134495 21098554) (.lf 12053766 27878797))))) (.spC (.spC (.spC (.spT (.lf 9014267 20895596) (.lf 12019023 27750195)) (.spT (.lf 8987910 20798494) (.lf 11983880 27633051))) (.spC (.spT (.lf 8961655 20701884) (.lf 11948873 27516476)) (.spT (.lf 8926716 20507358) (.lf 11902289 27388369)))) (.spC (.spC (.spT (.lf 8909213 20404365) (.lf 11878950 27271884)) (.spT (.lf 8874479 20326938) (.lf 11832639 27167682))) (.spC (.spT (.lf 8848479 20219780) (.lf 11797973 27040483)) (.spT (.lf 8822582 20136151) (.lf 11763442 26936891)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8806601 20050794) (.lf 11742135 26839216)) (.spT (.lf 8780851 19956198) (.lf 11707801 26724770))) (.spC (.spT (.lf 8572703 19690715) (.lf 11673467 26621836)) (.spT (.lf 8547636 19597205) (.lf 11639334 26508059)))) (.spC (.spC (.spT (.lf 8530778 19507899) (.lf 11616378 26405124)) (.spT (.spC (.lf 8505834 19437490) (.lf 8505834 19437490)) (.lf 11582412 26314548))) (.spC (.spT (.spC (.lf 8480971 19356036) (.spT (.lf 6984223 15855772) (.lf 8514100 19314625))) (.lf 11548556 26212991)) (.spT (.spC (.spT (.lf 6977376 15807286) (.lf 8505753 19262748)) (.spT (.lf 6957033 15767764) (.lf 8480955 19213152))) (.lf 11526023 26122856))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 6950487 15724773) (.lf 8472974 19166919)) (.spT (.lf 6936951 15690225) (.lf 8456474 19125668))) (.lf 11503964 26022149)) (.spT (.spC (.spT (.lf 6919109 15650536) (.lf 8434723 19077142)) (.spT (.lf 6919109 15600129) (.lf 8434723 19026735))) (.lf 11470327 25938055))) (.spC (.spT (.spC (.spT (.lf 6902216 15563716) (.lf 8414130 18981956)) (.spT (.lf 6874717 15527051) (.lf 8380608 18931673))) (.lf 11442323 25842881)) (.spT (.spC (.spT (.lf 6875032 15424671) (.lf 8380992 18894925)) (.spT (.lf 6861310 15381412) (.lf 8364263 18844739))) (.lf 11420008 25759197)))) (.spC (.spC (.spT (.spC (.spT (.lf 6784237 15346888) (.lf 8349830 18804239)) (.spT (.lf 6767642 15306325) (.lf 8329405 18755219))) (.lf 11392232 25664680)) (.spT (.spC (.spT (.lf 6757749 15263356) (.lf 8317230 18707208)) (.spT (.lf 6744499 15229337) (.lf 8300921 18666438))) (.lf 11370003 25586879))) (.spC (.spT (.spC (.spT (.lf 6728032 15188511) (.lf 8280655 18617220)) (.spT (.lf 6714814 15098145) (.lf 8264387 18584683))) (.lf 11342245 25498094)) (.spT (.spC (.spT (.lf 6707613 15057980) (.lf 8255524 18540779)) (.spT (.lf 6701157 15013658) (.lf 8247578 18493105))) (.lf 11320124 25415143))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p0 c4_B12_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p2 c4_B12_sub_14_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208826984889185488471752441856, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208788299262957820338161844224, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208807642076071654404957143040, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p5 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208817313482628571438354792448, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p6 c4_B12_sub_14_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208865670515413156605343039488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208846327702299322538547740672, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208836656295742405505150091264, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p8 c4_B12_sub_14_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208855999108856239571945390080, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p10 c4_B12_sub_14_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208885013328526990672138338304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208875341921970073638740688896, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p12 c4_B12_sub_14_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208894684735083907705535987712, 0, true⟩) (by decide +kernel) c4_B12_sub_14_p14 c4_B12_sub_14_p15)))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 39177629 104957683) (.lf 39177629 104957683)) (.spC (.lf 38646149 102072508) (.lf 38646149 102072508))) (.spC (.spC (.lf 38272384 99904377) (.lf 38272384 99904377)) (.lf 38123464 98936399))) (.spC (.spC (.lf 37756909 96068882) (.lf 37756909 96068882)) (.spC (.lf 37683309 94081676) (.lf 37683309 94081676)))) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 69723795 186627416) (.lf 69723795 186627416)) (.spC (.lf 69519924 181530647) (.lf 69519924 181530647))) (.spC (.spC (.lf 69722202 178410602) (.lf 69722202 178410602)) (.spC (.lf 70269043 176428304) (.lf 70269043 176428304)))) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 131002793 355025190) (.lf 131002793 355025190)) (.spC (.lf 131965577 348799187) (.lf 131965577 348799187))) (.spC (.lf 134039731 343603692) (.lf 134039731 343603692))) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 253786351 694480271) (.lf 253786351 694480271)) (.spC (.lf 260306554 683947636) (.lf 260306554 683947636))) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 413481935 1163310282) (.lf 490052664 1396851005)) (.lf 497337887 1389565782)) = true) ∧
    (evalC4Tree fn4_B12_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 804171725 2323722117) (.lf 944348447 2766385452)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 11923860 29369928) (.lf 14675520 36134425)) (.spT (.lf 11831067 29079951) (.lf 14561313 35791806))) (.spC (.spT (.lf 11682846 28680088) (.lf 14448351 35452753)) (.spT (.lf 11547162 28290567) (.lf 14349871 35129177)))) (.spC (.spC (.spT (.lf 11457680 28037554) (.lf 14238671 34823170)) (.spT (.lf 11280216 27661850) (.lf 14155566 34518452))) (.spC (.spT (.lf 11213992 27411937) (.lf 14072461 34228285)) (.spT (.lf 11126724 27191199) (.lf 13962947 33954501))))) (.spC (.spC (.spC (.spT (.lf 11062441 26949963) (.lf 13882279 33674193)) (.spT (.lf 10997875 26719127) (.lf 13801254 33404109))) (.spC (.spT (.lf 10933308 26287231) (.lf 13720229 33147346)) (.spT (.lf 10869370 26073271) (.lf 13639994 32893268)))) (.spC (.spC (.spT (.lf 10806574 25862193) (.lf 13561190 32642789)) (.spT (.lf 10743500 25664316) (.lf 13482040 32405336))) (.spC (.spT (.lf 10680835 25467796) (.lf 13403401 32169497)) (.spT (.lf 10415274 25073333) (.lf 13331550 31947413)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10363490 24890256) (.lf 13265267 31730160)) (.spT (.lf 10313034 24703976) (.lf 13200684 31510579))) (.spC (.spT (.lf 10252880 24538493) (.lf 13123687 31305394)) (.spT (.lf 10202915 24366813) (.lf 13059731 31100736)))) (.spC (.spC (.spT (.lf 10153139 24196306) (.lf 12996018 30897378)) (.spT (.lf 10103660 23937926) (.lf 12932685 30707378))) (.spC (.spT (.lf 9963721 23674913) (.lf 12882387 30518681)) (.spT (.lf 9915212 23520077) (.lf 12819669 30330526))))) (.spC (.spC (.spC (.spT (.lf 9867652 23369083) (.lf 12758176 30146864)) (.spT (.lf 9829144 23121991) (.lf 12708388 29972606))) (.spC (.spT (.lf 9692018 22876662) (.lf 12658963 29799533)) (.spT (.lf 9644832 22737801) (.lf 12597332 29626966)))) (.spC (.spC (.spT (.lf 9607228 22605082) (.lf 12548216 29467388)) (.spT (.lf 9569773 22472843) (.lf 12499295 29308395))) (.spC (.spT (.lf 9532464 22341166) (.lf 12450565 29150068)) (.spT (.lf 9495300 22222091) (.lf 12402025 29004448))))))) = true) ∧
    (evalC4Tree fn4_B12_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 9456844 21992916) (.lf 12351796 28844303)) (.spT (.lf 9429192 21868484) (.lf 12315680 28699837))) (.spC (.spT (.lf 9296643 21751386) (.lf 12267735 28556145)) (.spT (.lf 9260364 21538851) (.lf 12219861 28412523)))) (.spC (.spC (.spT (.lf 9233117 21427649) (.lf 12183908 28281097)) (.spT (.lf 9197121 21311866) (.lf 12136407 28138595))) (.spC (.spT (.lf 9170281 21201855) (.lf 12100989 28008662)) (.spT (.lf 9134495 21098554) (.lf 12053766 27878797))))) (.spC (.spC (.spC (.spT (.lf 9014267 20895596) (.lf 12019023 27750195)) (.spT (.lf 8987910 20798494) (.lf 11983880 27633051))) (.spC (.spT (.lf 8961655 20701884) (.lf 11948873 27516476)) (.spT (.lf 8926716 20507358) (.lf 11902289 27388369)))) (.spC (.spC (.spT (.lf 8909213 20404365) (.lf 11878950 27271884)) (.spT (.lf 8874479 20326938) (.lf 11832639 27167682))) (.spC (.spT (.lf 8848479 20219780) (.lf 11797973 27040483)) (.spT (.lf 8822582 20136151) (.lf 11763442 26936891)))))) (.spC (.spC (.spC (.spC (.spT (.lf 8806601 20050794) (.lf 11742135 26839216)) (.spT (.lf 8780851 19956198) (.lf 11707801 26724770))) (.spC (.spT (.lf 8572703 19690715) (.lf 11673467 26621836)) (.spT (.lf 8547636 19597205) (.lf 11639334 26508059)))) (.spC (.spC (.spT (.lf 8530778 19507899) (.lf 11616378 26405124)) (.spT (.spC (.lf 8505834 19437490) (.lf 8505834 19437490)) (.lf 11582412 26314548))) (.spC (.spT (.spC (.lf 8480971 19356036) (.spT (.lf 6984223 15855772) (.lf 8514100 19314625))) (.lf 11548556 26212991)) (.spT (.spC (.spT (.lf 6977376 15807286) (.lf 8505753 19262748)) (.spT (.lf 6957033 15767764) (.lf 8480955 19213152))) (.lf 11526023 26122856))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 6950487 15724773) (.lf 8472974 19166919)) (.spT (.lf 6936951 15690225) (.lf 8456474 19125668))) (.lf 11503964 26022149)) (.spT (.spC (.spT (.lf 6919109 15650536) (.lf 8434723 19077142)) (.spT (.lf 6919109 15600129) (.lf 8434723 19026735))) (.lf 11470327 25938055))) (.spC (.spT (.spC (.spT (.lf 6902216 15563716) (.lf 8414130 18981956)) (.spT (.lf 6874717 15527051) (.lf 8380608 18931673))) (.lf 11442323 25842881)) (.spT (.spC (.spT (.lf 6875032 15424671) (.lf 8380992 18894925)) (.spT (.lf 6861310 15381412) (.lf 8364263 18844739))) (.lf 11420008 25759197)))) (.spC (.spC (.spT (.spC (.spT (.lf 6784237 15346888) (.lf 8349830 18804239)) (.spT (.lf 6767642 15306325) (.lf 8329405 18755219))) (.lf 11392232 25664680)) (.spT (.spC (.spT (.lf 6757749 15263356) (.lf 8317230 18707208)) (.spT (.lf 6744499 15229337) (.lf 8300921 18666438))) (.lf 11370003 25586879))) (.spC (.spT (.spC (.spT (.lf 6728032 15188511) (.lf 8280655 18617220)) (.spT (.lf 6714814 15098145) (.lf 8264387 18584683))) (.lf 11342245 25498094)) (.spT (.spC (.spT (.lf 6707613 15057980) (.lf 8255524 18540779)) (.spT (.lf 6701157 15013658) (.lf 8247578 18493105))) (.lf 11320124 25415143))))))) = true) :=
  ⟨c4_B12_sub_6, c4_B12_sub_7, c4_B12_sub_8, c4_B12_sub_9, c4_B12_sub_10, c4_B12_sub_11, c4_B12_bot_s0_2, c4_B12_sub_13, c4_B12_sub_14⟩
