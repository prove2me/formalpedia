-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B11_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:22:46.407427+00:00
-- url     : https://prove2.me/submissions/53b420ca-1765-4e12-a62f-7f3f9530c162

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
import Definitions.hex_b6.hex_bf.Def_YuHalf_Cert_Data_C4_B11_Base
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

private theorem c4_B11_sub_6_p0 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.lf 40177071 103363237) (.lf 40177071 103363237)) (.spC (.lf 39632034 100638048) (.lf 39632034 100638048))) (.spC (.spC (.lf 39248733 98489763) (.lf 39248733 98489763)) (.spC (.lf 38943296 96733497) (.lf 38943296 96733497)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_6_p1 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.lf 38720108 94784636) (.lf 38720108 94784636)) (.spC (.lf 38569153 92822213) (.lf 38569153 92822213))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_6 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 40177071 103363237) (.lf 40177071 103363237)) (.spC (.lf 39632034 100638048) (.lf 39632034 100638048))) (.spC (.spC (.lf 39248733 98489763) (.lf 39248733 98489763)) (.spC (.lf 38943296 96733497) (.lf 38943296 96733497)))) (.spC (.spC (.lf 38720108 94784636) (.lf 38720108 94784636)) (.spC (.lf 38569153 92822213) (.lf 38569153 92822213)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) c4_B11_sub_6_p0 c4_B11_sub_6_p1)

theorem c4_B11_sub_7 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 71443680 183866690) (.lf 71443680 183866690)) (.spC (.lf 71234780 178992365) (.lf 71234780 178992365))) (.spC (.spC (.lf 71442048 175934216) (.lf 71442048 175934216)) (.spC (.lf 71932336 174043103) (.lf 71932336 174043103)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_8 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 134305157 349948284) (.lf 134305157 349948284)) (.spC (.lf 135095188 343891384) (.lf 135095188 343891384))) (.spC (.lf 137486014 339356486) (.lf 137486014 339356486))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_9 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 259914872 684382089) (.lf 259914872 684382089)) (.spC (.lf 266592527 674622440) (.lf 266592527 674622440))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_10 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 423757884 1147508463) (.lf 502231566 1379005826)) (.lf 509193192 1372044200)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_11 :
    evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 822117184 2301433441) (.lf 965422015 2738890291)) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_bot_s0_2 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B11_sub_13_p0 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12209739 28965591) (.lf 15027370 35657467)) (.spT (.lf 12126679 28660621) (.lf 14925143 35306974))) (.spC (.spT (.lf 11974230 28277251) (.lf 14808710 34987448)) (.spT (.lf 11823649 28012553) (.lf 14693467 34670530)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_13_p1 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11743926 27645315) (.lf 14594394 34372418)) (.spT (.lf 11664036 27393233) (.lf 14495112 34074574))) (.spC (.spT (.lf 11572998 27049801) (.lf 14381979 33791353)) (.spT (.lf 11505320 26808875) (.lf 14297873 33511003)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_13_p2 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11328133 26574354) (.lf 14215696 33237962)) (.spT (.lf 11261886 26239658) (.lf 14132563 32974708))) (.spC (.spT (.lf 11196239 26127633) (.lf 14050182 32713656)) (.spT (.lf 11120000 25708425) (.lf 13954510 32467641)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_13_p3 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11055364 25503582) (.lf 13873397 32223509)) (.spT (.lf 11001540 25320160) (.lf 13805854 32007370))) (.spC (.spT (.lf 10937067 25116732) (.lf 13724947 31764753)) (.spT (.lf 10766570 24821782) (.lf 13644762 31537563)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_13_p4 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10714607 24645262) (.lf 13578908 31328631)) (.spT (.lf 10556874 24360681) (.lf 13512798 31117080))) (.spC (.spT (.lf 10495297 24190028) (.lf 13433980 30907018)) (.spT (.lf 10444150 24026359) (.lf 13368513 30710615)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_13_p5 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10393477 23760039) (.lf 13303650 30515799)) (.spT (.lf 10352956 23591880) (.lf 13251784 30321301))) (.spC (.spT (.lf 10199380 23443661) (.lf 13187078 30140224)) (.spT (.lf 10149724 23181135) (.lf 13122876 29947618)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_13_p6 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10100961 23038145) (.lf 13059828 29772119)) (.spT (.lf 10061542 22898787) (.lf 13008863 29606482))) (.spC (.spT (.lf 10012652 22754190) (.lf 12945651 29429291)) (.spT (.lf 9973616 22616185) (.lf 12895181 29265263)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_13_p7 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9834379 22378407) (.lf 12844904 29101911)) (.spT (.lf 9796039 22154427) (.lf 12794826 28951679))) (.spC (.spT (.lf 9757847 22018808) (.lf 12744943 28789560)) (.spT (.lf 9719805 21896141) (.lf 12695255 28640496)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_13 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12209739 28965591) (.lf 15027370 35657467)) (.spT (.lf 12126679 28660621) (.lf 14925143 35306974))) (.spC (.spT (.lf 11974230 28277251) (.lf 14808710 34987448)) (.spT (.lf 11823649 28012553) (.lf 14693467 34670530)))) (.spC (.spC (.spT (.lf 11743926 27645315) (.lf 14594394 34372418)) (.spT (.lf 11664036 27393233) (.lf 14495112 34074574))) (.spC (.spT (.lf 11572998 27049801) (.lf 14381979 33791353)) (.spT (.lf 11505320 26808875) (.lf 14297873 33511003))))) (.spC (.spC (.spC (.spT (.lf 11328133 26574354) (.lf 14215696 33237962)) (.spT (.lf 11261886 26239658) (.lf 14132563 32974708))) (.spC (.spT (.lf 11196239 26127633) (.lf 14050182 32713656)) (.spT (.lf 11120000 25708425) (.lf 13954510 32467641)))) (.spC (.spC (.spT (.lf 11055364 25503582) (.lf 13873397 32223509)) (.spT (.lf 11001540 25320160) (.lf 13805854 32007370))) (.spC (.spT (.lf 10937067 25116732) (.lf 13724947 31764753)) (.spT (.lf 10766570 24821782) (.lf 13644762 31537563)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10714607 24645262) (.lf 13578908 31328631)) (.spT (.lf 10556874 24360681) (.lf 13512798 31117080))) (.spC (.spT (.lf 10495297 24190028) (.lf 13433980 30907018)) (.spT (.lf 10444150 24026359) (.lf 13368513 30710615)))) (.spC (.spC (.spT (.lf 10393477 23760039) (.lf 13303650 30515799)) (.spT (.lf 10352956 23591880) (.lf 13251784 30321301))) (.spC (.spT (.lf 10199380 23443661) (.lf 13187078 30140224)) (.spT (.lf 10149724 23181135) (.lf 13122876 29947618))))) (.spC (.spC (.spC (.spT (.lf 10100961 23038145) (.lf 13059828 29772119)) (.spT (.lf 10061542 22898787) (.lf 13008863 29606482))) (.spC (.spT (.lf 10012652 22754190) (.lf 12945651 29429291)) (.spT (.lf 9973616 22616185) (.lf 12895181 29265263)))) (.spC (.spC (.spT (.lf 9834379 22378407) (.lf 12844904 29101911)) (.spT (.lf 9796039 22154427) (.lf 12794826 28951679))) (.spC (.spT (.lf 9757847 22018808) (.lf 12744943 28789560)) (.spT (.lf 9719805 21896141) (.lf 12695255 28640496))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B11_sub_13_p0 c4_B11_sub_13_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B11_sub_13_p2 c4_B11_sub_13_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) c4_B11_sub_13_p4 c4_B11_sub_13_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) c4_B11_sub_13_p6 c4_B11_sub_13_p7)))

private theorem c4_B11_sub_14_p0 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9684912 21781797) (.lf 12649681 28501940)) (.spT (.lf 9647154 21660047) (.lf 12600365 28353991))) (.spC (.spT (.lf 9609543 21538770) (.lf 12551240 28206617)) (.spT (.lf 9572079 21430201) (.lf 12502307 28072052)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_14_p1 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9534686 21126848) (.lf 12453468 27937338)) (.spT (.lf 9409799 21013245) (.lf 12417054 27803821))) (.spC (.spT (.lf 9382204 20899784) (.lf 12380641 27670447)) (.spT (.lf 9345626 20805511) (.lf 12332373 27549778)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_14_p2 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9318837 20694557) (.lf 12297023 27419492)) (.spT (.lf 9195774 20510477) (.lf 12261031 27311518))) (.spC (.spT (.lf 9159782 20405128) (.lf 12213043 27179550)) (.spT (.lf 9132999 20305900) (.lf 12177332 27060514)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B11_sub_14_p3 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 9106353 20206678) (.lf 12141804 26941585)) (.spT (.lf 9084164 20116581) (.lf 12112219 26835078))) (.spC (.spT (.lf 8967665 19920789) (.lf 12082749 26717335)) (.spT (.lf 8979718 19853074) (.lf 12035643 26623123)))) = true :=
  (evalC4Tree_of_params p_fn4_B11_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B11_sub_14 :
    evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 9684912 21781797) (.lf 12649681 28501940)) (.spT (.lf 9647154 21660047) (.lf 12600365 28353991))) (.spC (.spT (.lf 9609543 21538770) (.lf 12551240 28206617)) (.spT (.lf 9572079 21430201) (.lf 12502307 28072052)))) (.spC (.spC (.spT (.lf 9534686 21126848) (.lf 12453468 27937338)) (.spT (.lf 9409799 21013245) (.lf 12417054 27803821))) (.spC (.spT (.lf 9382204 20899784) (.lf 12380641 27670447)) (.spT (.lf 9345626 20805511) (.lf 12332373 27549778))))) (.spC (.spC (.spC (.spT (.lf 9318837 20694557) (.lf 12297023 27419492)) (.spT (.lf 9195774 20510477) (.lf 12261031 27311518))) (.spC (.spT (.lf 9159782 20405128) (.lf 12213043 27179550)) (.spT (.lf 9132999 20305900) (.lf 12177332 27060514)))) (.spC (.spC (.spT (.lf 9106353 20206678) (.lf 12141804 26941585)) (.spT (.lf 9084164 20116581) (.lf 12112219 26835078))) (.spC (.spT (.lf 8967665 19920789) (.lf 12082749 26717335)) (.spT (.lf 8979718 19853074) (.lf 12035643 26623123)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) c4_B11_sub_14_p0 c4_B11_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) c4_B11_sub_14_p2 c4_B11_sub_14_p3))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 40177071 103363237) (.lf 40177071 103363237)) (.spC (.lf 39632034 100638048) (.lf 39632034 100638048))) (.spC (.spC (.lf 39248733 98489763) (.lf 39248733 98489763)) (.spC (.lf 38943296 96733497) (.lf 38943296 96733497)))) (.spC (.spC (.lf 38720108 94784636) (.lf 38720108 94784636)) (.spC (.lf 38569153 92822213) (.lf 38569153 92822213)))) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 71443680 183866690) (.lf 71443680 183866690)) (.spC (.lf 71234780 178992365) (.lf 71234780 178992365))) (.spC (.spC (.lf 71442048 175934216) (.lf 71442048 175934216)) (.spC (.lf 71932336 174043103) (.lf 71932336 174043103)))) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.lf 134305157 349948284) (.lf 134305157 349948284)) (.spC (.lf 135095188 343891384) (.lf 135095188 343891384))) (.spC (.lf 137486014 339356486) (.lf 137486014 339356486))) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.lf 259914872 684382089) (.lf 259914872 684382089)) (.spC (.lf 266592527 674622440) (.lf 266592527 674622440))) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.lf 423757884 1147508463) (.lf 502231566 1379005826)) (.lf 509193192 1372044200)) = true) ∧
    (evalC4Tree fn4_B11_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.lf 822117184 2301433441) (.lf 965422015 2738890291)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 128)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 128)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 12209739 28965591) (.lf 15027370 35657467)) (.spT (.lf 12126679 28660621) (.lf 14925143 35306974))) (.spC (.spT (.lf 11974230 28277251) (.lf 14808710 34987448)) (.spT (.lf 11823649 28012553) (.lf 14693467 34670530)))) (.spC (.spC (.spT (.lf 11743926 27645315) (.lf 14594394 34372418)) (.spT (.lf 11664036 27393233) (.lf 14495112 34074574))) (.spC (.spT (.lf 11572998 27049801) (.lf 14381979 33791353)) (.spT (.lf 11505320 26808875) (.lf 14297873 33511003))))) (.spC (.spC (.spC (.spT (.lf 11328133 26574354) (.lf 14215696 33237962)) (.spT (.lf 11261886 26239658) (.lf 14132563 32974708))) (.spC (.spT (.lf 11196239 26127633) (.lf 14050182 32713656)) (.spT (.lf 11120000 25708425) (.lf 13954510 32467641)))) (.spC (.spC (.spT (.lf 11055364 25503582) (.lf 13873397 32223509)) (.spT (.lf 11001540 25320160) (.lf 13805854 32007370))) (.spC (.spT (.lf 10937067 25116732) (.lf 13724947 31764753)) (.spT (.lf 10766570 24821782) (.lf 13644762 31537563)))))) (.spC (.spC (.spC (.spC (.spT (.lf 10714607 24645262) (.lf 13578908 31328631)) (.spT (.lf 10556874 24360681) (.lf 13512798 31117080))) (.spC (.spT (.lf 10495297 24190028) (.lf 13433980 30907018)) (.spT (.lf 10444150 24026359) (.lf 13368513 30710615)))) (.spC (.spC (.spT (.lf 10393477 23760039) (.lf 13303650 30515799)) (.spT (.lf 10352956 23591880) (.lf 13251784 30321301))) (.spC (.spT (.lf 10199380 23443661) (.lf 13187078 30140224)) (.spT (.lf 10149724 23181135) (.lf 13122876 29947618))))) (.spC (.spC (.spC (.spT (.lf 10100961 23038145) (.lf 13059828 29772119)) (.spT (.lf 10061542 22898787) (.lf 13008863 29606482))) (.spC (.spT (.lf 10012652 22754190) (.lf 12945651 29429291)) (.spT (.lf 9973616 22616185) (.lf 12895181 29265263)))) (.spC (.spC (.spT (.lf 9834379 22378407) (.lf 12844904 29101911)) (.spT (.lf 9796039 22154427) (.lf 12794826 28951679))) (.spC (.spT (.lf 9757847 22018808) (.lf 12744943 28789560)) (.spT (.lf 9719805 21896141) (.lf 12695255 28640496))))))) = true) ∧
    (evalC4Tree fn4_B11_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 9684912 21781797) (.lf 12649681 28501940)) (.spT (.lf 9647154 21660047) (.lf 12600365 28353991))) (.spC (.spT (.lf 9609543 21538770) (.lf 12551240 28206617)) (.spT (.lf 9572079 21430201) (.lf 12502307 28072052)))) (.spC (.spC (.spT (.lf 9534686 21126848) (.lf 12453468 27937338)) (.spT (.lf 9409799 21013245) (.lf 12417054 27803821))) (.spC (.spT (.lf 9382204 20899784) (.lf 12380641 27670447)) (.spT (.lf 9345626 20805511) (.lf 12332373 27549778))))) (.spC (.spC (.spC (.spT (.lf 9318837 20694557) (.lf 12297023 27419492)) (.spT (.lf 9195774 20510477) (.lf 12261031 27311518))) (.spC (.spT (.lf 9159782 20405128) (.lf 12213043 27179550)) (.spT (.lf 9132999 20305900) (.lf 12177332 27060514)))) (.spC (.spC (.spT (.lf 9106353 20206678) (.lf 12141804 26941585)) (.spT (.lf 9084164 20116581) (.lf 12112219 26835078))) (.spC (.spT (.lf 8967665 19920789) (.lf 12082749 26717335)) (.spT (.lf 8979718 19853074) (.lf 12035643 26623123)))))) = true) :=
  ⟨c4_B11_sub_6, c4_B11_sub_7, c4_B11_sub_8, c4_B11_sub_9, c4_B11_sub_10, c4_B11_sub_11, c4_B11_bot_s0_2, c4_B11_sub_13, c4_B11_sub_14⟩
