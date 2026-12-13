-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:34:24.18515+00:00
-- url     : https://prove2.me/submissions/deba1d79-3f1d-4a63-9c94-4928ceb5ed52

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

theorem c4_B0a_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0a_sub_1_p0 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 17313023 17397767) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p1 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 16587795 16672538) (.spC (.lf 16296212 16380956) (.spC (.lf 16137070 16221813) (.spC (.spT (.lf 12103552 12103552) (.lf 16097580 16182262)) (.spT (.lf 12031360 12031360) (.lf 16026942 16111624)))))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p2 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11960452 11960452) (.lf 15966571 16036168)) (.spT (.lf 11890793 11890793) (.lf 15896611 15966208))) (.spC (.spT (.lf 11822351 11822351) (.lf 15811239 15896292)) (.spT (.lf 11755094 11755094) (.lf 15765008 15834650)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p3 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11688992 11688992) (.lf 15688608 15765866)) (.spT (.lf 11624015 11624015) (.lf 15627444 15697057))) (.spC (.spT (.lf 11560135 11560135) (.lf 15566518 15636160)) (.spT (.lf 11497323 11497323) (.lf 15505830 15575472)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p4 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11435555 11435555) (.lf 15438162 15507804)) (.spT (.lf 11374803 11374803) (.lf 15377974 15447616))) (.spC (.spT (.lf 11315042 11315042) (.lf 15318020 15387663)) (.spT (.lf 11256250 11256250) (.lf 15258301 15327943)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p5 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11198402 11198402) (.lf 15198970 15275947)) (.spT (.lf 11141476 11141476) (.lf 15154529 15216692))) (.spC (.spT (.lf 11085450 11085450) (.lf 15095375 15157610)) (.spT (.lf 11030303 11030303) (.lf 15036523 15106115)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p6 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 33336035 33663180) (.spC (.lf 32033846 32360991) (.spC (.lf 31533317 31797896) (.spC (.lf 31286963 31582336) (.spC (.lf 31164749 31460121) (.lf 31164749 31460121)))))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p7 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 57236839 58223195) (.spC (.lf 55951246 56881706) (.spC (.lf 55459487 56389947) (.spC (.lf 55188688 56119149) (.lf 55188688 56119149))))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p8 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 104489992 107858965) (.spC (.lf 103265500 106532432) (.spC (.lf 102761274 106028206) (.lf 102761274 106028206)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p9 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 197066166 209358020) (.spC (.lf 195911482 208010888) (.lf 195911482 208010888))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p10 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 374659982 421540910) (.lf 374659982 421540910)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p11 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 702645050 886443210) (.lf 702645050 886443210)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_1_p12 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1275165460 2012858194) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_1 :
    evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17313023 17397767) (.spC (.spC (.lf 16587795 16672538) (.spC (.lf 16296212 16380956) (.spC (.lf 16137070 16221813) (.spC (.spT (.lf 12103552 12103552) (.lf 16097580 16182262)) (.spT (.lf 12031360 12031360) (.lf 16026942 16111624)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11960452 11960452) (.lf 15966571 16036168)) (.spT (.lf 11890793 11890793) (.lf 15896611 15966208))) (.spC (.spT (.lf 11822351 11822351) (.lf 15811239 15896292)) (.spT (.lf 11755094 11755094) (.lf 15765008 15834650)))) (.spC (.spC (.spT (.lf 11688992 11688992) (.lf 15688608 15765866)) (.spT (.lf 11624015 11624015) (.lf 15627444 15697057))) (.spC (.spT (.lf 11560135 11560135) (.lf 15566518 15636160)) (.spT (.lf 11497323 11497323) (.lf 15505830 15575472))))) (.spC (.spC (.spC (.spT (.lf 11435555 11435555) (.lf 15438162 15507804)) (.spT (.lf 11374803 11374803) (.lf 15377974 15447616))) (.spC (.spT (.lf 11315042 11315042) (.lf 15318020 15387663)) (.spT (.lf 11256250 11256250) (.lf 15258301 15327943)))) (.spC (.spC (.spT (.lf 11198402 11198402) (.lf 15198970 15275947)) (.spT (.lf 11141476 11141476) (.lf 15154529 15216692))) (.spC (.spT (.lf 11085450 11085450) (.lf 15095375 15157610)) (.spT (.lf 11030303 11030303) (.lf 15036523 15106115)))))))) (.spC (.lf 33336035 33663180) (.spC (.lf 32033846 32360991) (.spC (.lf 31533317 31797896) (.spC (.lf 31286963 31582336) (.spC (.lf 31164749 31460121) (.lf 31164749 31460121))))))) (.spC (.lf 57236839 58223195) (.spC (.lf 55951246 56881706) (.spC (.lf 55459487 56389947) (.spC (.lf 55188688 56119149) (.lf 55188688 56119149)))))) (.spC (.lf 104489992 107858965) (.spC (.lf 103265500 106532432) (.spC (.lf 102761274 106028206) (.lf 102761274 106028206))))) (.spC (.lf 197066166 209358020) (.spC (.lf 195911482 208010888) (.lf 195911482 208010888)))) (.spC (.lf 374659982 421540910) (.lf 374659982 421540910))) (.spC (.lf 702645050 886443210) (.lf 702645050 886443210))) (.lf 1275165460 2012858194)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B0a_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B0a_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B0a_sub_1_p2 c4_B0a_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B0a_sub_1_p4 c4_B0a_sub_1_p5)))) c4_B0a_sub_1_p6) c4_B0a_sub_1_p7) c4_B0a_sub_1_p8) c4_B0a_sub_1_p9) c4_B0a_sub_1_p10) c4_B0a_sub_1_p11) c4_B0a_sub_1_p12)

theorem c4_B0a_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B0a_sub_3_p0 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 17852813 17946823) (.lf 17852813 17946823)) (.lf 17800662 17894673)) (.spC (.lf 25806702 25985883) (.lf 25806702 25985883))) (.spT (.lf 17634248 17634248) (.lf 21591790 21728386))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p1 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 17389716 17484835) (.lf 17389716 17484835)) (.lf 21402727 21518748)) (.spT (.spC (.lf 17179487 17274891) (.lf 17179487 17274891)) (.lf 21194933 21331734))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p2 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 17003881 17079951) (.lf 17003881 17079951)) (.lf 21028955 21146096)) (.spT (.spC (.lf 16798122 16884798) (.lf 16798122 16884798)) (.lf 20824790 20952140))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩ ⟨6277101735386680763835789423208009751035125999149651066880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 16651528 16708113) (.spT (.lf 14620250 14620250) (.lf 16602744 16675591))) (.lf 20643056 20780278)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p4 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208009751035125999149651066880, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14533173 14533173) (.lf 16506083 16591267)) (.spT (.lf 14447386 14447386) (.lf 16425604 16502741))) (.lf 20482410 20599551)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p5 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14362860 14362860) (.lf 16340584 16417125)) (.spT (.lf 14279567 14279567) (.lf 16253202 16337686))) (.lf 20316521 20432781)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p6 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩ ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14197479 14197479) (.lf 16181904 16252931)) (.spT (.lf 14116572 14116572) (.lf 16103121 16174148))) (.lf 20148616 20274753)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p7 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩ ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14036819 14036819) (.lf 16016810 16094099)) (.spT (.lf 13958195 13958195) (.lf 15938831 16016121))) (.lf 19991813 20108149)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p8 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13880678 13880678) (.lf 15861080 15938806)) (.spT (.lf 13804243 13804243) (.lf 15783860 15853864))) (.lf 19845958 19962294)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p9 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13728868 13728868) (.lf 15707202 15777339)) (.spT (.lf 13654531 13654531) (.lf 15645905 15716043))) (.lf 19691768 19808178)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p10 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩ ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13581211 13581211) (.lf 15561530 15632527)) (.spT (.lf 13508886 13508886) (.lf 15493410 15564407))) (.lf 19548033 19664443)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p11 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13437536 13437536) (.lf 15425553 15487277)) (.spT (.lf 13367143 13367143) (.lf 15350379 15427138))) (.lf 19414994 19521822)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_3_p12 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13297686 13297686) (.lf 15282133 15359258)) (.spT (.lf 13229147 13229147) (.lf 15222727 15285001))) (.lf 19273347 19380175)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_3 :
    evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17852813 17946823) (.lf 17852813 17946823)) (.lf 17800662 17894673)) (.spC (.lf 25806702 25985883) (.lf 25806702 25985883))) (.spT (.lf 17634248 17634248) (.lf 21591790 21728386))) (.spC (.spT (.spC (.lf 17389716 17484835) (.lf 17389716 17484835)) (.lf 21402727 21518748)) (.spT (.spC (.lf 17179487 17274891) (.lf 17179487 17274891)) (.lf 21194933 21331734)))) (.spC (.spC (.spT (.spC (.lf 17003881 17079951) (.lf 17003881 17079951)) (.lf 21028955 21146096)) (.spT (.spC (.lf 16798122 16884798) (.lf 16798122 16884798)) (.lf 20824790 20952140))) (.spC (.spT (.spC (.lf 16651528 16708113) (.spT (.lf 14620250 14620250) (.lf 16602744 16675591))) (.lf 20643056 20780278)) (.spT (.spC (.spT (.lf 14533173 14533173) (.lf 16506083 16591267)) (.spT (.lf 14447386 14447386) (.lf 16425604 16502741))) (.lf 20482410 20599551))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14362860 14362860) (.lf 16340584 16417125)) (.spT (.lf 14279567 14279567) (.lf 16253202 16337686))) (.lf 20316521 20432781)) (.spT (.spC (.spT (.lf 14197479 14197479) (.lf 16181904 16252931)) (.spT (.lf 14116572 14116572) (.lf 16103121 16174148))) (.lf 20148616 20274753))) (.spC (.spT (.spC (.spT (.lf 14036819 14036819) (.lf 16016810 16094099)) (.spT (.lf 13958195 13958195) (.lf 15938831 16016121))) (.lf 19991813 20108149)) (.spT (.spC (.spT (.lf 13880678 13880678) (.lf 15861080 15938806)) (.spT (.lf 13804243 13804243) (.lf 15783860 15853864))) (.lf 19845958 19962294)))) (.spC (.spC (.spT (.spC (.spT (.lf 13728868 13728868) (.lf 15707202 15777339)) (.spT (.lf 13654531 13654531) (.lf 15645905 15716043))) (.lf 19691768 19808178)) (.spT (.spC (.spT (.lf 13581211 13581211) (.lf 15561530 15632527)) (.spT (.lf 13508886 13508886) (.lf 15493410 15564407))) (.lf 19548033 19664443))) (.spC (.spT (.spC (.spT (.lf 13437536 13437536) (.lf 15425553 15487277)) (.spT (.lf 13367143 13367143) (.lf 15350379 15427138))) (.lf 19414994 19521822)) (.spT (.spC (.spT (.lf 13297686 13297686) (.lf 15282133 15359258)) (.spT (.lf 13229147 13229147) (.lf 15222727 15285001))) (.lf 19273347 19380175)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B0a_sub_3_p0 c4_B0a_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208004915331847540632952242176, 0, true⟩) (by decide +kernel) c4_B0a_sub_3_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208009751035125999149651066880, 0, true⟩) (by decide +kernel) c4_B0a_sub_3_p3 c4_B0a_sub_3_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208024258144961374699747540992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208019422441682916183048716288, 0, true⟩) (by decide +kernel) c4_B0a_sub_3_p5 c4_B0a_sub_3_p6) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208029093848239833216446365696, 0, true⟩) (by decide +kernel) c4_B0a_sub_3_p7 c4_B0a_sub_3_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208038765254796750249844015104, 0, true⟩) (by decide +kernel) c4_B0a_sub_3_p9 c4_B0a_sub_3_p10) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208048436661353667283241664512, 0, true⟩) (by decide +kernel) c4_B0a_sub_3_p11 c4_B0a_sub_3_p12))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 17313023 17397767) (.spC (.spC (.lf 16587795 16672538) (.spC (.lf 16296212 16380956) (.spC (.lf 16137070 16221813) (.spC (.spT (.lf 12103552 12103552) (.lf 16097580 16182262)) (.spT (.lf 12031360 12031360) (.lf 16026942 16111624)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11960452 11960452) (.lf 15966571 16036168)) (.spT (.lf 11890793 11890793) (.lf 15896611 15966208))) (.spC (.spT (.lf 11822351 11822351) (.lf 15811239 15896292)) (.spT (.lf 11755094 11755094) (.lf 15765008 15834650)))) (.spC (.spC (.spT (.lf 11688992 11688992) (.lf 15688608 15765866)) (.spT (.lf 11624015 11624015) (.lf 15627444 15697057))) (.spC (.spT (.lf 11560135 11560135) (.lf 15566518 15636160)) (.spT (.lf 11497323 11497323) (.lf 15505830 15575472))))) (.spC (.spC (.spC (.spT (.lf 11435555 11435555) (.lf 15438162 15507804)) (.spT (.lf 11374803 11374803) (.lf 15377974 15447616))) (.spC (.spT (.lf 11315042 11315042) (.lf 15318020 15387663)) (.spT (.lf 11256250 11256250) (.lf 15258301 15327943)))) (.spC (.spC (.spT (.lf 11198402 11198402) (.lf 15198970 15275947)) (.spT (.lf 11141476 11141476) (.lf 15154529 15216692))) (.spC (.spT (.lf 11085450 11085450) (.lf 15095375 15157610)) (.spT (.lf 11030303 11030303) (.lf 15036523 15106115)))))))) (.spC (.lf 33336035 33663180) (.spC (.lf 32033846 32360991) (.spC (.lf 31533317 31797896) (.spC (.lf 31286963 31582336) (.spC (.lf 31164749 31460121) (.lf 31164749 31460121))))))) (.spC (.lf 57236839 58223195) (.spC (.lf 55951246 56881706) (.spC (.lf 55459487 56389947) (.spC (.lf 55188688 56119149) (.lf 55188688 56119149)))))) (.spC (.lf 104489992 107858965) (.spC (.lf 103265500 106532432) (.spC (.lf 102761274 106028206) (.lf 102761274 106028206))))) (.spC (.lf 197066166 209358020) (.spC (.lf 195911482 208010888) (.lf 195911482 208010888)))) (.spC (.lf 374659982 421540910) (.lf 374659982 421540910))) (.spC (.lf 702645050 886443210) (.lf 702645050 886443210))) (.lf 1275165460 2012858194)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B0a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17852813 17946823) (.lf 17852813 17946823)) (.lf 17800662 17894673)) (.spC (.lf 25806702 25985883) (.lf 25806702 25985883))) (.spT (.lf 17634248 17634248) (.lf 21591790 21728386))) (.spC (.spT (.spC (.lf 17389716 17484835) (.lf 17389716 17484835)) (.lf 21402727 21518748)) (.spT (.spC (.lf 17179487 17274891) (.lf 17179487 17274891)) (.lf 21194933 21331734)))) (.spC (.spC (.spT (.spC (.lf 17003881 17079951) (.lf 17003881 17079951)) (.lf 21028955 21146096)) (.spT (.spC (.lf 16798122 16884798) (.lf 16798122 16884798)) (.lf 20824790 20952140))) (.spC (.spT (.spC (.lf 16651528 16708113) (.spT (.lf 14620250 14620250) (.lf 16602744 16675591))) (.lf 20643056 20780278)) (.spT (.spC (.spT (.lf 14533173 14533173) (.lf 16506083 16591267)) (.spT (.lf 14447386 14447386) (.lf 16425604 16502741))) (.lf 20482410 20599551))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14362860 14362860) (.lf 16340584 16417125)) (.spT (.lf 14279567 14279567) (.lf 16253202 16337686))) (.lf 20316521 20432781)) (.spT (.spC (.spT (.lf 14197479 14197479) (.lf 16181904 16252931)) (.spT (.lf 14116572 14116572) (.lf 16103121 16174148))) (.lf 20148616 20274753))) (.spC (.spT (.spC (.spT (.lf 14036819 14036819) (.lf 16016810 16094099)) (.spT (.lf 13958195 13958195) (.lf 15938831 16016121))) (.lf 19991813 20108149)) (.spT (.spC (.spT (.lf 13880678 13880678) (.lf 15861080 15938806)) (.spT (.lf 13804243 13804243) (.lf 15783860 15853864))) (.lf 19845958 19962294)))) (.spC (.spC (.spT (.spC (.spT (.lf 13728868 13728868) (.lf 15707202 15777339)) (.spT (.lf 13654531 13654531) (.lf 15645905 15716043))) (.lf 19691768 19808178)) (.spT (.spC (.spT (.lf 13581211 13581211) (.lf 15561530 15632527)) (.spT (.lf 13508886 13508886) (.lf 15493410 15564407))) (.lf 19548033 19664443))) (.spC (.spT (.spC (.spT (.lf 13437536 13437536) (.lf 15425553 15487277)) (.spT (.lf 13367143 13367143) (.lf 15350379 15427138))) (.lf 19414994 19521822)) (.spT (.spC (.spT (.lf 13297686 13297686) (.lf 15282133 15359258)) (.spT (.lf 13229147 13229147) (.lf 15222727 15285001))) (.lf 19273347 19380175)))))) = true) :=
  ⟨c4_B0a_bot_s0_0, c4_B0a_sub_1, c4_B0a_bot_s0_1, c4_B0a_sub_3⟩
