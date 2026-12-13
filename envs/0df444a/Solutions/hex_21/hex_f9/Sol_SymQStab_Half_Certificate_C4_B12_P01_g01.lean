-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B12_P01_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:09:25.305534+00:00
-- url     : https://prove2.me/submissions/46bd2ee3-065d-441c-9f03-430eaf7f2332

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

private theorem c4_B12_sub_40_p0 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.lf 95691705 193684710) (.lf 95691705 193684710)) (.spC (.lf 97388701 193496155) (.lf 97388701 193496155))) (.spC (.spC (.lf 99018409 193492782) (.lf 99018409 193492782)) (.spC (.lf 100776132 193785735) (.lf 100776132 193785735)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_40_p1 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.lf 102057954 194165702) (.spT (.lf 86871951 163799956) (.lf 102959349 194366012))) (.spC (.spT (.lf 87639157 163832844) (.lf 103868630 194668843)) (.spT (.lf 88411686 164684851) (.lf 104784221 194974040)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_40_p2 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spT (.lf 89021724 164783357) (.lf 105507229 195281540)) (.spT (.lf 89807981 164824611) (.lf 106439089 195592160))) (.spC (.spT (.lf 90512379 165000710) (.lf 107273930 196009581)) (.spT (.lf 91222280 165495340) (.lf 108115295 196325092)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_40 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 95691705 193684710) (.lf 95691705 193684710)) (.spC (.lf 97388701 193496155) (.lf 97388701 193496155))) (.spC (.spC (.lf 99018409 193492782) (.lf 99018409 193492782)) (.spC (.lf 100776132 193785735) (.lf 100776132 193785735)))) (.spC (.spC (.spC (.lf 102057954 194165702) (.spT (.lf 86871951 163799956) (.lf 102959349 194366012))) (.spC (.spT (.lf 87639157 163832844) (.lf 103868630 194668843)) (.spT (.lf 88411686 164684851) (.lf 104784221 194974040)))) (.spC (.spC (.spT (.lf 89021724 164783357) (.lf 105507229 195281540)) (.spT (.lf 89807981 164824611) (.lf 106439089 195592160))) (.spC (.spT (.lf 90512379 165000710) (.lf 107273930 196009581)) (.spT (.lf 91222280 165495340) (.lf 108115295 196325092)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B12_sub_40_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩) (by decide +kernel) c4_B12_sub_40_p1 c4_B12_sub_40_p2))

private theorem c4_B12_sub_41_p0 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 152277148 311057009) (.lf 180476620 369570913)) (.spT (.lf 155734576 311874738) (.lf 184574312 370996197))) (.spC (.spT (.lf 159134280 312221761) (.lf 188603591 372633849)) (.spT (.lf 162429960 314334600) (.lf 192509582 374493845)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_41_p1 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 164875560 315640469) (.lf 196316945 376222651)) (.spT (.lf 168743118 317415209) (.lf 199991844 378350224))) (.spC (.spT (.lf 172081129 318184043) (.lf 203948004 380324451)) (.spT (.lf 175129810 320712065) (.lf 207561256 382331813)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_41 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 152277148 311057009) (.lf 180476620 369570913)) (.spT (.lf 155734576 311874738) (.lf 184574312 370996197))) (.spC (.spT (.lf 159134280 312221761) (.lf 188603591 372633849)) (.spT (.lf 162429960 314334600) (.lf 192509582 374493845)))) (.spC (.spC (.spT (.lf 164875560 315640469) (.lf 196316945 376222651)) (.spT (.lf 168743118 317415209) (.lf 199991844 378350224))) (.spC (.spT (.lf 172081129 318184043) (.lf 203948004 380324451)) (.spT (.lf 175129810 320712065) (.lf 207561256 382331813))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B12_sub_41_p0 c4_B12_sub_41_p1)

theorem c4_B12_sub_42 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 294870662 607027379) (.lf 351101811 727718627)) (.spT (.lf 309024454 614674815) (.lf 367954698 736847274))) (.spC (.spT (.lf 321133615 622600849) (.lf 384159838 745652047)) (.spT (.lf 334845495 630241478) (.lf 398699752 754835151)))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_43 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 581586522 1219294680) (.lf 581586522 1219294680)) (.lf 689287730 1461622398)) (.spT (.lf 632623707 1246434286) (.lf 749776245 1495383429))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_44 :
    evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1137465374 2441104510) (.lf 1137465374 2441104510)) (.lf 1335739155 2910700307)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B12_sub_46_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15138017 26982078) (.lf 19376662 34702467)) (.spT (.lf 15079000 26842206) (.lf 19301119 34532496))) (.spT (.spC (.lf 14990932 26605232) (.lf 14990932 26605232)) (.lf 19188394 34250608))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14888695 26320743) (.lf 14888695 26320743)) (.lf 19057530 33913978)) (.spT (.spC (.lf 14787313 26038756) (.lf 14787313 26038756)) (.lf 18927760 33580286))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p2 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14686657 25924189) (.lf 14543232 25694710)) (.lf 18798920 33267517)) (.spT (.spC (.lf 14308836 25382198) (.lf 14308836 25382198)) (.lf 18689092 32974642))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p3 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14211441 25124952) (.lf 14211441 25124952)) (.lf 18561883 32665717)) (.spT (.spC (.lf 14128414 24879825) (.spT (.lf 12113473 21267632) (.lf 14224995 24935014))) (.lf 18453439 32376535))) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p4 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 14041370 24638859) (.spT (.lf 12027165 21052457) (.lf 14123643 24693709))) (.lf 18339748 32089382)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p5 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11974181 20941233) (.lf 14061424 24566444)) (.spT (.lf 11910396 20851593) (.lf 13986520 24457493))) (.lf 18214745 31857233)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p6 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11828940 20720677) (.lf 13890865 24301915)) (.spT (.lf 11783091 20572615) (.lf 13837025 24248075))) (.lf 18002526 31521220)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p7 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11708398 20557485) (.lf 13749311 24102230)) (.spT (.lf 11645877 20356106) (.lf 13675892 23988764))) (.lf 17853673 31328586)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p8 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11590843 20280825) (.lf 13611265 23896317)) (.spT (.lf 11545787 20175830) (.lf 13558355 23777268))) (.lf 17691595 31070300)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p9 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11511939 20081749) (.lf 13518607 23672629)) (.spT (.lf 11467102 19990429) (.lf 13465955 23567324))) (.lf 17605378 30811651)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p10 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11433538 19894827) (.lf 13426540 23461252)) (.spT (.lf 11347813 19800565) (.lf 13387282 23356562))) (.lf 17502521 30571651)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_46_p11 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11309124 19706892) (.lf 13341639 23250765)) (.spT (.lf 11229538 19565882) (.lf 13309082 23153096))) (.lf 17417309 30333058)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_46 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15138017 26982078) (.lf 19376662 34702467)) (.spT (.lf 15079000 26842206) (.lf 19301119 34532496))) (.spT (.spC (.lf 14990932 26605232) (.lf 14990932 26605232)) (.lf 19188394 34250608))) (.spC (.spT (.spC (.lf 14888695 26320743) (.lf 14888695 26320743)) (.lf 19057530 33913978)) (.spT (.spC (.lf 14787313 26038756) (.lf 14787313 26038756)) (.lf 18927760 33580286)))) (.spC (.spC (.spT (.spC (.lf 14686657 25924189) (.lf 14543232 25694710)) (.lf 18798920 33267517)) (.spT (.spC (.lf 14308836 25382198) (.lf 14308836 25382198)) (.lf 18689092 32974642))) (.spC (.spT (.spC (.lf 14211441 25124952) (.lf 14211441 25124952)) (.lf 18561883 32665717)) (.spT (.spC (.lf 14128414 24879825) (.spT (.lf 12113473 21267632) (.lf 14224995 24935014))) (.lf 18453439 32376535))))) (.spC (.spC (.spC (.spT (.spC (.lf 14041370 24638859) (.spT (.lf 12027165 21052457) (.lf 14123643 24693709))) (.lf 18339748 32089382)) (.spT (.spC (.spT (.lf 11974181 20941233) (.lf 14061424 24566444)) (.spT (.lf 11910396 20851593) (.lf 13986520 24457493))) (.lf 18214745 31857233))) (.spC (.spT (.spC (.spT (.lf 11828940 20720677) (.lf 13890865 24301915)) (.spT (.lf 11783091 20572615) (.lf 13837025 24248075))) (.lf 18002526 31521220)) (.spT (.spC (.spT (.lf 11708398 20557485) (.lf 13749311 24102230)) (.spT (.lf 11645877 20356106) (.lf 13675892 23988764))) (.lf 17853673 31328586)))) (.spC (.spC (.spT (.spC (.spT (.lf 11590843 20280825) (.lf 13611265 23896317)) (.spT (.lf 11545787 20175830) (.lf 13558355 23777268))) (.lf 17691595 31070300)) (.spT (.spC (.spT (.lf 11511939 20081749) (.lf 13518607 23672629)) (.spT (.lf 11467102 19990429) (.lf 13465955 23567324))) (.lf 17605378 30811651))) (.spC (.spT (.spC (.spT (.lf 11433538 19894827) (.lf 13426540 23461252)) (.spT (.lf 11347813 19800565) (.lf 13387282 23356562))) (.lf 17502521 30571651)) (.spT (.spC (.spT (.lf 11309124 19706892) (.lf 13341639 23250765)) (.spT (.lf 11229538 19565882) (.lf 13309082 23153096))) (.lf 17417309 30333058)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) c4_B12_sub_46_p0 c4_B12_sub_46_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) c4_B12_sub_46_p2 c4_B12_sub_46_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B12_sub_46_p4 c4_B12_sub_46_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B12_sub_46_p6 c4_B12_sub_46_p7)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B12_sub_46_p8 c4_B12_sub_46_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B12_sub_46_p10 c4_B12_sub_46_p11))))

private theorem c4_B12_sub_47_p0 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11191163 19475177) (.lf 13263601 23050132)) (.spT (.lf 11169306 19378537) (.lf 13237696 22946510))) (.lf 17323887 30113866)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p1 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩ ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11125750 19253698) (.lf 13186074 22859265)) (.spT (.lf 11087685 19162917) (.lf 13140960 22756148))) (.lf 17239463 29894363)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p2 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩ ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11060760 19077747) (.lf 13109049 22662252)) (.spT (.lf 11028292 18998481) (.lf 13070569 22572464))) (.lf 17155530 29675926)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p3 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩ ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10990577 18909552) (.lf 13025869 22471313)) (.spT (.lf 10963901 18829672) (.lf 12994253 22382788))) (.lf 17088647 29458556)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p4 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩ ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10921155 18754834) (.lf 12943591 22294097)) (.spT (.lf 10899699 18672784) (.lf 12918161 22205094))) (.lf 17005556 29259172)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p5 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩ ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10862704 18591474) (.lf 12874316 22111795)) (.spT (.lf 10841570 18510658) (.lf 12849268 22024129))) (.lf 16922683 29043702)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p6 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩ ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10809900 18429358) (.lf 12811733 21932567)) (.spT (.lf 10778323 18352267) (.lf 12774309 21845242))) (.lf 16856820 28862444)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p7 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩ ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10757272 18288701) (.lf 12749359 21774854)) (.spT (.lf 10725818 18211911) (.lf 12712080 21687870))) (.lf 16791101 28665288)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p8 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩ ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10694845 18135037) (.lf 12675372 21600959)) (.spT (.lf 10663543 18058617) (.lf 12638274 21514395))) (.lf 16709946 28470456)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p9 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩ ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10544213 17993388) (.lf 12613638 21442430)) (.spT (.lf 10513322 17923426) (.lf 12576684 21362363))) (.lf 16644800 28291305)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p10 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩ ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10487719 17851798) (.lf 12546056 21282360)) (.spT (.lf 10462077 17780431) (.lf 12515381 21202605))) (.lf 16579908 28129073)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p11 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩ ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10435192 17707614) (.lf 12483221 21120995)) (.spT (.lf 10414969 17641653) (.lf 12459028 21048418))) (.lf 16515269 27935156)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p12 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10384434 17577757) (.lf 12422501 20974534)) (.spT (.lf 10354218 17503298) (.lf 12386354 20890191))) (.lf 16450877 27774177)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p13 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10338933 17440807) (.lf 12368069 20822701)) (.spT (.lf 10313850 17383000) (.lf 12338064 20756690))) (.lf 16386741 27613837)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p14 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10283634 17315599) (.lf 12301917 20679405)) (.spT (.lf 10253653 17253675) (.lf 12266052 20607673))) (.lf 16322855 27438087)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B12_sub_47_p15 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10238618 17185034) (.lf 12248066 20534115)) (.spT (.lf 10213707 17127621) (.lf 12218266 20468553))) (.lf 16275127 27278995)) = true :=
  (evalC4Tree_of_params p_fn4_B12_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B12_sub_47 :
    evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11191163 19475177) (.lf 13263601 23050132)) (.spT (.lf 11169306 19378537) (.lf 13237696 22946510))) (.lf 17323887 30113866)) (.spT (.spC (.spT (.lf 11125750 19253698) (.lf 13186074 22859265)) (.spT (.lf 11087685 19162917) (.lf 13140960 22756148))) (.lf 17239463 29894363))) (.spC (.spT (.spC (.spT (.lf 11060760 19077747) (.lf 13109049 22662252)) (.spT (.lf 11028292 18998481) (.lf 13070569 22572464))) (.lf 17155530 29675926)) (.spT (.spC (.spT (.lf 10990577 18909552) (.lf 13025869 22471313)) (.spT (.lf 10963901 18829672) (.lf 12994253 22382788))) (.lf 17088647 29458556)))) (.spC (.spC (.spT (.spC (.spT (.lf 10921155 18754834) (.lf 12943591 22294097)) (.spT (.lf 10899699 18672784) (.lf 12918161 22205094))) (.lf 17005556 29259172)) (.spT (.spC (.spT (.lf 10862704 18591474) (.lf 12874316 22111795)) (.spT (.lf 10841570 18510658) (.lf 12849268 22024129))) (.lf 16922683 29043702))) (.spC (.spT (.spC (.spT (.lf 10809900 18429358) (.lf 12811733 21932567)) (.spT (.lf 10778323 18352267) (.lf 12774309 21845242))) (.lf 16856820 28862444)) (.spT (.spC (.spT (.lf 10757272 18288701) (.lf 12749359 21774854)) (.spT (.lf 10725818 18211911) (.lf 12712080 21687870))) (.lf 16791101 28665288))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10694845 18135037) (.lf 12675372 21600959)) (.spT (.lf 10663543 18058617) (.lf 12638274 21514395))) (.lf 16709946 28470456)) (.spT (.spC (.spT (.lf 10544213 17993388) (.lf 12613638 21442430)) (.spT (.lf 10513322 17923426) (.lf 12576684 21362363))) (.lf 16644800 28291305))) (.spC (.spT (.spC (.spT (.lf 10487719 17851798) (.lf 12546056 21282360)) (.spT (.lf 10462077 17780431) (.lf 12515381 21202605))) (.lf 16579908 28129073)) (.spT (.spC (.spT (.lf 10435192 17707614) (.lf 12483221 21120995)) (.spT (.lf 10414969 17641653) (.lf 12459028 21048418))) (.lf 16515269 27935156)))) (.spC (.spC (.spT (.spC (.spT (.lf 10384434 17577757) (.lf 12422501 20974534)) (.spT (.lf 10354218 17503298) (.lf 12386354 20890191))) (.lf 16450877 27774177)) (.spT (.spC (.spT (.lf 10338933 17440807) (.lf 12368069 20822701)) (.spT (.lf 10313850 17383000) (.lf 12338064 20756690))) (.lf 16386741 27613837))) (.spC (.spT (.spC (.spT (.lf 10283634 17315599) (.lf 12301917 20679405)) (.spT (.lf 10253653 17253675) (.lf 12266052 20607673))) (.lf 16322855 27438087)) (.spT (.spC (.spT (.lf 10238618 17185034) (.lf 12248066 20534115)) (.spT (.lf 10213707 17127621) (.lf 12218266 20468553))) (.lf 16275127 27278995)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214475086318425035975979696128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214165601308603690907254915072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214010858803693018372892524544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213933487551237682105711329280, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p0 c4_B12_sub_47_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214088230056148354640073719808, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p2 c4_B12_sub_47_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214320343813514363441617305600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214242972561059027174436110336, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p4 c4_B12_sub_47_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214397715065969699708798500864, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p6 c4_B12_sub_47_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214629828823335708510342086656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214552457570880372243160891392, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p8 c4_B12_sub_47_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214707200075791044777523281920, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p10 c4_B12_sub_47_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p12 c4_B12_sub_47_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) c4_B12_sub_47_p14 c4_B12_sub_47_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.spC (.spC (.spC (.lf 95691705 193684710) (.lf 95691705 193684710)) (.spC (.lf 97388701 193496155) (.lf 97388701 193496155))) (.spC (.spC (.lf 99018409 193492782) (.lf 99018409 193492782)) (.spC (.lf 100776132 193785735) (.lf 100776132 193785735)))) (.spC (.spC (.spC (.lf 102057954 194165702) (.spT (.lf 86871951 163799956) (.lf 102959349 194366012))) (.spC (.spT (.lf 87639157 163832844) (.lf 103868630 194668843)) (.spT (.lf 88411686 164684851) (.lf 104784221 194974040)))) (.spC (.spC (.spT (.lf 89021724 164783357) (.lf 105507229 195281540)) (.spT (.lf 89807981 164824611) (.lf 106439089 195592160))) (.spC (.spT (.lf 90512379 165000710) (.lf 107273930 196009581)) (.spT (.lf 91222280 165495340) (.lf 108115295 196325092)))))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 152277148 311057009) (.lf 180476620 369570913)) (.spT (.lf 155734576 311874738) (.lf 184574312 370996197))) (.spC (.spT (.lf 159134280 312221761) (.lf 188603591 372633849)) (.spT (.lf 162429960 314334600) (.lf 192509582 374493845)))) (.spC (.spC (.spT (.lf 164875560 315640469) (.lf 196316945 376222651)) (.spT (.lf 168743118 317415209) (.lf 199991844 378350224))) (.spC (.spT (.lf 172081129 318184043) (.lf 203948004 380324451)) (.spT (.lf 175129810 320712065) (.lf 207561256 382331813))))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.lf 294870662 607027379) (.lf 351101811 727718627)) (.spT (.lf 309024454 614674815) (.lf 367954698 736847274))) (.spC (.spT (.lf 321133615 622600849) (.lf 384159838 745652047)) (.spT (.lf 334845495 630241478) (.lf 398699752 754835151)))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 581586522 1219294680) (.lf 581586522 1219294680)) (.lf 689287730 1461622398)) (.spT (.lf 632623707 1246434286) (.lf 749776245 1495383429))) = true) ∧
    (evalC4Tree fn4_B12_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.lf 1137465374 2441104510) (.lf 1137465374 2441104510)) (.lf 1335739155 2910700307)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 15138017 26982078) (.lf 19376662 34702467)) (.spT (.lf 15079000 26842206) (.lf 19301119 34532496))) (.spT (.spC (.lf 14990932 26605232) (.lf 14990932 26605232)) (.lf 19188394 34250608))) (.spC (.spT (.spC (.lf 14888695 26320743) (.lf 14888695 26320743)) (.lf 19057530 33913978)) (.spT (.spC (.lf 14787313 26038756) (.lf 14787313 26038756)) (.lf 18927760 33580286)))) (.spC (.spC (.spT (.spC (.lf 14686657 25924189) (.lf 14543232 25694710)) (.lf 18798920 33267517)) (.spT (.spC (.lf 14308836 25382198) (.lf 14308836 25382198)) (.lf 18689092 32974642))) (.spC (.spT (.spC (.lf 14211441 25124952) (.lf 14211441 25124952)) (.lf 18561883 32665717)) (.spT (.spC (.lf 14128414 24879825) (.spT (.lf 12113473 21267632) (.lf 14224995 24935014))) (.lf 18453439 32376535))))) (.spC (.spC (.spC (.spT (.spC (.lf 14041370 24638859) (.spT (.lf 12027165 21052457) (.lf 14123643 24693709))) (.lf 18339748 32089382)) (.spT (.spC (.spT (.lf 11974181 20941233) (.lf 14061424 24566444)) (.spT (.lf 11910396 20851593) (.lf 13986520 24457493))) (.lf 18214745 31857233))) (.spC (.spT (.spC (.spT (.lf 11828940 20720677) (.lf 13890865 24301915)) (.spT (.lf 11783091 20572615) (.lf 13837025 24248075))) (.lf 18002526 31521220)) (.spT (.spC (.spT (.lf 11708398 20557485) (.lf 13749311 24102230)) (.spT (.lf 11645877 20356106) (.lf 13675892 23988764))) (.lf 17853673 31328586)))) (.spC (.spC (.spT (.spC (.spT (.lf 11590843 20280825) (.lf 13611265 23896317)) (.spT (.lf 11545787 20175830) (.lf 13558355 23777268))) (.lf 17691595 31070300)) (.spT (.spC (.spT (.lf 11511939 20081749) (.lf 13518607 23672629)) (.spT (.lf 11467102 19990429) (.lf 13465955 23567324))) (.lf 17605378 30811651))) (.spC (.spT (.spC (.spT (.lf 11433538 19894827) (.lf 13426540 23461252)) (.spT (.lf 11347813 19800565) (.lf 13387282 23356562))) (.lf 17502521 30571651)) (.spT (.spC (.spT (.lf 11309124 19706892) (.lf 13341639 23250765)) (.spT (.lf 11229538 19565882) (.lf 13309082 23153096))) (.lf 17417309 30333058)))))) = true) ∧
    (evalC4Tree fn4_B12_s1_0 ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11191163 19475177) (.lf 13263601 23050132)) (.spT (.lf 11169306 19378537) (.lf 13237696 22946510))) (.lf 17323887 30113866)) (.spT (.spC (.spT (.lf 11125750 19253698) (.lf 13186074 22859265)) (.spT (.lf 11087685 19162917) (.lf 13140960 22756148))) (.lf 17239463 29894363))) (.spC (.spT (.spC (.spT (.lf 11060760 19077747) (.lf 13109049 22662252)) (.spT (.lf 11028292 18998481) (.lf 13070569 22572464))) (.lf 17155530 29675926)) (.spT (.spC (.spT (.lf 10990577 18909552) (.lf 13025869 22471313)) (.spT (.lf 10963901 18829672) (.lf 12994253 22382788))) (.lf 17088647 29458556)))) (.spC (.spC (.spT (.spC (.spT (.lf 10921155 18754834) (.lf 12943591 22294097)) (.spT (.lf 10899699 18672784) (.lf 12918161 22205094))) (.lf 17005556 29259172)) (.spT (.spC (.spT (.lf 10862704 18591474) (.lf 12874316 22111795)) (.spT (.lf 10841570 18510658) (.lf 12849268 22024129))) (.lf 16922683 29043702))) (.spC (.spT (.spC (.spT (.lf 10809900 18429358) (.lf 12811733 21932567)) (.spT (.lf 10778323 18352267) (.lf 12774309 21845242))) (.lf 16856820 28862444)) (.spT (.spC (.spT (.lf 10757272 18288701) (.lf 12749359 21774854)) (.spT (.lf 10725818 18211911) (.lf 12712080 21687870))) (.lf 16791101 28665288))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10694845 18135037) (.lf 12675372 21600959)) (.spT (.lf 10663543 18058617) (.lf 12638274 21514395))) (.lf 16709946 28470456)) (.spT (.spC (.spT (.lf 10544213 17993388) (.lf 12613638 21442430)) (.spT (.lf 10513322 17923426) (.lf 12576684 21362363))) (.lf 16644800 28291305))) (.spC (.spT (.spC (.spT (.lf 10487719 17851798) (.lf 12546056 21282360)) (.spT (.lf 10462077 17780431) (.lf 12515381 21202605))) (.lf 16579908 28129073)) (.spT (.spC (.spT (.lf 10435192 17707614) (.lf 12483221 21120995)) (.spT (.lf 10414969 17641653) (.lf 12459028 21048418))) (.lf 16515269 27935156)))) (.spC (.spC (.spT (.spC (.spT (.lf 10384434 17577757) (.lf 12422501 20974534)) (.spT (.lf 10354218 17503298) (.lf 12386354 20890191))) (.lf 16450877 27774177)) (.spT (.spC (.spT (.lf 10338933 17440807) (.lf 12368069 20822701)) (.spT (.lf 10313850 17383000) (.lf 12338064 20756690))) (.lf 16386741 27613837))) (.spC (.spT (.spC (.spT (.lf 10283634 17315599) (.lf 12301917 20679405)) (.spT (.lf 10253653 17253675) (.lf 12266052 20607673))) (.lf 16322855 27438087)) (.spT (.spC (.spT (.lf 10238618 17185034) (.lf 12248066 20534115)) (.spT (.lf 10213707 17127621) (.lf 12218266 20468553))) (.lf 16275127 27278995)))))) = true) :=
  ⟨c4_B12_sub_40, c4_B12_sub_41, c4_B12_sub_42, c4_B12_sub_43, c4_B12_sub_44, c4_B12_bot_s1_0, c4_B12_sub_46, c4_B12_sub_47⟩
