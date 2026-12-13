-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B5_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:49:48.676275+00:00
-- url     : https://prove2.me/submissions/aeadf9d7-e75f-4716-9bc2-f999b3e11ecc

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
import Definitions.hex_35.hex_95.Def_YuHalf_Cert_Data_C4_B5_Base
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

private theorem c4_B5_sub_45_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 194337733 274279427) (.lf 230326202 326462707)) (.spT (.lf 197780725 276302007) (.lf 234406785 329409794))) (.spC (.spT (.lf 201094043 279112374) (.lf 238333680 332178857)) (.spT (.lf 204462120 281276125) (.lf 242325476 335231407)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_45_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spT (.lf 207430477 283478203) (.lf 246413931 338343805)) (.spT (.lf 210208242 285645846) (.lf 250294465 341375473))) (.spC (.spT (.lf 213803465 288147384) (.lf 253984626 344202585)) (.spT (.lf 216666572 291018304) (.lf 257984384 347452388)))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_45 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 194337733 274279427) (.lf 230326202 326462707)) (.spT (.lf 197780725 276302007) (.lf 234406785 329409794))) (.spC (.spT (.lf 201094043 279112374) (.lf 238333680 332178857)) (.spT (.lf 204462120 281276125) (.lf 242325476 335231407)))) (.spC (.spC (.spT (.lf 207430477 283478203) (.lf 246413931 338343805)) (.spT (.lf 210208242 285645846) (.lf 250294465 341375473))) (.spC (.spT (.lf 213803465 288147384) (.lf 253984626 344202585)) (.spT (.lf 216666572 291018304) (.lf 257984384 347452388))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B5_sub_45_p0 c4_B5_sub_45_p1)

private theorem c4_B5_sub_46_p0 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.spC (.lf 375440058 540271859) (.lf 375440058 540271859)) (.lf 444965995 648037061)) (.spT (.spC (.lf 389649941 552179215) (.lf 389649941 552179215)) (.lf 461807337 662219244))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_46_p1 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spT (.lf 402668188 563001324) (.lf 478343648 675113117)) (.spT (.lf 415311411 573001488) (.lf 494510331 688902347))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_46 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 375440058 540271859) (.lf 375440058 540271859)) (.lf 444965995 648037061)) (.spT (.spC (.lf 389649941 552179215) (.lf 389649941 552179215)) (.lf 461807337 662219244))) (.spC (.spT (.lf 402668188 563001324) (.lf 478343648 675113117)) (.spT (.lf 415311411 573001488) (.lf 494510331 688902347)))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩) (by decide +kernel) c4_B5_sub_46_p0 c4_B5_sub_46_p1)

theorem c4_B5_sub_47 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 733391018 1100645837) (.lf 733391018 1100645837)) (.lf 861229819 1322681649)) (.spT (.spC (.lf 784815871 1145369628) (.lf 784815871 1145369628)) (.lf 925865728 1376836060))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_48 :
    evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1235433605 2012486526) (.lf 1351585482 2234231019)) (.lf 1400833536 2272535061)) (.spC (.lf 1846553298 3202179136) (.lf 1846553298 3202179136))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_bot_s1_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B5_sub_50_p0 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.lf 16075672 21082244) (.lf 18706236 24516592)) (.spT (.lf 16028940 21019723) (.lf 18651858 24444087))) (.lf 23998354 31459841)) (.spT (.spT (.lf 15929830 20889007) (.lf 18621172 24453216)) (.lf 23835100 31249943))) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p1 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩ ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15805635 20775148) (.lf 18475994 24239397)) (.spT (.lf 15697694 20636578) (.lf 18349816 24077169))) (.lf 23626200 30994581)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p2 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩ ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15645234 20534234) (.lf 18288492 24034766)) (.spT (.lf 15505321 20389157) (.lf 18208084 23945423))) (.lf 23420706 30766932)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p3 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩ ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15476046 20340317) (.lf 18090720 23802994)) (.spT (.lf 15332679 20134242) (.lf 17923132 23564842))) (.lf 23238444 30584670)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p4 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩ ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15287482 20105655) (.lf 17870299 23526142)) (.spT (.lf 15237309 20078933) (.lf 17730687 23334176))) (.lf 22988927 30278631)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p5 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩ ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15146163 19960530) (.lf 17705104 23349397)) (.spT (.lf 15050067 19903858) (.lf 17592773 23202503))) (.lf 22765299 30010278)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p6 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩ ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14920185 19704676) (.lf 17520952 23126737)) (.spT (.lf 14871756 19679328) (.lf 17384336 22938891))) (.lf 22609193 29875928)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p7 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩ ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14768234 19532022) (.lf 17342513 22919232)) (.spT (.lf 14643178 19342655) (.lf 17274901 22851620))) (.lf 27536580 36485880)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p8 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩ ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14653550 19428077) (.lf 17207839 22788983)) (.spT (.lf 14547005 19277349) (.lf 17082721 22613818))) (.lf 27315011 36231269)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p9 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩ ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14469147 19183507) (.lf 16991292 22502119)) (.spT (.lf 14433908 19175037) (.lf 16949911 22485566))) (.lf 27188689 36091464)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p10 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩ ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14294627 18959892) (.lf 16863707 22385333)) (.spT (.lf 14263000 18950436) (.lf 16749211 22221766))) (.lf 27003830 35894592)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p11 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩ ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14241721 18960307) (.lf 16724223 22226757)) (.spT (.lf 14131320 18807366) (.lf 16594578 22048495))) (.lf 26754523 35586986)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p12 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩ ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14059781 18713081) (.lf 16586654 22082245)) (.spT (.lf 13964322 18583121) (.lf 16474039 21929410))) (.lf 26560185 35369560)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p13 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩ ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13916277 18540917) (.lf 16417359 21875693)) (.spT (.lf 13835211 18432829) (.lf 16321724 21748179))) (.lf 26314616 35056096)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p14 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩ ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13790276 18404622) (.lf 16194085 21567529)) (.spT (.lf 13697249 18262291) (.lf 16233776 21686603))) (.lf 26211219 34997798)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B5_sub_50_p15 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13627209 18184288) (.lf 16076338 21449794)) (.spT (.lf 13551164 18077702) (.lf 16060639 21465493))) (.lf 25918995 34604735)) = true :=
  (evalC4Tree_of_params p_fn4_B5_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B5_sub_50 :
    evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16075672 21082244) (.lf 18706236 24516592)) (.spT (.lf 16028940 21019723) (.lf 18651858 24444087))) (.lf 23998354 31459841)) (.spT (.spT (.lf 15929830 20889007) (.lf 18621172 24453216)) (.lf 23835100 31249943))) (.spT (.spC (.spT (.lf 15805635 20775148) (.lf 18475994 24239397)) (.spT (.lf 15697694 20636578) (.lf 18349816 24077169))) (.lf 23626200 30994581))) (.spC (.spT (.spC (.spT (.lf 15645234 20534234) (.lf 18288492 24034766)) (.spT (.lf 15505321 20389157) (.lf 18208084 23945423))) (.lf 23420706 30766932)) (.spT (.spC (.spT (.lf 15476046 20340317) (.lf 18090720 23802994)) (.spT (.lf 15332679 20134242) (.lf 17923132 23564842))) (.lf 23238444 30584670)))) (.spC (.spC (.spT (.spC (.spT (.lf 15287482 20105655) (.lf 17870299 23526142)) (.spT (.lf 15237309 20078933) (.lf 17730687 23334176))) (.lf 22988927 30278631)) (.spT (.spC (.spT (.lf 15146163 19960530) (.lf 17705104 23349397)) (.spT (.lf 15050067 19903858) (.lf 17592773 23202503))) (.lf 22765299 30010278))) (.spC (.spT (.spC (.spT (.lf 14920185 19704676) (.lf 17520952 23126737)) (.spT (.lf 14871756 19679328) (.lf 17384336 22938891))) (.lf 22609193 29875928)) (.spT (.spC (.spT (.lf 14768234 19532022) (.lf 17342513 22919232)) (.spT (.lf 14643178 19342655) (.lf 17274901 22851620))) (.lf 27536580 36485880))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14653550 19428077) (.lf 17207839 22788983)) (.spT (.lf 14547005 19277349) (.lf 17082721 22613818))) (.lf 27315011 36231269)) (.spT (.spC (.spT (.lf 14469147 19183507) (.lf 16991292 22502119)) (.spT (.lf 14433908 19175037) (.lf 16949911 22485566))) (.lf 27188689 36091464))) (.spC (.spT (.spC (.spT (.lf 14294627 18959892) (.lf 16863707 22385333)) (.spT (.lf 14263000 18950436) (.lf 16749211 22221766))) (.lf 27003830 35894592)) (.spT (.spC (.spT (.lf 14241721 18960307) (.lf 16724223 22226757)) (.spT (.lf 14131320 18807366) (.lf 16594578 22048495))) (.lf 26754523 35586986)))) (.spC (.spC (.spT (.spC (.spT (.lf 14059781 18713081) (.lf 16586654 22082245)) (.spT (.lf 13964322 18583121) (.lf 16474039 21929410))) (.lf 26560185 35369560)) (.spT (.spC (.spT (.lf 13916277 18540917) (.lf 16417359 21875693)) (.spT (.lf 13835211 18432829) (.lf 16321724 21748179))) (.lf 26314616 35056096))) (.spC (.spT (.spC (.spT (.lf 13790276 18404622) (.lf 16194085 21567529)) (.spT (.lf 13697249 18262291) (.lf 16233776 21686603))) (.lf 26211219 34997798)) (.spT (.spC (.spT (.lf 13627209 18184288) (.lf 16076338 21449794)) (.spT (.lf 13551164 18077702) (.lf 16060639 21465493))) (.lf 25918995 34604735)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213237146279139655701080571904, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212927661269318310632355790848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212772918764407638097993400320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212695547511952301830812205056, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p0 c4_B5_sub_50_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212850290016862974365174595584, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p2 c4_B5_sub_50_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213082403774228983166718181376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213005032521773646899536986112, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p4 c4_B5_sub_50_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213159775026684319433899376640, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p6 c4_B5_sub_50_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213546631288961000769805352960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213391888784050328235442962432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213314517531594991968261767168, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p8 c4_B5_sub_50_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213469260036505664502624157696, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p10 c4_B5_sub_50_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213701373793871673304167743488, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213624002541416337036986548224, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p12 c4_B5_sub_50_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423213778745046327009571348938752, 0, true⟩) (by decide +kernel) c4_B5_sub_50_p14 c4_B5_sub_50_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 194337733 274279427) (.lf 230326202 326462707)) (.spT (.lf 197780725 276302007) (.lf 234406785 329409794))) (.spC (.spT (.lf 201094043 279112374) (.lf 238333680 332178857)) (.spT (.lf 204462120 281276125) (.lf 242325476 335231407)))) (.spC (.spC (.spT (.lf 207430477 283478203) (.lf 246413931 338343805)) (.spT (.lf 210208242 285645846) (.lf 250294465 341375473))) (.spC (.spT (.lf 213803465 288147384) (.lf 253984626 344202585)) (.spT (.lf 216666572 291018304) (.lf 257984384 347452388))))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.spC (.spT (.spC (.lf 375440058 540271859) (.lf 375440058 540271859)) (.lf 444965995 648037061)) (.spT (.spC (.lf 389649941 552179215) (.lf 389649941 552179215)) (.lf 461807337 662219244))) (.spC (.spT (.lf 402668188 563001324) (.lf 478343648 675113117)) (.spT (.lf 415311411 573001488) (.lf 494510331 688902347)))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.spT (.spC (.lf 733391018 1100645837) (.lf 733391018 1100645837)) (.lf 861229819 1322681649)) (.spT (.spC (.lf 784815871 1145369628) (.lf 784815871 1145369628)) (.lf 925865728 1376836060))) = true) ∧
    (evalC4Tree fn4_B5_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spC (.spT (.lf 1235433605 2012486526) (.lf 1351585482 2234231019)) (.lf 1400833536 2272535061)) (.spC (.lf 1846553298 3202179136) (.lf 1846553298 3202179136))) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 16)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.one) (B.ofRat 1 16)) (B.ofRat 1 16)))) = true) ∧
    (evalC4Tree fn4_B5_s1_0 ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423213856116298782345838530134016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16075672 21082244) (.lf 18706236 24516592)) (.spT (.lf 16028940 21019723) (.lf 18651858 24444087))) (.lf 23998354 31459841)) (.spT (.spT (.lf 15929830 20889007) (.lf 18621172 24453216)) (.lf 23835100 31249943))) (.spT (.spC (.spT (.lf 15805635 20775148) (.lf 18475994 24239397)) (.spT (.lf 15697694 20636578) (.lf 18349816 24077169))) (.lf 23626200 30994581))) (.spC (.spT (.spC (.spT (.lf 15645234 20534234) (.lf 18288492 24034766)) (.spT (.lf 15505321 20389157) (.lf 18208084 23945423))) (.lf 23420706 30766932)) (.spT (.spC (.spT (.lf 15476046 20340317) (.lf 18090720 23802994)) (.spT (.lf 15332679 20134242) (.lf 17923132 23564842))) (.lf 23238444 30584670)))) (.spC (.spC (.spT (.spC (.spT (.lf 15287482 20105655) (.lf 17870299 23526142)) (.spT (.lf 15237309 20078933) (.lf 17730687 23334176))) (.lf 22988927 30278631)) (.spT (.spC (.spT (.lf 15146163 19960530) (.lf 17705104 23349397)) (.spT (.lf 15050067 19903858) (.lf 17592773 23202503))) (.lf 22765299 30010278))) (.spC (.spT (.spC (.spT (.lf 14920185 19704676) (.lf 17520952 23126737)) (.spT (.lf 14871756 19679328) (.lf 17384336 22938891))) (.lf 22609193 29875928)) (.spT (.spC (.spT (.lf 14768234 19532022) (.lf 17342513 22919232)) (.spT (.lf 14643178 19342655) (.lf 17274901 22851620))) (.lf 27536580 36485880))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14653550 19428077) (.lf 17207839 22788983)) (.spT (.lf 14547005 19277349) (.lf 17082721 22613818))) (.lf 27315011 36231269)) (.spT (.spC (.spT (.lf 14469147 19183507) (.lf 16991292 22502119)) (.spT (.lf 14433908 19175037) (.lf 16949911 22485566))) (.lf 27188689 36091464))) (.spC (.spT (.spC (.spT (.lf 14294627 18959892) (.lf 16863707 22385333)) (.spT (.lf 14263000 18950436) (.lf 16749211 22221766))) (.lf 27003830 35894592)) (.spT (.spC (.spT (.lf 14241721 18960307) (.lf 16724223 22226757)) (.spT (.lf 14131320 18807366) (.lf 16594578 22048495))) (.lf 26754523 35586986)))) (.spC (.spC (.spT (.spC (.spT (.lf 14059781 18713081) (.lf 16586654 22082245)) (.spT (.lf 13964322 18583121) (.lf 16474039 21929410))) (.lf 26560185 35369560)) (.spT (.spC (.spT (.lf 13916277 18540917) (.lf 16417359 21875693)) (.spT (.lf 13835211 18432829) (.lf 16321724 21748179))) (.lf 26314616 35056096))) (.spC (.spT (.spC (.spT (.lf 13790276 18404622) (.lf 16194085 21567529)) (.spT (.lf 13697249 18262291) (.lf 16233776 21686603))) (.lf 26211219 34997798)) (.spT (.spC (.spT (.lf 13627209 18184288) (.lf 16076338 21449794)) (.spT (.lf 13551164 18077702) (.lf 16060639 21465493))) (.lf 25918995 34604735)))))) = true) :=
  ⟨c4_B5_sub_45, c4_B5_sub_46, c4_B5_sub_47, c4_B5_sub_48, c4_B5_bot_s1_0, c4_B5_sub_50⟩
