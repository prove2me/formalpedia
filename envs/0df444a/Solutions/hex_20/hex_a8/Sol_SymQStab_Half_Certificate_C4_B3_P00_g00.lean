-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:27:54.320811+00:00
-- url     : https://prove2.me/submissions/29bb0053-25cf-447a-b2fd-47875b7d01ad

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

theorem c4_B3_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B3_sub_1_p0 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 15912431 21319744) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p1 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 15242291 20448562) (.spC (.lf 14944590 20031781) (.spC (.lf 14827835 19856649) (.spC (.spT (.lf 13001797 13001797) (.lf 14798761 19827519)) (.spT (.lf 12924248 12924248) (.lf 14741066 19740976)))))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p2 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12848078 12848078) (.lf 14673095 19647475)) (.spT (.lf 12773249 12773249) (.lf 14615946 19561751))) (.spC (.spT (.lf 12699728 12699728) (.lf 14544732 19476360)) (.spT (.lf 12627480 12627480) (.lf 14488027 19398392)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p3 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12556472 12556472) (.lf 14430655 19319976)) (.spT (.lf 12486673 12486673) (.lf 14360331 19235586))) (.spC (.spT (.lf 12418051 12418051) (.lf 14304617 19151961)) (.spT (.lf 12350579 12350579) (.lf 14262750 19082182)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p4 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12284226 12284226) (.lf 14194475 19006846)) (.spT (.lf 12218965 12218965) (.lf 14139136 18930754))) (.spC (.spT (.lf 12154770 12154770) (.lf 14083985 18861742)) (.spT (.lf 12091614 12091614) (.lf 14029024 18779299)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p5 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12029473 12029473) (.lf 13974805 18711499)) (.spT (.lf 11968323 11968323) (.lf 13933903 18643330))) (.spC (.spT (.lf 11908139 11908139) (.lf 13879579 18582216)) (.spT (.lf 11848899 11848899) (.lf 13825468 18501048)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p6 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 30661666 41274644) (.spC (.lf 29463945 39597834) (.spC (.lf 29003571 39022367) (.spC (.lf 28776980 38682481) (.lf 28776980 38682481))))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p7 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 52675118 71383867) (.spC (.lf 51440545 69737770) (.spC (.lf 51038666 69134951) (.spC (.lf 50839296 68835896) (.lf 50839296 68835896))))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p8 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 96320965 132343893) (.spC (.lf 95192204 130838878) (.spC (.lf 94634437 130095189) (.lf 94634437 130095189)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p9 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 182088431 257266462) (.spC (.lf 181021507 255843896) (.lf 181021507 255843896))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p10 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 347526451 519208680) (.lf 347526451 519208680)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p11 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 656894151 1093315375) (.lf 656894151 1093315375)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_1_p12 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1200517074 2432110202) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_1 :
    evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 15912431 21319744) (.spC (.spC (.lf 15242291 20448562) (.spC (.lf 14944590 20031781) (.spC (.lf 14827835 19856649) (.spC (.spT (.lf 13001797 13001797) (.lf 14798761 19827519)) (.spT (.lf 12924248 12924248) (.lf 14741066 19740976)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12848078 12848078) (.lf 14673095 19647475)) (.spT (.lf 12773249 12773249) (.lf 14615946 19561751))) (.spC (.spT (.lf 12699728 12699728) (.lf 14544732 19476360)) (.spT (.lf 12627480 12627480) (.lf 14488027 19398392)))) (.spC (.spC (.spT (.lf 12556472 12556472) (.lf 14430655 19319976)) (.spT (.lf 12486673 12486673) (.lf 14360331 19235586))) (.spC (.spT (.lf 12418051 12418051) (.lf 14304617 19151961)) (.spT (.lf 12350579 12350579) (.lf 14262750 19082182))))) (.spC (.spC (.spC (.spT (.lf 12284226 12284226) (.lf 14194475 19006846)) (.spT (.lf 12218965 12218965) (.lf 14139136 18930754))) (.spC (.spT (.lf 12154770 12154770) (.lf 14083985 18861742)) (.spT (.lf 12091614 12091614) (.lf 14029024 18779299)))) (.spC (.spC (.spT (.lf 12029473 12029473) (.lf 13974805 18711499)) (.spT (.lf 11968323 11968323) (.lf 13933903 18643330))) (.spC (.spT (.lf 11908139 11908139) (.lf 13879579 18582216)) (.spT (.lf 11848899 11848899) (.lf 13825468 18501048)))))))) (.spC (.lf 30661666 41274644) (.spC (.lf 29463945 39597834) (.spC (.lf 29003571 39022367) (.spC (.lf 28776980 38682481) (.lf 28776980 38682481)))))) (.spC (.lf 52675118 71383867) (.spC (.lf 51440545 69737770) (.spC (.lf 51038666 69134951) (.spC (.lf 50839296 68835896) (.lf 50839296 68835896)))))) (.spC (.lf 96320965 132343893) (.spC (.lf 95192204 130838878) (.spC (.lf 94634437 130095189) (.lf 94634437 130095189))))) (.spC (.lf 182088431 257266462) (.spC (.lf 181021507 255843896) (.lf 181021507 255843896)))) (.spC (.lf 347526451 519208680) (.lf 347526451 519208680))) (.spC (.lf 656894151 1093315375) (.lf 656894151 1093315375))) (.lf 1200517074 2432110202)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B3_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B3_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B3_sub_1_p2 c4_B3_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B3_sub_1_p4 c4_B3_sub_1_p5)))) c4_B3_sub_1_p6) c4_B3_sub_1_p7) c4_B3_sub_1_p8) c4_B3_sub_1_p9) c4_B3_sub_1_p10) c4_B3_sub_1_p11) c4_B3_sub_1_p12)

theorem c4_B3_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B3_sub_3_p0 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16371953 21914634) (.lf 23735415 31863141)) (.spT (.lf 18942945 18942945) (.lf 19858609 26615783))) (.spC (.spT (.lf 18724672 18724672) (.lf 19666547 26346294)) (.spT (.lf 18513367 18513367) (.lf 19513500 26116723)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p1 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 18308703 18308703) (.lf 19340686 25869430)) (.spT (.lf 18110371 18110371) (.lf 19171196 25643444))) (.spC (.spT (.lf 15307696 20423180) (.lf 19023156 25401897)) (.spT (.lf 15173679 20263213) (.lf 18856611 25198342)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p2 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15060501 20011714) (.lf 18715963 24983142)) (.spT (.lf 14885238 19845136) (.lf 18588395 24782679))) (.spC (.spT (.lf 14697798 19541215) (.lf 18444296 24584578)) (.spT (.lf 14583419 19383102) (.lf 18300761 24387216)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p3 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14483208 19219995) (.lf 18175006 24189723)) (.spT (.lf 14229719 19082004) (.lf 18033704 24013095))) (.spC (.spT (.lf 14132539 18799984) (.lf 17910545 23837325)) (.spT (.lf 14036306 18660058) (.lf 17788586 23663098)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p4 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13951707 18520111) (.lf 17681371 23492997)) (.spT (.lf 13856705 18381976) (.lf 17560973 23320999))) (.spC (.spT (.lf 13762650 18262236) (.lf 17441774 23167735)) (.spT (.lf 13614433 18061691) (.lf 17339776 23006237)))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p5 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 13467377 17880489) (.lf 13467377 17880489)) (.lf 17238243 22863418)) (.spT (.spC (.lf 13382141 17752568) (.lf 13382141 17752568)) (.lf 17129140 22703960))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p6 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 13310513 17637391) (.lf 13271518 17559399)) (.lf 17037457 22562281)) (.spT (.spC (.spT (.lf 13212735 13212735) (.lf 13219903 17494780)) (.spT (.lf 13152547 13152547) (.lf 13168212 17417244))) (.lf 16938017 22429693))) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p7 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.lf 13025363 17283648) (.spT (.lf 13034301 13034301) (.lf 13076243 17283648))) (.lf 16840873 22283282)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p8 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12976217 12976217) (.lf 13025140 17206963)) (.spT (.lf 12918811 12918811) (.lf 12974557 17143734))) (.lf 16742485 22152097)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p9 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12862070 12862070) (.lf 12930419 17086804)) (.spT (.lf 12805983 12805983) (.lf 12886417 17017657))) (.lf 16644971 22021993)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p10 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12750538 12750538) (.lf 12839414 16955858)) (.spT (.lf 12695725 12695725) (.lf 12788865 16898990))) (.lf 16563855 21892208)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p11 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12641532 12641532) (.lf 12744923 16829305)) (.spT (.lf 12587950 12587950) (.lf 12694648 16753892))) (.lf 16474385 21770414)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p12 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12534967 12534967) (.lf 12662021 16703893)) (.spT (.lf 12482575 12482575) (.lf 12625248 16642606))) (.lf 16394061 21649929)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p13 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12430762 12430762) (.lf 12569828 16578228)) (.spT (.lf 12379520 12379520) (.lf 12533253 16529460))) (.lf 16306267 21522159)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_3_p14 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12328839 12328839) (.lf 12496499 16466889)) (.spT (.lf 12278710 12278710) (.lf 12447969 16418359))) (.lf 16226879 21411016)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_3 :
    evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 16371953 21914634) (.lf 23735415 31863141)) (.spT (.lf 18942945 18942945) (.lf 19858609 26615783))) (.spC (.spT (.lf 18724672 18724672) (.lf 19666547 26346294)) (.spT (.lf 18513367 18513367) (.lf 19513500 26116723)))) (.spC (.spC (.spT (.lf 18308703 18308703) (.lf 19340686 25869430)) (.spT (.lf 18110371 18110371) (.lf 19171196 25643444))) (.spC (.spT (.lf 15307696 20423180) (.lf 19023156 25401897)) (.spT (.lf 15173679 20263213) (.lf 18856611 25198342))))) (.spC (.spC (.spC (.spT (.lf 15060501 20011714) (.lf 18715963 24983142)) (.spT (.lf 14885238 19845136) (.lf 18588395 24782679))) (.spC (.spT (.lf 14697798 19541215) (.lf 18444296 24584578)) (.spT (.lf 14583419 19383102) (.lf 18300761 24387216)))) (.spC (.spC (.spT (.lf 14483208 19219995) (.lf 18175006 24189723)) (.spT (.lf 14229719 19082004) (.lf 18033704 24013095))) (.spC (.spT (.lf 14132539 18799984) (.lf 17910545 23837325)) (.spT (.lf 14036306 18660058) (.lf 17788586 23663098)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13951707 18520111) (.lf 17681371 23492997)) (.spT (.lf 13856705 18381976) (.lf 17560973 23320999))) (.spC (.spT (.lf 13762650 18262236) (.lf 17441774 23167735)) (.spT (.lf 13614433 18061691) (.lf 17339776 23006237)))) (.spC (.spC (.spT (.spC (.lf 13467377 17880489) (.lf 13467377 17880489)) (.lf 17238243 22863418)) (.spT (.spC (.lf 13382141 17752568) (.lf 13382141 17752568)) (.lf 17129140 22703960))) (.spC (.spT (.spC (.lf 13310513 17637391) (.lf 13271518 17559399)) (.lf 17037457 22562281)) (.spT (.spC (.spT (.lf 13212735 13212735) (.lf 13219903 17494780)) (.spT (.lf 13152547 13152547) (.lf 13168212 17417244))) (.lf 16938017 22429693))))) (.spC (.spC (.spC (.spT (.spC (.lf 13025363 17283648) (.spT (.lf 13034301 13034301) (.lf 13076243 17283648))) (.lf 16840873 22283282)) (.spT (.spC (.spT (.lf 12976217 12976217) (.lf 13025140 17206963)) (.spT (.lf 12918811 12918811) (.lf 12974557 17143734))) (.lf 16742485 22152097))) (.spC (.spT (.spC (.spT (.lf 12862070 12862070) (.lf 12930419 17086804)) (.spT (.lf 12805983 12805983) (.lf 12886417 17017657))) (.lf 16644971 22021993)) (.spT (.spC (.spT (.lf 12750538 12750538) (.lf 12839414 16955858)) (.spT (.lf 12695725 12695725) (.lf 12788865 16898990))) (.lf 16563855 21892208)))) (.spC (.spC (.spT (.spC (.spT (.lf 12641532 12641532) (.lf 12744923 16829305)) (.spT (.lf 12587950 12587950) (.lf 12694648 16753892))) (.lf 16474385 21770414)) (.spT (.spC (.spT (.lf 12534967 12534967) (.lf 12662021 16703893)) (.spT (.lf 12482575 12482575) (.lf 12625248 16642606))) (.lf 16394061 21649929))) (.spC (.spT (.spC (.spT (.lf 12430762 12430762) (.lf 12569828 16578228)) (.spT (.lf 12379520 12379520) (.lf 12533253 16529460))) (.lf 16306267 21522159)) (.spT (.spC (.spT (.lf 12328839 12328839) (.lf 12496499 16466889)) (.spT (.lf 12278710 12278710) (.lf 12447969 16418359))) (.lf 16226879 21411016))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p0 c4_B3_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p2 c4_B3_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p4 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p5 c4_B3_sub_3_p6)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p7 c4_B3_sub_3_p8) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p9 c4_B3_sub_3_p10)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p11 c4_B3_sub_3_p12) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B3_sub_3_p13 c4_B3_sub_3_p14)))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B3_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 15912431 21319744) (.spC (.spC (.lf 15242291 20448562) (.spC (.lf 14944590 20031781) (.spC (.lf 14827835 19856649) (.spC (.spT (.lf 13001797 13001797) (.lf 14798761 19827519)) (.spT (.lf 12924248 12924248) (.lf 14741066 19740976)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12848078 12848078) (.lf 14673095 19647475)) (.spT (.lf 12773249 12773249) (.lf 14615946 19561751))) (.spC (.spT (.lf 12699728 12699728) (.lf 14544732 19476360)) (.spT (.lf 12627480 12627480) (.lf 14488027 19398392)))) (.spC (.spC (.spT (.lf 12556472 12556472) (.lf 14430655 19319976)) (.spT (.lf 12486673 12486673) (.lf 14360331 19235586))) (.spC (.spT (.lf 12418051 12418051) (.lf 14304617 19151961)) (.spT (.lf 12350579 12350579) (.lf 14262750 19082182))))) (.spC (.spC (.spC (.spT (.lf 12284226 12284226) (.lf 14194475 19006846)) (.spT (.lf 12218965 12218965) (.lf 14139136 18930754))) (.spC (.spT (.lf 12154770 12154770) (.lf 14083985 18861742)) (.spT (.lf 12091614 12091614) (.lf 14029024 18779299)))) (.spC (.spC (.spT (.lf 12029473 12029473) (.lf 13974805 18711499)) (.spT (.lf 11968323 11968323) (.lf 13933903 18643330))) (.spC (.spT (.lf 11908139 11908139) (.lf 13879579 18582216)) (.spT (.lf 11848899 11848899) (.lf 13825468 18501048)))))))) (.spC (.lf 30661666 41274644) (.spC (.lf 29463945 39597834) (.spC (.lf 29003571 39022367) (.spC (.lf 28776980 38682481) (.lf 28776980 38682481)))))) (.spC (.lf 52675118 71383867) (.spC (.lf 51440545 69737770) (.spC (.lf 51038666 69134951) (.spC (.lf 50839296 68835896) (.lf 50839296 68835896)))))) (.spC (.lf 96320965 132343893) (.spC (.lf 95192204 130838878) (.spC (.lf 94634437 130095189) (.lf 94634437 130095189))))) (.spC (.lf 182088431 257266462) (.spC (.lf 181021507 255843896) (.lf 181021507 255843896)))) (.spC (.lf 347526451 519208680) (.lf 347526451 519208680))) (.spC (.lf 656894151 1093315375) (.lf 656894151 1093315375))) (.lf 1200517074 2432110202)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B3_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 16371953 21914634) (.lf 23735415 31863141)) (.spT (.lf 18942945 18942945) (.lf 19858609 26615783))) (.spC (.spT (.lf 18724672 18724672) (.lf 19666547 26346294)) (.spT (.lf 18513367 18513367) (.lf 19513500 26116723)))) (.spC (.spC (.spT (.lf 18308703 18308703) (.lf 19340686 25869430)) (.spT (.lf 18110371 18110371) (.lf 19171196 25643444))) (.spC (.spT (.lf 15307696 20423180) (.lf 19023156 25401897)) (.spT (.lf 15173679 20263213) (.lf 18856611 25198342))))) (.spC (.spC (.spC (.spT (.lf 15060501 20011714) (.lf 18715963 24983142)) (.spT (.lf 14885238 19845136) (.lf 18588395 24782679))) (.spC (.spT (.lf 14697798 19541215) (.lf 18444296 24584578)) (.spT (.lf 14583419 19383102) (.lf 18300761 24387216)))) (.spC (.spC (.spT (.lf 14483208 19219995) (.lf 18175006 24189723)) (.spT (.lf 14229719 19082004) (.lf 18033704 24013095))) (.spC (.spT (.lf 14132539 18799984) (.lf 17910545 23837325)) (.spT (.lf 14036306 18660058) (.lf 17788586 23663098)))))) (.spC (.spC (.spC (.spC (.spT (.lf 13951707 18520111) (.lf 17681371 23492997)) (.spT (.lf 13856705 18381976) (.lf 17560973 23320999))) (.spC (.spT (.lf 13762650 18262236) (.lf 17441774 23167735)) (.spT (.lf 13614433 18061691) (.lf 17339776 23006237)))) (.spC (.spC (.spT (.spC (.lf 13467377 17880489) (.lf 13467377 17880489)) (.lf 17238243 22863418)) (.spT (.spC (.lf 13382141 17752568) (.lf 13382141 17752568)) (.lf 17129140 22703960))) (.spC (.spT (.spC (.lf 13310513 17637391) (.lf 13271518 17559399)) (.lf 17037457 22562281)) (.spT (.spC (.spT (.lf 13212735 13212735) (.lf 13219903 17494780)) (.spT (.lf 13152547 13152547) (.lf 13168212 17417244))) (.lf 16938017 22429693))))) (.spC (.spC (.spC (.spT (.spC (.lf 13025363 17283648) (.spT (.lf 13034301 13034301) (.lf 13076243 17283648))) (.lf 16840873 22283282)) (.spT (.spC (.spT (.lf 12976217 12976217) (.lf 13025140 17206963)) (.spT (.lf 12918811 12918811) (.lf 12974557 17143734))) (.lf 16742485 22152097))) (.spC (.spT (.spC (.spT (.lf 12862070 12862070) (.lf 12930419 17086804)) (.spT (.lf 12805983 12805983) (.lf 12886417 17017657))) (.lf 16644971 22021993)) (.spT (.spC (.spT (.lf 12750538 12750538) (.lf 12839414 16955858)) (.spT (.lf 12695725 12695725) (.lf 12788865 16898990))) (.lf 16563855 21892208)))) (.spC (.spC (.spT (.spC (.spT (.lf 12641532 12641532) (.lf 12744923 16829305)) (.spT (.lf 12587950 12587950) (.lf 12694648 16753892))) (.lf 16474385 21770414)) (.spT (.spC (.spT (.lf 12534967 12534967) (.lf 12662021 16703893)) (.spT (.lf 12482575 12482575) (.lf 12625248 16642606))) (.lf 16394061 21649929))) (.spC (.spT (.spC (.spT (.lf 12430762 12430762) (.lf 12569828 16578228)) (.spT (.lf 12379520 12379520) (.lf 12533253 16529460))) (.lf 16306267 21522159)) (.spT (.spC (.spT (.lf 12328839 12328839) (.lf 12496499 16466889)) (.spT (.lf 12278710 12278710) (.lf 12447969 16418359))) (.lf 16226879 21411016))))))) = true) :=
  ⟨c4_B3_bot_s0_0, c4_B3_sub_1, c4_B3_bot_s0_1, c4_B3_sub_3⟩
