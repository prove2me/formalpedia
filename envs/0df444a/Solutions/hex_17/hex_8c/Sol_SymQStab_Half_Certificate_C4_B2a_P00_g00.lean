-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:07.088184+00:00
-- url     : https://prove2.me/submissions/b0d7d88e-50c0-4b7a-9e86-19c46475257e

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

theorem c4_B2a_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_1_p0 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 16551938 19703003) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p1 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 15888457 18932687) (.spC (.lf 15578135 18560301) (.spC (.lf 15395579 18377745) (.spC (.spT (.lf 12641993 12641993) (.lf 15380515 18317547)) (.spT (.lf 12566590 12566590) (.lf 15320493 18242520)))))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p2 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12492527 12492527) (.lf 15251421 18166159)) (.spT (.lf 12419770 12419770) (.lf 15191961 18084401))) (.spC (.spT (.lf 12348283 12348283) (.lf 15117781 18010279)) (.spT (.lf 12278034 12278034) (.lf 15058900 17936678)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p3 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12208991 12208991) (.lf 14993225 17856281)) (.spT (.lf 12141124 12141124) (.lf 14927497 17775947))) (.spC (.spT (.lf 12074401 12074401) (.lf 14869300 17710504)) (.spT (.lf 12008796 12008796) (.lf 14811330 17630795)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p4 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11944279 11944279) (.lf 14752652 17571939)) (.spT (.lf 11880824 11880824) (.lf 14695136 17500045))) (.spC (.spT (.lf 11818406 11818406) (.lf 14637845 17428431)) (.spT (.lf 11756998 11756998) (.lf 14580777 17357096)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p5 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11696577 11696577) (.lf 14531006 17300219)) (.spT (.lf 11637118 11637118) (.lf 14474383 17236517))) (.spC (.spT (.lf 11578600 11578600) (.lf 14418000 17166061)) (.spT (.lf 11520999 11520999) (.lf 14368792 17102794)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p6 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 31863341 38133500) (.spC (.lf 30618679 36639905) (.spC (.lf 30110361 36041884) (.spC (.lf 29904529 35777243) (.lf 29904529 35777243))))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p7 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 54720217 65964501) (.spC (.lf 53544588 64468245) (.spC (.lf 53021691 63840769) (.spC (.lf 52762796 63581874) (.lf 52762796 63581874))))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p8 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 99935220 122239289) (.spC (.lf 98764104 120872987) (.spC (.lf 98378307 120294291) (.lf 98378307 120294291)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p9 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 188852714 237618958) (.spC (.lf 187746155 236143546) (.lf 187746155 236143546))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p10 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 359964353 479143107) (.lf 359964353 479143107)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p11 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 677910458 1009066717) (.lf 677910458 1009066717)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_1_p12 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1236473552 2270181344) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_1 :
    evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16551938 19703003) (.spC (.spC (.lf 15888457 18932687) (.spC (.lf 15578135 18560301) (.spC (.lf 15395579 18377745) (.spC (.spT (.lf 12641993 12641993) (.lf 15380515 18317547)) (.spT (.lf 12566590 12566590) (.lf 15320493 18242520)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12492527 12492527) (.lf 15251421 18166159)) (.spT (.lf 12419770 12419770) (.lf 15191961 18084401))) (.spC (.spT (.lf 12348283 12348283) (.lf 15117781 18010279)) (.spT (.lf 12278034 12278034) (.lf 15058900 17936678)))) (.spC (.spC (.spT (.lf 12208991 12208991) (.lf 14993225 17856281)) (.spT (.lf 12141124 12141124) (.lf 14927497 17775947))) (.spC (.spT (.lf 12074401 12074401) (.lf 14869300 17710504)) (.spT (.lf 12008796 12008796) (.lf 14811330 17630795))))) (.spC (.spC (.spC (.spT (.lf 11944279 11944279) (.lf 14752652 17571939)) (.spT (.lf 11880824 11880824) (.lf 14695136 17500045))) (.spC (.spT (.lf 11818406 11818406) (.lf 14637845 17428431)) (.spT (.lf 11756998 11756998) (.lf 14580777 17357096)))) (.spC (.spC (.spT (.lf 11696577 11696577) (.lf 14531006 17300219)) (.spT (.lf 11637118 11637118) (.lf 14474383 17236517))) (.spC (.spT (.lf 11578600 11578600) (.lf 14418000 17166061)) (.spT (.lf 11520999 11520999) (.lf 14368792 17102794)))))))) (.spC (.lf 31863341 38133500) (.spC (.lf 30618679 36639905) (.spC (.lf 30110361 36041884) (.spC (.lf 29904529 35777243) (.lf 29904529 35777243)))))) (.spC (.lf 54720217 65964501) (.spC (.lf 53544588 64468245) (.spC (.lf 53021691 63840769) (.spC (.lf 52762796 63581874) (.lf 52762796 63581874)))))) (.spC (.lf 99935220 122239289) (.spC (.lf 98764104 120872987) (.spC (.lf 98378307 120294291) (.lf 98378307 120294291))))) (.spC (.lf 188852714 237618958) (.spC (.lf 187746155 236143546) (.lf 187746155 236143546)))) (.spC (.lf 359964353 479143107) (.lf 359964353 479143107))) (.spC (.lf 677910458 1009066717) (.lf 677910458 1009066717))) (.lf 1236473552 2270181344)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B2a_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B2a_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B2a_sub_1_p2 c4_B2a_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B2a_sub_1_p4 c4_B2a_sub_1_p5)))) c4_B2a_sub_1_p6) c4_B2a_sub_1_p7) c4_B2a_sub_1_p8) c4_B2a_sub_1_p9) c4_B2a_sub_1_p10) c4_B2a_sub_1_p11) c4_B2a_sub_1_p12)

theorem c4_B2a_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B2a_sub_3_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spC (.lf 17051600 20328791) (.lf 17051600 20328791)) (.lf 17018361 20229074)) (.spC (.lf 24672552 29430389) (.lf 24672552 29430389))) (.spT (.lf 18418729 18418729) (.lf 20643074 24607347))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_3_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 18206496 18206496) (.lf 20441475 24385824)) (.spT (.lf 18001039 18001039) (.lf 20282706 24147671))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_3_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 17802038 17802038) (.lf 20086190 23930283)) (.spT (.lf 17609195 17609195) (.lf 19929877 23715353))) (.spC (.spT (.lf 15896640 18871962) (.lf 19755048 23502051)) (.spT (.lf 15757602 18720476) (.lf 19582263 23310069)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_3_p3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15638846 18549291) (.lf 19434683 23104295)) (.spT (.lf 15517143 18395685) (.lf 19283440 22915241))) (.spC (.spT (.lf 15246904 18112549) (.lf 19133370 22746412)) (.spT (.lf 15128251 17962488) (.lf 18984472 22560290)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_3_p4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15024782 17827109) (.lf 15024782 17827109)) (.lf 18854628 22393464)) (.spT (.spC (.lf 14915058 17686046) (.lf 14915058 17686046)) (.lf 18716936 22219054))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_3_p5 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14675513 17414563) (.lf 14675513 17414563)) (.lf 18598670 22064231)) (.spT (.spC (.lf 14568445 17285657) (.spT (.lf 13817662 13817662) (.lf 14575558 17271430))) (.lf 18462979 21901402))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17051600 20328791) (.lf 17051600 20328791)) (.lf 17018361 20229074)) (.spC (.lf 24672552 29430389) (.lf 24672552 29430389))) (.spT (.lf 18418729 18418729) (.lf 20643074 24607347))) (.spC (.spT (.lf 18206496 18206496) (.lf 20441475 24385824)) (.spT (.lf 18001039 18001039) (.lf 20282706 24147671)))) (.spC (.spC (.spT (.lf 17802038 17802038) (.lf 20086190 23930283)) (.spT (.lf 17609195 17609195) (.lf 19929877 23715353))) (.spC (.spT (.lf 15896640 18871962) (.lf 19755048 23502051)) (.spT (.lf 15757602 18720476) (.lf 19582263 23310069))))) (.spC (.spC (.spC (.spT (.lf 15638846 18549291) (.lf 19434683 23104295)) (.spT (.lf 15517143 18395685) (.lf 19283440 22915241))) (.spC (.spT (.lf 15246904 18112549) (.lf 19133370 22746412)) (.spT (.lf 15128251 17962488) (.lf 18984472 22560290)))) (.spC (.spC (.spT (.spC (.lf 15024782 17827109) (.lf 15024782 17827109)) (.lf 18854628 22393464)) (.spT (.spC (.lf 14915058 17686046) (.lf 14915058 17686046)) (.lf 18716936 22219054))) (.spC (.spT (.spC (.lf 14675513 17414563) (.lf 14675513 17414563)) (.lf 18598670 22064231)) (.spT (.spC (.lf 14568445 17285657) (.spT (.lf 13817662 13817662) (.lf 14575558 17271430))) (.lf 18462979 21901402)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207985572518733706566156943360, 0, true⟩) (by decide +kernel) c4_B2a_sub_3_p0 c4_B2a_sub_3_p1) c4_B2a_sub_3_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B2a_sub_3_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208043600958075208766542839808, 0, true⟩) (by decide +kernel) c4_B2a_sub_3_p4 c4_B2a_sub_3_p5)))

private theorem c4_B2a_sub_4_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13747013 13747013) (.lf 14515129 17198982)) (.spT (.lf 13677287 13677287) (.lf 14451528 17114181))) (.lf 18341676 21756134)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩ ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13608463 13608463) (.lf 14388216 17041360)) (.spT (.lf 13540526 13540526) (.lf 14318030 16957136))) (.lf 18216781 21595555)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩ ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13473457 13473457) (.lf 14269164 16885426)) (.spT (.lf 13407240 13407240) (.lf 14213371 16815684))) (.lf 18101371 21453581)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13341860 13341860) (.lf 14148295 16744022)) (.spT (.lf 13277299 13277299) (.lf 14093404 16675408))) (.lf 17986861 21312645)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13213543 13213543) (.lf 14045532 16619710)) (.spT (.lf 13150577 13150577) (.lf 13977350 16537891))) (.lf 17873553 21173189)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p5 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩ ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13088386 13088386) (.lf 13929579 16468703)) (.spT (.lf 13026956 13026956) (.lf 13868603 16400952))) (.lf 17760484 21034028)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p6 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩ ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12966273 12966273) (.lf 13821255 16338780)) (.spT (.lf 12906323 12906323) (.lf 13767371 16271425))) (.lf 17656721 20904375)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p7 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12847094 12847094) (.lf 13707027 16203029)) (.spT (.lf 12788571 12788571) (.lf 13660154 16142764))) (.lf 17553566 20775431)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p8 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12730743 12730743) (.lf 13604951 16073548)) (.spT (.lf 12673597 12673597) (.lf 13551962 16013936))) (.lf 17450721 20655907)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p9 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩ ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12617121 12617121) (.lf 13496734 15964013)) (.spT (.lf 12561303 12561303) (.lf 13457423 15898495))) (.lf 17348670 20519839)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p10 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩ ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12506132 12506132) (.lf 13404956 15828902)) (.spT (.lf 12451597 12451597) (.lf 13352797 15770223))) (.lf 17264222 20401671)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p11 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12397687 12397687) (.lf 13300714 15709792)) (.spT (.lf 12344390 12344390) (.lf 13261823 15657937))) (.lf 17163360 20283999)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p12 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12291698 12291698) (.lf 13210550 15597803)) (.spT (.lf 12239598 12239598) (.lf 13171847 15539749))) (.lf 17080307 20184344)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p13 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩ ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12188082 12188082) (.lf 13130931 15484133)) (.spT (.lf 12137139 12137139) (.lf 13073452 15426653))) (.lf 16997150 20067925)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p14 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩ ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12086760 12086760) (.lf 13044027 15382785)) (.spT (.lf 12036936 12036936) (.lf 12980211 15318969))) (.lf 16898009 19952281)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_4_p15 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11987658 11987658) (.lf 12946494 15268067)) (.spT (.lf 11938916 11938916) (.lf 12902265 15211201))) (.lf 16815660 19853462)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13747013 13747013) (.lf 14515129 17198982)) (.spT (.lf 13677287 13677287) (.lf 14451528 17114181))) (.lf 18341676 21756134)) (.spT (.spC (.spT (.lf 13608463 13608463) (.lf 14388216 17041360)) (.spT (.lf 13540526 13540526) (.lf 14318030 16957136))) (.lf 18216781 21595555))) (.spC (.spT (.spC (.spT (.lf 13473457 13473457) (.lf 14269164 16885426)) (.spT (.lf 13407240 13407240) (.lf 14213371 16815684))) (.lf 18101371 21453581)) (.spT (.spC (.spT (.lf 13341860 13341860) (.lf 14148295 16744022)) (.spT (.lf 13277299 13277299) (.lf 14093404 16675408))) (.lf 17986861 21312645)))) (.spC (.spC (.spT (.spC (.spT (.lf 13213543 13213543) (.lf 14045532 16619710)) (.spT (.lf 13150577 13150577) (.lf 13977350 16537891))) (.lf 17873553 21173189)) (.spT (.spC (.spT (.lf 13088386 13088386) (.lf 13929579 16468703)) (.spT (.lf 13026956 13026956) (.lf 13868603 16400952))) (.lf 17760484 21034028))) (.spC (.spT (.spC (.spT (.lf 12966273 12966273) (.lf 13821255 16338780)) (.spT (.lf 12906323 12906323) (.lf 13767371 16271425))) (.lf 17656721 20904375)) (.spT (.spC (.spT (.lf 12847094 12847094) (.lf 13707027 16203029)) (.spT (.lf 12788571 12788571) (.lf 13660154 16142764))) (.lf 17553566 20775431))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12730743 12730743) (.lf 13604951 16073548)) (.spT (.lf 12673597 12673597) (.lf 13551962 16013936))) (.lf 17450721 20655907)) (.spT (.spC (.spT (.lf 12617121 12617121) (.lf 13496734 15964013)) (.spT (.lf 12561303 12561303) (.lf 13457423 15898495))) (.lf 17348670 20519839))) (.spC (.spT (.spC (.spT (.lf 12506132 12506132) (.lf 13404956 15828902)) (.spT (.lf 12451597 12451597) (.lf 13352797 15770223))) (.lf 17264222 20401671)) (.spT (.spC (.spT (.lf 12397687 12397687) (.lf 13300714 15709792)) (.spT (.lf 12344390 12344390) (.lf 13261823 15657937))) (.lf 17163360 20283999)))) (.spC (.spC (.spT (.spC (.spT (.lf 12291698 12291698) (.lf 13210550 15597803)) (.spT (.lf 12239598 12239598) (.lf 13171847 15539749))) (.lf 17080307 20184344)) (.spT (.spC (.spT (.lf 12188082 12188082) (.lf 13130931 15484133)) (.spT (.lf 12137139 12137139) (.lf 13073452 15426653))) (.lf 16997150 20067925))) (.spC (.spT (.spC (.spT (.lf 12086760 12086760) (.lf 13044027 15382785)) (.spT (.lf 12036936 12036936) (.lf 12980211 15318969))) (.lf 16898009 19952281)) (.spT (.spC (.spT (.lf 11987658 11987658) (.lf 12946494 15268067)) (.spT (.lf 11938916 11938916) (.lf 12902265 15211201))) (.lf 16815660 19853462)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208062943771189042833338138624, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208058108067910584316639313920, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p0 c4_B2a_sub_4_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208067779474467501350036963328, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p2 c4_B2a_sub_4_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208082286584302876900133437440, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208077450881024418383434612736, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p4 c4_B2a_sub_4_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208087122287581335416832262144, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p6 c4_B2a_sub_4_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208101629397416710966928736256, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208096793694138252450229911552, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p8 c4_B2a_sub_4_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208106465100695169483627560960, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p10 c4_B2a_sub_4_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208120972210530545033724035072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208116136507252086517025210368, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p12 c4_B2a_sub_4_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208125807913809003550422859776, 0, true⟩) (by decide +kernel) c4_B2a_sub_4_p14 c4_B2a_sub_4_p15))))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 16551938 19703003) (.spC (.spC (.lf 15888457 18932687) (.spC (.lf 15578135 18560301) (.spC (.lf 15395579 18377745) (.spC (.spT (.lf 12641993 12641993) (.lf 15380515 18317547)) (.spT (.lf 12566590 12566590) (.lf 15320493 18242520)))))) (.spC (.spC (.spC (.spC (.spT (.lf 12492527 12492527) (.lf 15251421 18166159)) (.spT (.lf 12419770 12419770) (.lf 15191961 18084401))) (.spC (.spT (.lf 12348283 12348283) (.lf 15117781 18010279)) (.spT (.lf 12278034 12278034) (.lf 15058900 17936678)))) (.spC (.spC (.spT (.lf 12208991 12208991) (.lf 14993225 17856281)) (.spT (.lf 12141124 12141124) (.lf 14927497 17775947))) (.spC (.spT (.lf 12074401 12074401) (.lf 14869300 17710504)) (.spT (.lf 12008796 12008796) (.lf 14811330 17630795))))) (.spC (.spC (.spC (.spT (.lf 11944279 11944279) (.lf 14752652 17571939)) (.spT (.lf 11880824 11880824) (.lf 14695136 17500045))) (.spC (.spT (.lf 11818406 11818406) (.lf 14637845 17428431)) (.spT (.lf 11756998 11756998) (.lf 14580777 17357096)))) (.spC (.spC (.spT (.lf 11696577 11696577) (.lf 14531006 17300219)) (.spT (.lf 11637118 11637118) (.lf 14474383 17236517))) (.spC (.spT (.lf 11578600 11578600) (.lf 14418000 17166061)) (.spT (.lf 11520999 11520999) (.lf 14368792 17102794)))))))) (.spC (.lf 31863341 38133500) (.spC (.lf 30618679 36639905) (.spC (.lf 30110361 36041884) (.spC (.lf 29904529 35777243) (.lf 29904529 35777243)))))) (.spC (.lf 54720217 65964501) (.spC (.lf 53544588 64468245) (.spC (.lf 53021691 63840769) (.spC (.lf 52762796 63581874) (.lf 52762796 63581874)))))) (.spC (.lf 99935220 122239289) (.spC (.lf 98764104 120872987) (.spC (.lf 98378307 120294291) (.lf 98378307 120294291))))) (.spC (.lf 188852714 237618958) (.spC (.lf 187746155 236143546) (.lf 187746155 236143546)))) (.spC (.lf 359964353 479143107) (.lf 359964353 479143107))) (.spC (.lf 677910458 1009066717) (.lf 677910458 1009066717))) (.lf 1236473552 2270181344)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.lf 17051600 20328791) (.lf 17051600 20328791)) (.lf 17018361 20229074)) (.spC (.lf 24672552 29430389) (.lf 24672552 29430389))) (.spT (.lf 18418729 18418729) (.lf 20643074 24607347))) (.spC (.spT (.lf 18206496 18206496) (.lf 20441475 24385824)) (.spT (.lf 18001039 18001039) (.lf 20282706 24147671)))) (.spC (.spC (.spT (.lf 17802038 17802038) (.lf 20086190 23930283)) (.spT (.lf 17609195 17609195) (.lf 19929877 23715353))) (.spC (.spT (.lf 15896640 18871962) (.lf 19755048 23502051)) (.spT (.lf 15757602 18720476) (.lf 19582263 23310069))))) (.spC (.spC (.spC (.spT (.lf 15638846 18549291) (.lf 19434683 23104295)) (.spT (.lf 15517143 18395685) (.lf 19283440 22915241))) (.spC (.spT (.lf 15246904 18112549) (.lf 19133370 22746412)) (.spT (.lf 15128251 17962488) (.lf 18984472 22560290)))) (.spC (.spC (.spT (.spC (.lf 15024782 17827109) (.lf 15024782 17827109)) (.lf 18854628 22393464)) (.spT (.spC (.lf 14915058 17686046) (.lf 14915058 17686046)) (.lf 18716936 22219054))) (.spC (.spT (.spC (.lf 14675513 17414563) (.lf 14675513 17414563)) (.lf 18598670 22064231)) (.spT (.spC (.lf 14568445 17285657) (.spT (.lf 13817662 13817662) (.lf 14575558 17271430))) (.lf 18462979 21901402)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13747013 13747013) (.lf 14515129 17198982)) (.spT (.lf 13677287 13677287) (.lf 14451528 17114181))) (.lf 18341676 21756134)) (.spT (.spC (.spT (.lf 13608463 13608463) (.lf 14388216 17041360)) (.spT (.lf 13540526 13540526) (.lf 14318030 16957136))) (.lf 18216781 21595555))) (.spC (.spT (.spC (.spT (.lf 13473457 13473457) (.lf 14269164 16885426)) (.spT (.lf 13407240 13407240) (.lf 14213371 16815684))) (.lf 18101371 21453581)) (.spT (.spC (.spT (.lf 13341860 13341860) (.lf 14148295 16744022)) (.spT (.lf 13277299 13277299) (.lf 14093404 16675408))) (.lf 17986861 21312645)))) (.spC (.spC (.spT (.spC (.spT (.lf 13213543 13213543) (.lf 14045532 16619710)) (.spT (.lf 13150577 13150577) (.lf 13977350 16537891))) (.lf 17873553 21173189)) (.spT (.spC (.spT (.lf 13088386 13088386) (.lf 13929579 16468703)) (.spT (.lf 13026956 13026956) (.lf 13868603 16400952))) (.lf 17760484 21034028))) (.spC (.spT (.spC (.spT (.lf 12966273 12966273) (.lf 13821255 16338780)) (.spT (.lf 12906323 12906323) (.lf 13767371 16271425))) (.lf 17656721 20904375)) (.spT (.spC (.spT (.lf 12847094 12847094) (.lf 13707027 16203029)) (.spT (.lf 12788571 12788571) (.lf 13660154 16142764))) (.lf 17553566 20775431))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12730743 12730743) (.lf 13604951 16073548)) (.spT (.lf 12673597 12673597) (.lf 13551962 16013936))) (.lf 17450721 20655907)) (.spT (.spC (.spT (.lf 12617121 12617121) (.lf 13496734 15964013)) (.spT (.lf 12561303 12561303) (.lf 13457423 15898495))) (.lf 17348670 20519839))) (.spC (.spT (.spC (.spT (.lf 12506132 12506132) (.lf 13404956 15828902)) (.spT (.lf 12451597 12451597) (.lf 13352797 15770223))) (.lf 17264222 20401671)) (.spT (.spC (.spT (.lf 12397687 12397687) (.lf 13300714 15709792)) (.spT (.lf 12344390 12344390) (.lf 13261823 15657937))) (.lf 17163360 20283999)))) (.spC (.spC (.spT (.spC (.spT (.lf 12291698 12291698) (.lf 13210550 15597803)) (.spT (.lf 12239598 12239598) (.lf 13171847 15539749))) (.lf 17080307 20184344)) (.spT (.spC (.spT (.lf 12188082 12188082) (.lf 13130931 15484133)) (.spT (.lf 12137139 12137139) (.lf 13073452 15426653))) (.lf 16997150 20067925))) (.spC (.spT (.spC (.spT (.lf 12086760 12086760) (.lf 13044027 15382785)) (.spT (.lf 12036936 12036936) (.lf 12980211 15318969))) (.lf 16898009 19952281)) (.spT (.spC (.spT (.lf 11987658 11987658) (.lf 12946494 15268067)) (.spT (.lf 11938916 11938916) (.lf 12902265 15211201))) (.lf 16815660 19853462)))))) = true) :=
  ⟨c4_B2a_bot_s0_0, c4_B2a_sub_1, c4_B2a_bot_s0_1, c4_B2a_sub_3, c4_B2a_sub_4⟩
