-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B8_P00_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:31:27.30125+00:00
-- url     : https://prove2.me/submissions/58ebdfce-ece3-45b7-9105-e7a2c3e84cf8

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
import Definitions.hex_f8.hex_aa.Def_YuHalf_Cert_Data_C4_B8_Base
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

theorem c4_B8_bot_s0_0 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B8_sub_1_p0 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.lf 12979801 27653934) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p1 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩ ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.lf 12433166 26506001) (.spC (.lf 12238898 26020331) (.spC (.lf 12095473 25781290) (.spC (.spT (.lf 14404486 14404486) (.lf 12071757 25721999)) (.spT (.lf 14318570 14318570) (.lf 12024693 25616106)))))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p2 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩ ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 14234182 14234182) (.lf 11969139 25495697)) (.spT (.lf 14151281 14151281) (.lf 11910867 25367498))) (.spC (.spT (.lf 14069828 14069828) (.lf 11864430 25274670)) (.spT (.lf 13989785 13989785) (.lf 11818175 25164814)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p3 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩ ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13911117 13911117) (.lf 11772097 25066876)) (.spT (.lf 13833787 13833787) (.lf 11714729 24952138))) (.spC (.spT (.lf 13757763 13757763) (.lf 11669034 24849276)) (.spT (.lf 13683011 13683011) (.lf 11623541 24752603)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p4 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩ ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13609500 13609500) (.lf 11579037 24657708)) (.spT (.lf 13537198 13537198) (.lf 11533895 24556138))) (.spC (.spT (.lf 13466078 13466078) (.lf 11488928 24466226)) (.spT (.lf 13396109 13396109) (.lf 11444137 24371045)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p5 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13327264 13327264) (.lf 11399343 24275913)) (.spT (.lf 13259516 13259516) (.lf 11360457 24187029))) (.spC (.spT (.lf 13192839 13192839) (.lf 11316204 24098535)) (.spT (.lf 8281974 17490404) (.lf 11277582 24010256)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p6 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.lf 25034312 53475314) (.spC (.lf 24056409 51323928) (.spC (.lf 23680528 50525180) (.spC (.lf 23495523 50155172) (.lf 23495523 50155172))))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p7 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩
      (.spC (.lf 43097668 92332980) (.spC (.lf 42087566 90312776) (.spC (.lf 41758757 89408551) (.spC (.lf 41595637 89041531) (.lf 41595637 89041531))))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p8 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩
      (.spC (.lf 79078262 170616594) (.spC (.lf 78151564 168454297) (.spC (.lf 77693644 167691098) (.lf 77693644 167691098)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p9 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩
      (.spC (.lf 150414878 329143146) (.spC (.lf 149533541 327086692) (.lf 149533541 327086692))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p10 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩
      (.spC (.lf 290493425 653149105) (.lf 290493425 653149105)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p11 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩
      (.spC (.lf 558239978 1316990642) (.lf 558239978 1316990642)) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_1_p12 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.lf 1038296214 2614766906) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_1 :
    evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 12979801 27653934) (.spC (.spC (.lf 12433166 26506001) (.spC (.lf 12238898 26020331) (.spC (.lf 12095473 25781290) (.spC (.spT (.lf 14404486 14404486) (.lf 12071757 25721999)) (.spT (.lf 14318570 14318570) (.lf 12024693 25616106)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14234182 14234182) (.lf 11969139 25495697)) (.spT (.lf 14151281 14151281) (.lf 11910867 25367498))) (.spC (.spT (.lf 14069828 14069828) (.lf 11864430 25274670)) (.spT (.lf 13989785 13989785) (.lf 11818175 25164814)))) (.spC (.spC (.spT (.lf 13911117 13911117) (.lf 11772097 25066876)) (.spT (.lf 13833787 13833787) (.lf 11714729 24952138))) (.spC (.spT (.lf 13757763 13757763) (.lf 11669034 24849276)) (.spT (.lf 13683011 13683011) (.lf 11623541 24752603))))) (.spC (.spC (.spC (.spT (.lf 13609500 13609500) (.lf 11579037 24657708)) (.spT (.lf 13537198 13537198) (.lf 11533895 24556138))) (.spC (.spT (.lf 13466078 13466078) (.lf 11488928 24466226)) (.spT (.lf 13396109 13396109) (.lf 11444137 24371045)))) (.spC (.spC (.spT (.lf 13327264 13327264) (.lf 11399343 24275913)) (.spT (.lf 13259516 13259516) (.lf 11360457 24187029))) (.spC (.spT (.lf 13192839 13192839) (.lf 11316204 24098535)) (.spT (.lf 8281974 17490404) (.lf 11277582 24010256)))))))) (.spC (.lf 25034312 53475314) (.spC (.lf 24056409 51323928) (.spC (.lf 23680528 50525180) (.spC (.lf 23495523 50155172) (.lf 23495523 50155172)))))) (.spC (.lf 43097668 92332980) (.spC (.lf 42087566 90312776) (.spC (.lf 41758757 89408551) (.spC (.lf 41595637 89041531) (.lf 41595637 89041531)))))) (.spC (.lf 79078262 170616594) (.spC (.lf 78151564 168454297) (.spC (.lf 77693644 167691098) (.lf 77693644 167691098))))) (.spC (.lf 150414878 329143146) (.spC (.lf 149533541 327086692) (.lf 149533541 327086692)))) (.spC (.lf 290493425 653149105) (.lf 290493425 653149105))) (.spC (.lf 558239978 1316990642) (.lf 558239978 1316990642))) (.lf 1038296214 2614766906)) = true :=
  (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423247280497359487613260806488064, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207898529859721453265578098688, 0, true⟩) (by decide +kernel) c4_B8_sub_1_p0 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207937215485949121399168696320, 0, true⟩) (by decide +kernel) c4_B8_sub_1_p1 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207956558299062955465963995136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207946886892506038432566345728, 0, true⟩) (by decide +kernel) c4_B8_sub_1_p2 c4_B8_sub_1_p3) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207966229705619872499361644544, 0, true⟩) (by decide +kernel) c4_B8_sub_1_p4 c4_B8_sub_1_p5)))) c4_B8_sub_1_p6) c4_B8_sub_1_p7) c4_B8_sub_1_p8) c4_B8_sub_1_p9) c4_B8_sub_1_p10) c4_B8_sub_1_p11) c4_B8_sub_1_p12)

theorem c4_B8_bot_s0_1 :
    (let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true := by
  simp (config := { zeta := false }) only [fastSValPt_eq]; decide +kernel

private theorem c4_B8_sub_3_p0 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 13369495 28457103) (.lf 16376033 34853990)) (.spT (.lf 13176095 28026246) (.lf 16216733 34487600))) (.spC (.spT (.lf 13074050 27730871) (.lf 16091138 34142184)) (.spT (.lf 12947117 27402800) (.lf 15934913 33814112)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_3_p1 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12784572 27065943) (.lf 15810872 33489110)) (.spT (.lf 12623801 26808325) (.lf 15687830 33181506))) (.spC (.spT (.lf 12525558 26431095) (.lf 15565742 32876286)) (.spT (.lf 12428083 26178417) (.lf 15444608 32573450)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_3_p2 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 12342840 25936301) (.lf 15338675 32287471)) (.spT (.lf 12127886 25583329) (.lf 15219308 32003974))) (.spC (.spT (.lf 12033503 25366802) (.lf 15100866 31737480)) (.spT (.lf 11951563 25028598) (.lf 14998039 31473068)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_3_p3 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11870876 24825716) (.lf 14896785 31226679)) (.spT (.lf 11674454 24608464) (.lf 14795348 30965840))) (.spC (.spT (.lf 11594847 24306480) (.lf 14694459 30735306)) (.spT (.lf 11527107 24115109) (.lf 14608610 30506376)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_3_p4 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11447270 23917251) (.lf 14507431 30264252)) (.spT (.lf 11380392 23629764) (.lf 14422675 30052362))) (.spC (.spT (.lf 11201917 23449775) (.lf 14338453 29834867)) (.spT (.lf 11136536 23270849) (.lf 14254766 29618675)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_3_p5 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩ ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 11071233 22988715) (.lf 14171179 29410030)) (.spT (.lf 11006489 22832897) (.lf 14088306 29216661))) (.spC (.spT (.lf 10942154 22677956) (.lf 14005957 29024405)) (.spT (.lf 10888881 22409037) (.lf 13937768 28833477)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_3_p6 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩ ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10826484 22258808) (.lf 13857899 28646434)) (.spT (.lf 10666037 22114490) (.lf 13790432 28471017))) (.spC (.spT (.lf 10603621 21856221) (.lf 13709733 28282659)) (.spT (.lf 10551947 21713829) (.lf 13642921 28108948)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B8_sub_3_p7 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 10394282 21585151) (.lf 13576206 27948998)) (.spT (.lf 10343628 21444146) (.lf 13510045 27776979))) (.spC (.spT (.lf 10293367 21317288) (.lf 13444398 27619350)) (.spT (.lf 10253237 20975363) (.lf 13391983 27462105)))) = true :=
  (evalC4Tree_of_params p_fn4_B8_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B8_sub_3 :
    evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13369495 28457103) (.lf 16376033 34853990)) (.spT (.lf 13176095 28026246) (.lf 16216733 34487600))) (.spC (.spT (.lf 13074050 27730871) (.lf 16091138 34142184)) (.spT (.lf 12947117 27402800) (.lf 15934913 33814112)))) (.spC (.spC (.spT (.lf 12784572 27065943) (.lf 15810872 33489110)) (.spT (.lf 12623801 26808325) (.lf 15687830 33181506))) (.spC (.spT (.lf 12525558 26431095) (.lf 15565742 32876286)) (.spT (.lf 12428083 26178417) (.lf 15444608 32573450))))) (.spC (.spC (.spC (.spT (.lf 12342840 25936301) (.lf 15338675 32287471)) (.spT (.lf 12127886 25583329) (.lf 15219308 32003974))) (.spC (.spT (.lf 12033503 25366802) (.lf 15100866 31737480)) (.spT (.lf 11951563 25028598) (.lf 14998039 31473068)))) (.spC (.spC (.spT (.lf 11870876 24825716) (.lf 14896785 31226679)) (.spT (.lf 11674454 24608464) (.lf 14795348 30965840))) (.spC (.spT (.lf 11594847 24306480) (.lf 14694459 30735306)) (.spT (.lf 11527107 24115109) (.lf 14608610 30506376)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11447270 23917251) (.lf 14507431 30264252)) (.spT (.lf 11380392 23629764) (.lf 14422675 30052362))) (.spC (.spT (.lf 11201917 23449775) (.lf 14338453 29834867)) (.spT (.lf 11136536 23270849) (.lf 14254766 29618675)))) (.spC (.spC (.spT (.lf 11071233 22988715) (.lf 14171179 29410030)) (.spT (.lf 11006489 22832897) (.lf 14088306 29216661))) (.spC (.spT (.lf 10942154 22677956) (.lf 14005957 29024405)) (.spT (.lf 10888881 22409037) (.lf 13937768 28833477))))) (.spC (.spC (.spC (.spT (.lf 10826484 22258808) (.lf 13857899 28646434)) (.spT (.lf 10666037 22114490) (.lf 13790432 28471017))) (.spC (.spT (.lf 10603621 21856221) (.lf 13709733 28282659)) (.spT (.lf 10551947 21713829) (.lf 13642921 28108948)))) (.spC (.spC (.spT (.lf 10394282 21585151) (.lf 13576206 27948998)) (.spT (.lf 10343628 21444146) (.lf 13510045 27776979))) (.spC (.spT (.lf 10293367 21317288) (.lf 13444398 27619350)) (.spT (.lf 10253237 20975363) (.lf 13391983 27462105))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423207995243925290623599554592768, 0, true⟩) (by decide +kernel) c4_B8_sub_3_p0 c4_B8_sub_3_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208033929551518291733145190400, 0, true⟩) (by decide +kernel) c4_B8_sub_3_p2 c4_B8_sub_3_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208091957990859793933531086848, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208072615177745959866735788032, 0, true⟩) (by decide +kernel) c4_B8_sub_3_p4 c4_B8_sub_3_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208111300803973628000326385664, 0, true⟩) (by decide +kernel) c4_B8_sub_3_p6 c4_B8_sub_3_p7)))

end YuHalf.Cert.Data

theorem solution :
    ((let xBot := (B.mul (SValPt (B.ofRat 1 512)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 512)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B8_s0_0 ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423286894578616619782057578463232, 0, true⟩
      (.spT (.spT (.spT (.spT (.spT (.spT (.spT (.spC (.lf 12979801 27653934) (.spC (.spC (.lf 12433166 26506001) (.spC (.lf 12238898 26020331) (.spC (.lf 12095473 25781290) (.spC (.spT (.lf 14404486 14404486) (.lf 12071757 25721999)) (.spT (.lf 14318570 14318570) (.lf 12024693 25616106)))))) (.spC (.spC (.spC (.spC (.spT (.lf 14234182 14234182) (.lf 11969139 25495697)) (.spT (.lf 14151281 14151281) (.lf 11910867 25367498))) (.spC (.spT (.lf 14069828 14069828) (.lf 11864430 25274670)) (.spT (.lf 13989785 13989785) (.lf 11818175 25164814)))) (.spC (.spC (.spT (.lf 13911117 13911117) (.lf 11772097 25066876)) (.spT (.lf 13833787 13833787) (.lf 11714729 24952138))) (.spC (.spT (.lf 13757763 13757763) (.lf 11669034 24849276)) (.spT (.lf 13683011 13683011) (.lf 11623541 24752603))))) (.spC (.spC (.spC (.spT (.lf 13609500 13609500) (.lf 11579037 24657708)) (.spT (.lf 13537198 13537198) (.lf 11533895 24556138))) (.spC (.spT (.lf 13466078 13466078) (.lf 11488928 24466226)) (.spT (.lf 13396109 13396109) (.lf 11444137 24371045)))) (.spC (.spC (.spT (.lf 13327264 13327264) (.lf 11399343 24275913)) (.spT (.lf 13259516 13259516) (.lf 11360457 24187029))) (.spC (.spT (.lf 13192839 13192839) (.lf 11316204 24098535)) (.spT (.lf 8281974 17490404) (.lf 11277582 24010256)))))))) (.spC (.lf 25034312 53475314) (.spC (.lf 24056409 51323928) (.spC (.lf 23680528 50525180) (.spC (.lf 23495523 50155172) (.lf 23495523 50155172)))))) (.spC (.lf 43097668 92332980) (.spC (.lf 42087566 90312776) (.spC (.lf 41758757 89408551) (.spC (.lf 41595637 89041531) (.lf 41595637 89041531)))))) (.spC (.lf 79078262 170616594) (.spC (.lf 78151564 168454297) (.spC (.lf 77693644 167691098) (.lf 77693644 167691098))))) (.spC (.lf 150414878 329143146) (.spC (.lf 149533541 327086692) (.lf 149533541 327086692)))) (.spC (.lf 290493425 653149105) (.lf 290493425 653149105))) (.spC (.lf 558239978 1316990642) (.lf 558239978 1316990642))) (.lf 1038296214 2614766906)) = true) ∧
    ((let xBot := (B.mul (SValPt (B.ofRat 1 256)).lowerBall xSmallRatio).lowerBall
     band (B.pos xBot) (B.lt xBot (B.add (B.mul (B.two) (B.ofRat 1 256)) (B.zero)))) = true) ∧
    (evalC4Tree fn4_B8_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spT (.lf 13369495 28457103) (.lf 16376033 34853990)) (.spT (.lf 13176095 28026246) (.lf 16216733 34487600))) (.spC (.spT (.lf 13074050 27730871) (.lf 16091138 34142184)) (.spT (.lf 12947117 27402800) (.lf 15934913 33814112)))) (.spC (.spC (.spT (.lf 12784572 27065943) (.lf 15810872 33489110)) (.spT (.lf 12623801 26808325) (.lf 15687830 33181506))) (.spC (.spT (.lf 12525558 26431095) (.lf 15565742 32876286)) (.spT (.lf 12428083 26178417) (.lf 15444608 32573450))))) (.spC (.spC (.spC (.spT (.lf 12342840 25936301) (.lf 15338675 32287471)) (.spT (.lf 12127886 25583329) (.lf 15219308 32003974))) (.spC (.spT (.lf 12033503 25366802) (.lf 15100866 31737480)) (.spT (.lf 11951563 25028598) (.lf 14998039 31473068)))) (.spC (.spC (.spT (.lf 11870876 24825716) (.lf 14896785 31226679)) (.spT (.lf 11674454 24608464) (.lf 14795348 30965840))) (.spC (.spT (.lf 11594847 24306480) (.lf 14694459 30735306)) (.spT (.lf 11527107 24115109) (.lf 14608610 30506376)))))) (.spC (.spC (.spC (.spC (.spT (.lf 11447270 23917251) (.lf 14507431 30264252)) (.spT (.lf 11380392 23629764) (.lf 14422675 30052362))) (.spC (.spT (.lf 11201917 23449775) (.lf 14338453 29834867)) (.spT (.lf 11136536 23270849) (.lf 14254766 29618675)))) (.spC (.spC (.spT (.lf 11071233 22988715) (.lf 14171179 29410030)) (.spT (.lf 11006489 22832897) (.lf 14088306 29216661))) (.spC (.spT (.lf 10942154 22677956) (.lf 14005957 29024405)) (.spT (.lf 10888881 22409037) (.lf 13937768 28833477))))) (.spC (.spC (.spC (.spT (.lf 10826484 22258808) (.lf 13857899 28646434)) (.spT (.lf 10666037 22114490) (.lf 13790432 28471017))) (.spC (.spT (.lf 10603621 21856221) (.lf 13709733 28282659)) (.spT (.lf 10551947 21713829) (.lf 13642921 28108948)))) (.spC (.spC (.spT (.lf 10394282 21585151) (.lf 13576206 27948998)) (.spT (.lf 10343628 21444146) (.lf 13510045 27776979))) (.spC (.spT (.lf 10293367 21317288) (.lf 13444398 27619350)) (.spT (.lf 10253237 20975363) (.lf 13391983 27462105))))))) = true) :=
  ⟨c4_B8_bot_s0_0, c4_B8_sub_1, c4_B8_bot_s0_1, c4_B8_sub_3⟩
