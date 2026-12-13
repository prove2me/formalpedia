-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B3_P01_g04
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:38:08.763303+00:00
-- url     : https://prove2.me/submissions/6ef0807f-cbf4-41ad-820a-6e72f3b2ec34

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

private theorem c4_B3_sub_40_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spC (.spT (.lf 17537880 17537880) (.lf 17951503 22041192)) (.spT (.lf 17490769 17490769) (.lf 17916458 21988625))) (.spT (.lf 17420776 17420776) (.lf 17855045 21918433))) (.lf 30500156 30500156)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩ ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17328687 17328687) (.lf 17792444 21819253)) (.spT (.lf 17237981 17237981) (.lf 17706157 21715708))) (.lf 30349189 30349189)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩ ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 17148626 17148626) (.lf 17628550 21617371)) (.spT (.lf 17060592 17060592) (.lf 17559890 21514380))) (.lf 30203458 30203458)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩ ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16973851 16973851) (.lf 17491530 21421538)) (.spT (.lf 16888375 16888375) (.lf 17406206 21319148))) (.lf 30062731 30062731)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩ ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16804136 16804136) (.lf 17355828 21232507)) (.spT (.lf 16721107 16721107) (.lf 17270999 21147679))) (.lf 26661217 32635922)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩ ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16639263 16639263) (.lf 17217289 21057689)) (.spT (.lf 16558580 16558580) (.lf 17150490 20965841))) (.lf 26591109 32602457)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩ ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16479031 16479031) (.lf 17085276 20886395)) (.spT (.lf 16400595 16400595) (.lf 17018472 20786188))) (.lf 26461269 32424480)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩ ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16323247 16323247) (.lf 16967039 20715140)) (.spT (.lf 16246966 16246966) (.lf 16900955 20624275))) (.lf 26391262 32305594)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩ ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16171729 16171729) (.lf 16835529 20545446)) (.spT (.lf 16097517 16097517) (.lf 16769765 20463242))) (.lf 26263425 32131052)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩ ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 16024307 16024307) (.lf 16720842 20377611)) (.spT (.lf 15952080 15952080) (.lf 16655399 20295806))) (.lf 26135560 32039662)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p10 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩ ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15880816 15880816) (.lf 16601735 20226283)) (.spT (.lf 15810497 15810497) (.lf 16553380 20145692))) (.lf 26174637 31864267)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p11 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩ ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15741104 15741104) (.lf 16488845 20071202)) (.spT (.lf 15672619 15672619) (.lf 16424623 19990925))) (.lf 26072592 31695924)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p12 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩ ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15605025 15605025) (.lf 16377323 19921068)) (.spT (.lf 15538304 15538304) (.lf 16313473 19849238))) (.lf 25921490 31683431)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p13 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩ ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15472439 15472439) (.lf 16265773 19774954)) (.spT (.lf 15407415 15407415) (.lf 16218073 19711354))) (.lf 25820431 31536671)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p14 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩ ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15343216 15343216) (.lf 16164123 19642464)) (.spT (.lf 15279826 15279826) (.lf 16101411 19564074))) (.lf 25719766 31390482)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_40_p15 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15217231 15217231) (.lf 16054147 19501545)) (.spT (.lf 15155415 15155415) (.lf 16007342 19439138))) (.lf 25757448 31239116)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_40 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17537880 17537880) (.lf 17951503 22041192)) (.spT (.lf 17490769 17490769) (.lf 17916458 21988625))) (.spT (.lf 17420776 17420776) (.lf 17855045 21918433))) (.lf 30500156 30500156)) (.spT (.spC (.spT (.lf 17328687 17328687) (.lf 17792444 21819253)) (.spT (.lf 17237981 17237981) (.lf 17706157 21715708))) (.lf 30349189 30349189))) (.spC (.spT (.spC (.spT (.lf 17148626 17148626) (.lf 17628550 21617371)) (.spT (.lf 17060592 17060592) (.lf 17559890 21514380))) (.lf 30203458 30203458)) (.spT (.spC (.spT (.lf 16973851 16973851) (.lf 17491530 21421538)) (.spT (.lf 16888375 16888375) (.lf 17406206 21319148))) (.lf 30062731 30062731)))) (.spC (.spC (.spT (.spC (.spT (.lf 16804136 16804136) (.lf 17355828 21232507)) (.spT (.lf 16721107 16721107) (.lf 17270999 21147679))) (.lf 26661217 32635922)) (.spT (.spC (.spT (.lf 16639263 16639263) (.lf 17217289 21057689)) (.spT (.lf 16558580 16558580) (.lf 17150490 20965841))) (.lf 26591109 32602457))) (.spC (.spT (.spC (.spT (.lf 16479031 16479031) (.lf 17085276 20886395)) (.spT (.lf 16400595 16400595) (.lf 17018472 20786188))) (.lf 26461269 32424480)) (.spT (.spC (.spT (.lf 16323247 16323247) (.lf 16967039 20715140)) (.spT (.lf 16246966 16246966) (.lf 16900955 20624275))) (.lf 26391262 32305594))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16171729 16171729) (.lf 16835529 20545446)) (.spT (.lf 16097517 16097517) (.lf 16769765 20463242))) (.lf 26263425 32131052)) (.spT (.spC (.spT (.lf 16024307 16024307) (.lf 16720842 20377611)) (.spT (.lf 15952080 15952080) (.lf 16655399 20295806))) (.lf 26135560 32039662))) (.spC (.spT (.spC (.spT (.lf 15880816 15880816) (.lf 16601735 20226283)) (.spT (.lf 15810497 15810497) (.lf 16553380 20145692))) (.lf 26174637 31864267)) (.spT (.spC (.spT (.lf 15741104 15741104) (.lf 16488845 20071202)) (.spT (.lf 15672619 15672619) (.lf 16424623 19990925))) (.lf 26072592 31695924)))) (.spC (.spC (.spT (.spC (.spT (.lf 15605025 15605025) (.lf 16377323 19921068)) (.spT (.lf 15538304 15538304) (.lf 16313473 19849238))) (.lf 25921490 31683431)) (.spT (.spC (.spT (.lf 15472439 15472439) (.lf 16265773 19774954)) (.spT (.lf 15407415 15407415) (.lf 16218073 19711354))) (.lf 25820431 31536671))) (.spC (.spT (.spC (.spT (.lf 15343216 15343216) (.lf 16164123 19642464)) (.spT (.lf 15279826 15279826) (.lf 16101411 19564074))) (.lf 25719766 31390482)) (.spT (.spC (.spT (.lf 15217231 15217231) (.lf 16054147 19501545)) (.spT (.lf 15155415 15155415) (.lf 16007342 19439138))) (.lf 25757448 31239116)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210451781190747550082557542400, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210297038685836877548195151872, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210219667433381541281013956608, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210180981807153873147423358976, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p0 c4_B3_sub_40_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210258353059609209414604554240, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p2 c4_B3_sub_40_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210374409938292213815376347136, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210335724312064545681785749504, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p4 c4_B3_sub_40_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210413095564519881948966944768, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p6 c4_B3_sub_40_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210606523695658222616919932928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210529152443202886349738737664, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210490466816975218216148140032, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p8 c4_B3_sub_40_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210567838069430554483329335296, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p10 c4_B3_sub_40_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210683894948113558884101128192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210645209321885890750510530560, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p12 c4_B3_sub_40_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210722580574341227017691725824, 0, true⟩) (by decide +kernel) c4_B3_sub_40_p14 c4_B3_sub_40_p15))))

private theorem c4_B3_sub_41_p0 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15094364 15094364) (.lf 15963767 19371220)) (.spT (.lf 13492259 16355669) (.lf 15917135 19309044))) (.lf 25662320 31243405)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p1 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩ ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13421798 16264688) (.lf 15870578 19240422)) (.spT (.lf 13382553 16211516) (.lf 15824173 19178548))) (.lf 25537381 31092689)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p2 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩ ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13330328 16155069) (.lf 15762420 19110523)) (.spT (.lf 13291198 16102052) (.lf 15716151 19048830))) (.lf 25462613 30974358)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p3 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩ ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13221842 16019249) (.lf 15670332 18988043)) (.spT (.lf 13182993 15966580) (.lf 15624288 18926650))) (.lf 25338647 30824814)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p4 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩ ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13151100 15906860) (.lf 15586489 18859769)) (.spT (.lf 13082405 15839674) (.lf 15541048 18814327))) (.lf 25264938 30707862)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p5 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩ ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13074417 15782249) (.lf 15495606 18748205)) (.spT (.lf 12975872 15730561) (.lf 15450341 18687852))) (.lf 25325817 30724522)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p6 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩ ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12890146 15621596) (.lf 15419988 18633313)) (.spT (.lf 12852456 15570286) (.lf 15374900 18573196))) (.lf 25226791 30521897)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p7 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩ ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12817361 15526719) (.lf 15332918 18521430)) (.spT (.lf 12779975 15483276) (.lf 15288194 18469252))) (.lf 25153029 30484629)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p8 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩ ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12749181 15437978) (.lf 15251356 18416759)) (.spT (.lf 12711939 15387278) (.lf 15206805 18357357))) (.lf 25134564 30363402)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p9 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩ ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12680958 15343429) (.lf 15169744 18306270)) (.spT (.lf 12650014 15291431) (.lf 15132727 18247042))) (.lf 25061071 30326157)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p10 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩ ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12612953 15250440) (.lf 15088393 18197391)) (.spT (.lf 12582130 15206019) (.lf 15051520 18145769))) (.lf 25041479 30204356)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p11 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩ ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12553680 15049490) (.lf 15017486 18099917)) (.spT (.lf 12523106 15005715) (.lf 14980912 18048712))) (.lf 24968187 30108541)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p12 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩ ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12492500 14962820) (.lf 14944299 17998381)) (.spT (.lf 12345563 14919195) (.lf 14907850 17947352))) (.lf 24882866 30077749)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p13 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩ ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12315449 14876304) (.lf 14871486 17897074)) (.spT (.lf 12279333 14841551) (.lf 14827874 17853463))) (.lf 24887569 29962893)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p14 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩ ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12315094 14801781) (.lf 14801239 17808283)) (.spT (.lf 12227424 14700960) (.lf 14765192 17757816))) (.lf 24814799 29867811)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B3_sub_41_p15 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12197601 14659934) (.lf 14729179 17709335)) (.spT (.lf 12173778 14629930) (.lf 14700411 17673375))) (.lf 24754275 29843338)) = true :=
  (evalC4Tree_of_params p_fn4_B3_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B3_sub_41 :
    evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15094364 15094364) (.lf 15963767 19371220)) (.spT (.lf 13492259 16355669) (.lf 15917135 19309044))) (.lf 25662320 31243405)) (.spT (.spC (.spT (.lf 13421798 16264688) (.lf 15870578 19240422)) (.spT (.lf 13382553 16211516) (.lf 15824173 19178548))) (.lf 25537381 31092689))) (.spC (.spT (.spC (.spT (.lf 13330328 16155069) (.lf 15762420 19110523)) (.spT (.lf 13291198 16102052) (.lf 15716151 19048830))) (.lf 25462613 30974358)) (.spT (.spC (.spT (.lf 13221842 16019249) (.lf 15670332 18988043)) (.spT (.lf 13182993 15966580) (.lf 15624288 18926650))) (.lf 25338647 30824814)))) (.spC (.spC (.spT (.spC (.spT (.lf 13151100 15906860) (.lf 15586489 18859769)) (.spT (.lf 13082405 15839674) (.lf 15541048 18814327))) (.lf 25264938 30707862)) (.spT (.spC (.spT (.lf 13074417 15782249) (.lf 15495606 18748205)) (.spT (.lf 12975872 15730561) (.lf 15450341 18687852))) (.lf 25325817 30724522))) (.spC (.spT (.spC (.spT (.lf 12890146 15621596) (.lf 15419988 18633313)) (.spT (.lf 12852456 15570286) (.lf 15374900 18573196))) (.lf 25226791 30521897)) (.spT (.spC (.spT (.lf 12817361 15526719) (.lf 15332918 18521430)) (.spT (.lf 12779975 15483276) (.lf 15288194 18469252))) (.lf 25153029 30484629))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12749181 15437978) (.lf 15251356 18416759)) (.spT (.lf 12711939 15387278) (.lf 15206805 18357357))) (.lf 25134564 30363402)) (.spT (.spC (.spT (.lf 12680958 15343429) (.lf 15169744 18306270)) (.spT (.lf 12650014 15291431) (.lf 15132727 18247042))) (.lf 25061071 30326157))) (.spC (.spT (.spC (.spT (.lf 12612953 15250440) (.lf 15088393 18197391)) (.spT (.lf 12582130 15206019) (.lf 15051520 18145769))) (.lf 25041479 30204356)) (.spT (.spC (.spT (.lf 12553680 15049490) (.lf 15017486 18099917)) (.spT (.lf 12523106 15005715) (.lf 14980912 18048712))) (.lf 24968187 30108541)))) (.spC (.spC (.spT (.spC (.spT (.lf 12492500 14962820) (.lf 14944299 17998381)) (.spT (.lf 12345563 14919195) (.lf 14907850 17947352))) (.lf 24882866 30077749)) (.spT (.spC (.spT (.lf 12315449 14876304) (.lf 14871486 17897074)) (.spT (.lf 12279333 14841551) (.lf 14827874 17853463))) (.lf 24887569 29962893))) (.spC (.spT (.spC (.spT (.lf 12315094 14801781) (.lf 14801239 17808283)) (.spT (.lf 12227424 14700960) (.lf 14765192 17757816))) (.lf 24814799 29867811)) (.spT (.spC (.spT (.lf 12197601 14659934) (.lf 14729179 17709335)) (.spT (.lf 12173778 14629930) (.lf 14700411 17673375))) (.lf 24754275 29843338)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211070751210390240220007104512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210916008705479567685644713984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210838637453024231418463518720, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210799951826796563284872921088, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p0 c4_B3_sub_41_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210877323079251899552054116352, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p2 c4_B3_sub_41_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210993379957934903952825909248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210954694331707235819235311616, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p4 c4_B3_sub_41_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211032065584162572086416506880, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p6 c4_B3_sub_41_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211225493715300912754369495040, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211148122462845576487188299776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211109436836617908353597702144, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p8 c4_B3_sub_41_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211186808089073244620778897408, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p10 c4_B3_sub_41_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211302864967756249021550690304, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211264179341528580887960092672, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p12 c4_B3_sub_41_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211341550593983917155141287936, 0, true⟩) (by decide +kernel) c4_B3_sub_41_p14 c4_B3_sub_41_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spC (.spT (.lf 17537880 17537880) (.lf 17951503 22041192)) (.spT (.lf 17490769 17490769) (.lf 17916458 21988625))) (.spT (.lf 17420776 17420776) (.lf 17855045 21918433))) (.lf 30500156 30500156)) (.spT (.spC (.spT (.lf 17328687 17328687) (.lf 17792444 21819253)) (.spT (.lf 17237981 17237981) (.lf 17706157 21715708))) (.lf 30349189 30349189))) (.spC (.spT (.spC (.spT (.lf 17148626 17148626) (.lf 17628550 21617371)) (.spT (.lf 17060592 17060592) (.lf 17559890 21514380))) (.lf 30203458 30203458)) (.spT (.spC (.spT (.lf 16973851 16973851) (.lf 17491530 21421538)) (.spT (.lf 16888375 16888375) (.lf 17406206 21319148))) (.lf 30062731 30062731)))) (.spC (.spC (.spT (.spC (.spT (.lf 16804136 16804136) (.lf 17355828 21232507)) (.spT (.lf 16721107 16721107) (.lf 17270999 21147679))) (.lf 26661217 32635922)) (.spT (.spC (.spT (.lf 16639263 16639263) (.lf 17217289 21057689)) (.spT (.lf 16558580 16558580) (.lf 17150490 20965841))) (.lf 26591109 32602457))) (.spC (.spT (.spC (.spT (.lf 16479031 16479031) (.lf 17085276 20886395)) (.spT (.lf 16400595 16400595) (.lf 17018472 20786188))) (.lf 26461269 32424480)) (.spT (.spC (.spT (.lf 16323247 16323247) (.lf 16967039 20715140)) (.spT (.lf 16246966 16246966) (.lf 16900955 20624275))) (.lf 26391262 32305594))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 16171729 16171729) (.lf 16835529 20545446)) (.spT (.lf 16097517 16097517) (.lf 16769765 20463242))) (.lf 26263425 32131052)) (.spT (.spC (.spT (.lf 16024307 16024307) (.lf 16720842 20377611)) (.spT (.lf 15952080 15952080) (.lf 16655399 20295806))) (.lf 26135560 32039662))) (.spC (.spT (.spC (.spT (.lf 15880816 15880816) (.lf 16601735 20226283)) (.spT (.lf 15810497 15810497) (.lf 16553380 20145692))) (.lf 26174637 31864267)) (.spT (.spC (.spT (.lf 15741104 15741104) (.lf 16488845 20071202)) (.spT (.lf 15672619 15672619) (.lf 16424623 19990925))) (.lf 26072592 31695924)))) (.spC (.spC (.spT (.spC (.spT (.lf 15605025 15605025) (.lf 16377323 19921068)) (.spT (.lf 15538304 15538304) (.lf 16313473 19849238))) (.lf 25921490 31683431)) (.spT (.spC (.spT (.lf 15472439 15472439) (.lf 16265773 19774954)) (.spT (.lf 15407415 15407415) (.lf 16218073 19711354))) (.lf 25820431 31536671))) (.spC (.spT (.spC (.spT (.lf 15343216 15343216) (.lf 16164123 19642464)) (.spT (.lf 15279826 15279826) (.lf 16101411 19564074))) (.lf 25719766 31390482)) (.spT (.spC (.spT (.lf 15217231 15217231) (.lf 16054147 19501545)) (.spT (.lf 15155415 15155415) (.lf 16007342 19439138))) (.lf 25757448 31239116)))))) = true) ∧
    (evalC4Tree fn4_B3_s0_4 ⟨6277101735386680763835789423210761266200568895151282323456, 0, true⟩ ⟨6277101735386680763835789423211380236220211585288731885568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15094364 15094364) (.lf 15963767 19371220)) (.spT (.lf 13492259 16355669) (.lf 15917135 19309044))) (.lf 25662320 31243405)) (.spT (.spC (.spT (.lf 13421798 16264688) (.lf 15870578 19240422)) (.spT (.lf 13382553 16211516) (.lf 15824173 19178548))) (.lf 25537381 31092689))) (.spC (.spT (.spC (.spT (.lf 13330328 16155069) (.lf 15762420 19110523)) (.spT (.lf 13291198 16102052) (.lf 15716151 19048830))) (.lf 25462613 30974358)) (.spT (.spC (.spT (.lf 13221842 16019249) (.lf 15670332 18988043)) (.spT (.lf 13182993 15966580) (.lf 15624288 18926650))) (.lf 25338647 30824814)))) (.spC (.spC (.spT (.spC (.spT (.lf 13151100 15906860) (.lf 15586489 18859769)) (.spT (.lf 13082405 15839674) (.lf 15541048 18814327))) (.lf 25264938 30707862)) (.spT (.spC (.spT (.lf 13074417 15782249) (.lf 15495606 18748205)) (.spT (.lf 12975872 15730561) (.lf 15450341 18687852))) (.lf 25325817 30724522))) (.spC (.spT (.spC (.spT (.lf 12890146 15621596) (.lf 15419988 18633313)) (.spT (.lf 12852456 15570286) (.lf 15374900 18573196))) (.lf 25226791 30521897)) (.spT (.spC (.spT (.lf 12817361 15526719) (.lf 15332918 18521430)) (.spT (.lf 12779975 15483276) (.lf 15288194 18469252))) (.lf 25153029 30484629))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12749181 15437978) (.lf 15251356 18416759)) (.spT (.lf 12711939 15387278) (.lf 15206805 18357357))) (.lf 25134564 30363402)) (.spT (.spC (.spT (.lf 12680958 15343429) (.lf 15169744 18306270)) (.spT (.lf 12650014 15291431) (.lf 15132727 18247042))) (.lf 25061071 30326157))) (.spC (.spT (.spC (.spT (.lf 12612953 15250440) (.lf 15088393 18197391)) (.spT (.lf 12582130 15206019) (.lf 15051520 18145769))) (.lf 25041479 30204356)) (.spT (.spC (.spT (.lf 12553680 15049490) (.lf 15017486 18099917)) (.spT (.lf 12523106 15005715) (.lf 14980912 18048712))) (.lf 24968187 30108541)))) (.spC (.spC (.spT (.spC (.spT (.lf 12492500 14962820) (.lf 14944299 17998381)) (.spT (.lf 12345563 14919195) (.lf 14907850 17947352))) (.lf 24882866 30077749)) (.spT (.spC (.spT (.lf 12315449 14876304) (.lf 14871486 17897074)) (.spT (.lf 12279333 14841551) (.lf 14827874 17853463))) (.lf 24887569 29962893))) (.spC (.spT (.spC (.spT (.lf 12315094 14801781) (.lf 14801239 17808283)) (.spT (.lf 12227424 14700960) (.lf 14765192 17757816))) (.lf 24814799 29867811)) (.spT (.spC (.spT (.lf 12197601 14659934) (.lf 14729179 17709335)) (.spT (.lf 12173778 14629930) (.lf 14700411 17673375))) (.lf 24754275 29843338)))))) = true) :=
  ⟨c4_B3_sub_40, c4_B3_sub_41⟩
