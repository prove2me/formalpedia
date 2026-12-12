-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P09_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:40:12.971088+00:00
-- url     : https://prove2.me/submissions/70401d4a-9b09-489c-8b5f-faf833c2b180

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

private theorem c4_B0a_sub_142_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12641549 12641549) (.lf 15121063 15121063)) (.spT (.lf 12631035 12631035) (.lf 15110863 15110863))) (.spC (.spT (.lf 17600577 17600577) (.lf 18765933 18912573)) (.spT (.lf 17590692 17590692) (.lf 18756765 18903406)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12620553 12620553) (.lf 15100697 15100697)) (.spT (.lf 12610102 12610102) (.lf 15090564 15090564))) (.spC (.spT (.lf 17580841 17580841) (.lf 18749936 18890531)) (.spT (.lf 17571025 17571025) (.lf 18740789 18881385)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23794808 23794808) (.lf 28754150 28754150)) (.spT (.lf 23776685 23776685) (.lf 28737290 28737290))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12599683 12599683) (.lf 15080464 15080464)) (.spT (.lf 12589295 12589295) (.lf 15070397 15070397))) (.spC (.spT (.lf 17561245 17561245) (.lf 18729294 18871131)) (.spT (.lf 17551499 17551499) (.lf 18720149 18861986)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12578938 12578938) (.lf 15060363 15060363)) (.spT (.lf 12568612 12568612) (.lf 15050362 15050362))) (.spC (.spT (.lf 17541787 17541787) (.lf 18710950 18852765)) (.spT (.lf 17532111 17532111) (.lf 18701814 18843628)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩ ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23758720 23758720) (.lf 28720602 28720602)) (.spT (.lf 23740911 23740911) (.lf 28704084 28704084))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12558318 12558318) (.lf 15040393 15040393)) (.spT (.lf 12548053 12548053) (.lf 15030457 15030457))) (.spC (.spT (.lf 17522468 17522468) (.lf 18688930 18832430)) (.spT (.lf 17512860 17512860) (.lf 18679804 18823305)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12537820 12537820) (.lf 15020553 15020553)) (.spT (.lf 12527617 12527617) (.lf 15010681 15010681))) (.spC (.spT (.lf 17503286 17503286) (.lf 18670719 18814186)) (.spT (.lf 17493745 17493745) (.lf 18661607 18805074)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩ ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23723257 23723257) (.lf 28687736 28687736)) (.spT (.lf 23705757 23705757) (.lf 28671554 28671554))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12517444 12517444) (.lf 15000841 15000841)) (.spT (.lf 12507302 12507302) (.lf 14991034 14991034))) (.spC (.spT (.lf 17484239 17484239) (.lf 18652481 18795999)) (.spT (.lf 17474766 17474766) (.lf 18643378 18786896)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12497189 12497189) (.lf 14981258 14981258)) (.spT (.lf 12487107 12487107) (.lf 14971514 14971514))) (.spC (.spT (.lf 17465327 17465327) (.lf 18634275 18777759)) (.spT (.lf 17455921 17455921) (.lf 18625185 18768670)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_142_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23688410 23688410) (.lf 28655539 28655539)) (.spT (.lf 23671214 23671214) (.lf 28639689 28639689))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_142 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12641549 12641549) (.lf 15121063 15121063)) (.spT (.lf 12631035 12631035) (.lf 15110863 15110863))) (.spC (.spT (.lf 17600577 17600577) (.lf 18765933 18912573)) (.spT (.lf 17590692 17590692) (.lf 18756765 18903406)))) (.spT (.spC (.spT (.lf 12620553 12620553) (.lf 15100697 15100697)) (.spT (.lf 12610102 12610102) (.lf 15090564 15090564))) (.spC (.spT (.lf 17580841 17580841) (.lf 18749936 18890531)) (.spT (.lf 17571025 17571025) (.lf 18740789 18881385))))) (.spC (.spT (.lf 23794808 23794808) (.lf 28754150 28754150)) (.spT (.lf 23776685 23776685) (.lf 28737290 28737290)))) (.spT (.spC (.spT (.spC (.spT (.lf 12599683 12599683) (.lf 15080464 15080464)) (.spT (.lf 12589295 12589295) (.lf 15070397 15070397))) (.spC (.spT (.lf 17561245 17561245) (.lf 18729294 18871131)) (.spT (.lf 17551499 17551499) (.lf 18720149 18861986)))) (.spT (.spC (.spT (.lf 12578938 12578938) (.lf 15060363 15060363)) (.spT (.lf 12568612 12568612) (.lf 15050362 15050362))) (.spC (.spT (.lf 17541787 17541787) (.lf 18710950 18852765)) (.spT (.lf 17532111 17532111) (.lf 18701814 18843628))))) (.spC (.spT (.lf 23758720 23758720) (.lf 28720602 28720602)) (.spT (.lf 23740911 23740911) (.lf 28704084 28704084))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12558318 12558318) (.lf 15040393 15040393)) (.spT (.lf 12548053 12548053) (.lf 15030457 15030457))) (.spC (.spT (.lf 17522468 17522468) (.lf 18688930 18832430)) (.spT (.lf 17512860 17512860) (.lf 18679804 18823305)))) (.spT (.spC (.spT (.lf 12537820 12537820) (.lf 15020553 15020553)) (.spT (.lf 12527617 12527617) (.lf 15010681 15010681))) (.spC (.spT (.lf 17503286 17503286) (.lf 18670719 18814186)) (.spT (.lf 17493745 17493745) (.lf 18661607 18805074))))) (.spC (.spT (.lf 23723257 23723257) (.lf 28687736 28687736)) (.spT (.lf 23705757 23705757) (.lf 28671554 28671554)))) (.spT (.spC (.spT (.spC (.spT (.lf 12517444 12517444) (.lf 15000841 15000841)) (.spT (.lf 12507302 12507302) (.lf 14991034 14991034))) (.spC (.spT (.lf 17484239 17484239) (.lf 18652481 18795999)) (.spT (.lf 17474766 17474766) (.lf 18643378 18786896)))) (.spT (.spC (.spT (.lf 12497189 12497189) (.lf 14981258 14981258)) (.spT (.lf 12487107 12487107) (.lf 14971514 14971514))) (.spC (.spT (.lf 17465327 17465327) (.lf 18634275 18777759)) (.spT (.lf 17455921 17455921) (.lf 18625185 18768670))))) (.spC (.spT (.lf 23688410 23688410) (.lf 28655539 28655539)) (.spT (.lf 23671214 23671214) (.lf 28639689 28639689)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221129014029583954953562488832, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221051642777128618686381293568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221012957150900950552790695936, 0, true⟩) (by decide +kernel) c4_B0a_sub_142_p0 c4_B0a_sub_142_p1) c4_B0a_sub_142_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221090328403356286819971891200, 0, true⟩) (by decide +kernel) c4_B0a_sub_142_p3 c4_B0a_sub_142_p4) c4_B0a_sub_142_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221206385282039291220743684096, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221167699655811623087153086464, 0, true⟩) (by decide +kernel) c4_B0a_sub_142_p6 c4_B0a_sub_142_p7) c4_B0a_sub_142_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221245070908266959354334281728, 0, true⟩) (by decide +kernel) c4_B0a_sub_142_p9 c4_B0a_sub_142_p10) c4_B0a_sub_142_p11)))

private theorem c4_B0a_sub_143_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12477055 12477055) (.lf 14961802 14961802)) (.spT (.lf 12467032 12467032) (.lf 14952121 14952121))) (.spC (.spT (.lf 17446548 17446548) (.lf 18616659 18757633)) (.spT (.lf 17437209 17437209) (.lf 18607578 18748551)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12457039 12457039) (.lf 14942471 14942471)) (.spT (.lf 12447076 12447076) (.lf 14932852 14932852))) (.spC (.spT (.lf 17427902 17427902) (.lf 18598479 18739430)) (.spT (.lf 17418629 17418629) (.lf 18589406 18730358)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23654168 23654168) (.lf 28624003 28624003)) (.spT (.lf 23637271 23637271) (.lf 28608479 28608479))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12437142 12437142) (.lf 14923265 14923265)) (.spT (.lf 12427237 12427237) (.lf 14913709 14913709))) (.spC (.spT (.lf 17409388 17409388) (.lf 18584589 18719577)) (.spT (.lf 17400180 17400180) (.lf 18575515 18710502)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12417362 12417362) (.lf 14904183 14904183)) (.spT (.lf 12407515 12407515) (.lf 14894688 14894688))) (.spC (.spT (.lf 17391004 17391004) (.lf 18559781 18701403)) (.spT (.lf 17381861 17381861) (.lf 18550724 18692345)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩ ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23620522 23620522) (.lf 28593116 28593116)) (.spT (.lf 23603920 23603920) (.lf 28577914 28577914))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12397698 12397698) (.lf 14885224 14885224)) (.spT (.lf 12387909 12387909) (.lf 14875790 14875790))) (.spC (.spT (.lf 17372750 17372750) (.lf 18546209 18689635)) (.spT (.lf 17363671 17363671) (.lf 18537157 18680584)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12378149 12378149) (.lf 14866387 14866387)) (.spT (.lf 12368418 12368418) (.lf 14857013 14857013))) (.spC (.spT (.lf 17354624 17354624) (.lf 18528115 18671517)) (.spT (.lf 17345608 17345608) (.lf 18519072 18662475)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩ ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23587464 23587464) (.lf 28562870 28562870)) (.spT (.lf 23571152 23571152) (.lf 28547983 28547983))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12358716 12358716) (.lf 14847670 14847670)) (.spT (.lf 12349041 12349041) (.lf 14838357 14838357))) (.spC (.spT (.lf 17336625 17336625) (.lf 18510034 18653473)) (.spT (.lf 17327673 17327673) (.lf 18501000 18644439)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12339395 12339395) (.lf 14829074 14829074)) (.spT (.lf 12329777 12329777) (.lf 14819821 14819821))) (.spC (.spT (.lf 17318753 17318753) (.lf 18491967 18634171)) (.spT (.lf 17309864 17309864) (.lf 18482942 18625146)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_143_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23554983 23554983) (.lf 28533253 28533253)) (.spT (.lf 23538957 23538957) (.lf 28518678 28518678))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_143 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12477055 12477055) (.lf 14961802 14961802)) (.spT (.lf 12467032 12467032) (.lf 14952121 14952121))) (.spC (.spT (.lf 17446548 17446548) (.lf 18616659 18757633)) (.spT (.lf 17437209 17437209) (.lf 18607578 18748551)))) (.spT (.spC (.spT (.lf 12457039 12457039) (.lf 14942471 14942471)) (.spT (.lf 12447076 12447076) (.lf 14932852 14932852))) (.spC (.spT (.lf 17427902 17427902) (.lf 18598479 18739430)) (.spT (.lf 17418629 17418629) (.lf 18589406 18730358))))) (.spC (.spT (.lf 23654168 23654168) (.lf 28624003 28624003)) (.spT (.lf 23637271 23637271) (.lf 28608479 28608479)))) (.spT (.spC (.spT (.spC (.spT (.lf 12437142 12437142) (.lf 14923265 14923265)) (.spT (.lf 12427237 12427237) (.lf 14913709 14913709))) (.spC (.spT (.lf 17409388 17409388) (.lf 18584589 18719577)) (.spT (.lf 17400180 17400180) (.lf 18575515 18710502)))) (.spT (.spC (.spT (.lf 12417362 12417362) (.lf 14904183 14904183)) (.spT (.lf 12407515 12407515) (.lf 14894688 14894688))) (.spC (.spT (.lf 17391004 17391004) (.lf 18559781 18701403)) (.spT (.lf 17381861 17381861) (.lf 18550724 18692345))))) (.spC (.spT (.lf 23620522 23620522) (.lf 28593116 28593116)) (.spT (.lf 23603920 23603920) (.lf 28577914 28577914))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12397698 12397698) (.lf 14885224 14885224)) (.spT (.lf 12387909 12387909) (.lf 14875790 14875790))) (.spC (.spT (.lf 17372750 17372750) (.lf 18546209 18689635)) (.spT (.lf 17363671 17363671) (.lf 18537157 18680584)))) (.spT (.spC (.spT (.lf 12378149 12378149) (.lf 14866387 14866387)) (.spT (.lf 12368418 12368418) (.lf 14857013 14857013))) (.spC (.spT (.lf 17354624 17354624) (.lf 18528115 18671517)) (.spT (.lf 17345608 17345608) (.lf 18519072 18662475))))) (.spC (.spT (.lf 23587464 23587464) (.lf 28562870 28562870)) (.spT (.lf 23571152 23571152) (.lf 28547983 28547983)))) (.spT (.spC (.spT (.spC (.spT (.lf 12358716 12358716) (.lf 14847670 14847670)) (.spT (.lf 12349041 12349041) (.lf 14838357 14838357))) (.spC (.spT (.lf 17336625 17336625) (.lf 18510034 18653473)) (.spT (.lf 17327673 17327673) (.lf 18501000 18644439)))) (.spT (.spC (.spT (.lf 12339395 12339395) (.lf 14829074 14829074)) (.spT (.lf 12329777 12329777) (.lf 14819821 14819821))) (.spC (.spT (.lf 17318753 17318753) (.lf 18491967 18634171)) (.spT (.lf 17309864 17309864) (.lf 18482942 18625146))))) (.spC (.spT (.lf 23554983 23554983) (.lf 28533253 28533253)) (.spT (.lf 23538957 23538957) (.lf 28518678 28518678)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221438499039405300022287269888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221361127786949963755106074624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221322442160722295621515476992, 0, true⟩) (by decide +kernel) c4_B0a_sub_143_p0 c4_B0a_sub_143_p1) c4_B0a_sub_143_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221399813413177631888696672256, 0, true⟩) (by decide +kernel) c4_B0a_sub_143_p3 c4_B0a_sub_143_p4) c4_B0a_sub_143_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221515870291860636289468465152, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221477184665632968155877867520, 0, true⟩) (by decide +kernel) c4_B0a_sub_143_p6 c4_B0a_sub_143_p7) c4_B0a_sub_143_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423221554555918088304423059062784, 0, true⟩) (by decide +kernel) c4_B0a_sub_143_p9 c4_B0a_sub_143_p10) c4_B0a_sub_143_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423220974271524673282419200098304, 0, true⟩ ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12641549 12641549) (.lf 15121063 15121063)) (.spT (.lf 12631035 12631035) (.lf 15110863 15110863))) (.spC (.spT (.lf 17600577 17600577) (.lf 18765933 18912573)) (.spT (.lf 17590692 17590692) (.lf 18756765 18903406)))) (.spT (.spC (.spT (.lf 12620553 12620553) (.lf 15100697 15100697)) (.spT (.lf 12610102 12610102) (.lf 15090564 15090564))) (.spC (.spT (.lf 17580841 17580841) (.lf 18749936 18890531)) (.spT (.lf 17571025 17571025) (.lf 18740789 18881385))))) (.spC (.spT (.lf 23794808 23794808) (.lf 28754150 28754150)) (.spT (.lf 23776685 23776685) (.lf 28737290 28737290)))) (.spT (.spC (.spT (.spC (.spT (.lf 12599683 12599683) (.lf 15080464 15080464)) (.spT (.lf 12589295 12589295) (.lf 15070397 15070397))) (.spC (.spT (.lf 17561245 17561245) (.lf 18729294 18871131)) (.spT (.lf 17551499 17551499) (.lf 18720149 18861986)))) (.spT (.spC (.spT (.lf 12578938 12578938) (.lf 15060363 15060363)) (.spT (.lf 12568612 12568612) (.lf 15050362 15050362))) (.spC (.spT (.lf 17541787 17541787) (.lf 18710950 18852765)) (.spT (.lf 17532111 17532111) (.lf 18701814 18843628))))) (.spC (.spT (.lf 23758720 23758720) (.lf 28720602 28720602)) (.spT (.lf 23740911 23740911) (.lf 28704084 28704084))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12558318 12558318) (.lf 15040393 15040393)) (.spT (.lf 12548053 12548053) (.lf 15030457 15030457))) (.spC (.spT (.lf 17522468 17522468) (.lf 18688930 18832430)) (.spT (.lf 17512860 17512860) (.lf 18679804 18823305)))) (.spT (.spC (.spT (.lf 12537820 12537820) (.lf 15020553 15020553)) (.spT (.lf 12527617 12527617) (.lf 15010681 15010681))) (.spC (.spT (.lf 17503286 17503286) (.lf 18670719 18814186)) (.spT (.lf 17493745 17493745) (.lf 18661607 18805074))))) (.spC (.spT (.lf 23723257 23723257) (.lf 28687736 28687736)) (.spT (.lf 23705757 23705757) (.lf 28671554 28671554)))) (.spT (.spC (.spT (.spC (.spT (.lf 12517444 12517444) (.lf 15000841 15000841)) (.spT (.lf 12507302 12507302) (.lf 14991034 14991034))) (.spC (.spT (.lf 17484239 17484239) (.lf 18652481 18795999)) (.spT (.lf 17474766 17474766) (.lf 18643378 18786896)))) (.spT (.spC (.spT (.lf 12497189 12497189) (.lf 14981258 14981258)) (.spT (.lf 12487107 12487107) (.lf 14971514 14971514))) (.spC (.spT (.lf 17465327 17465327) (.lf 18634275 18777759)) (.spT (.lf 17455921 17455921) (.lf 18625185 18768670))))) (.spC (.spT (.lf 23688410 23688410) (.lf 28655539 28655539)) (.spT (.lf 23671214 23671214) (.lf 28639689 28639689)))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423221283756534494627487924879360, 0, true⟩ ⟨6277101735386680763835789423221593241544315972556649660416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12477055 12477055) (.lf 14961802 14961802)) (.spT (.lf 12467032 12467032) (.lf 14952121 14952121))) (.spC (.spT (.lf 17446548 17446548) (.lf 18616659 18757633)) (.spT (.lf 17437209 17437209) (.lf 18607578 18748551)))) (.spT (.spC (.spT (.lf 12457039 12457039) (.lf 14942471 14942471)) (.spT (.lf 12447076 12447076) (.lf 14932852 14932852))) (.spC (.spT (.lf 17427902 17427902) (.lf 18598479 18739430)) (.spT (.lf 17418629 17418629) (.lf 18589406 18730358))))) (.spC (.spT (.lf 23654168 23654168) (.lf 28624003 28624003)) (.spT (.lf 23637271 23637271) (.lf 28608479 28608479)))) (.spT (.spC (.spT (.spC (.spT (.lf 12437142 12437142) (.lf 14923265 14923265)) (.spT (.lf 12427237 12427237) (.lf 14913709 14913709))) (.spC (.spT (.lf 17409388 17409388) (.lf 18584589 18719577)) (.spT (.lf 17400180 17400180) (.lf 18575515 18710502)))) (.spT (.spC (.spT (.lf 12417362 12417362) (.lf 14904183 14904183)) (.spT (.lf 12407515 12407515) (.lf 14894688 14894688))) (.spC (.spT (.lf 17391004 17391004) (.lf 18559781 18701403)) (.spT (.lf 17381861 17381861) (.lf 18550724 18692345))))) (.spC (.spT (.lf 23620522 23620522) (.lf 28593116 28593116)) (.spT (.lf 23603920 23603920) (.lf 28577914 28577914))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12397698 12397698) (.lf 14885224 14885224)) (.spT (.lf 12387909 12387909) (.lf 14875790 14875790))) (.spC (.spT (.lf 17372750 17372750) (.lf 18546209 18689635)) (.spT (.lf 17363671 17363671) (.lf 18537157 18680584)))) (.spT (.spC (.spT (.lf 12378149 12378149) (.lf 14866387 14866387)) (.spT (.lf 12368418 12368418) (.lf 14857013 14857013))) (.spC (.spT (.lf 17354624 17354624) (.lf 18528115 18671517)) (.spT (.lf 17345608 17345608) (.lf 18519072 18662475))))) (.spC (.spT (.lf 23587464 23587464) (.lf 28562870 28562870)) (.spT (.lf 23571152 23571152) (.lf 28547983 28547983)))) (.spT (.spC (.spT (.spC (.spT (.lf 12358716 12358716) (.lf 14847670 14847670)) (.spT (.lf 12349041 12349041) (.lf 14838357 14838357))) (.spC (.spT (.lf 17336625 17336625) (.lf 18510034 18653473)) (.spT (.lf 17327673 17327673) (.lf 18501000 18644439)))) (.spT (.spC (.spT (.lf 12339395 12339395) (.lf 14829074 14829074)) (.spT (.lf 12329777 12329777) (.lf 14819821 14819821))) (.spC (.spT (.lf 17318753 17318753) (.lf 18491967 18634171)) (.spT (.lf 17309864 17309864) (.lf 18482942 18625146))))) (.spC (.spT (.lf 23554983 23554983) (.lf 28533253 28533253)) (.spT (.lf 23538957 23538957) (.lf 28518678 28518678)))))) = true) :=
  ⟨c4_B0a_sub_142, c4_B0a_sub_143⟩
