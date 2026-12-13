-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P07_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:20:35.431685+00:00
-- url     : https://prove2.me/submissions/c8fc397f-e17a-4b62-bb1e-6bc6377f40fd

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

private theorem c4_B0a_sub_113_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217125051715020303126935633920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9190644 9190644) (.lf 9780196 9840511)) (.spT (.lf 9184392 9184392) (.lf 9770645 9830960))) (.lf 12275184 12275184)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217125051715020303126935633920, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9178152 9178152) (.lf 9765888 9826210)) (.spT (.lf 9171924 9171924) (.lf 9761117 9821439))) (.lf 12262387 12262387)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14745319 14745319) (.lf 15924091 16031009)) (.spT (.lf 14732267 14732267) (.lf 15916312 16023230))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217163737341247971260526231552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9165709 9165709) (.lf 9756297 9812435)) (.spT (.lf 9159507 9159507) (.lf 9746770 9802908))) (.lf 12249644 12249644)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217163737341247971260526231552, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9153317 9153317) (.lf 9742020 9798170)) (.spT (.lf 9147139 9147139) (.lf 9737261 9793410))) (.lf 12236957 12236957)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14719275 14719275) (.lf 15900692 16002748)) (.spT (.lf 14706342 14706342) (.lf 15892928 15994984))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20913802 20913802) (.lf 25853816 25853816)) (.spT (.lf 20886568 20886568) (.lf 25825581 25825581))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217202422967475639394116829184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9140974 9140974) (.lf 9728155 9784331)) (.spT (.lf 9134821 9134821) (.lf 9723400 9779576))) (.lf 12224325 12224325)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217202422967475639394116829184, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9128680 9128680) (.lf 9718660 9774853)) (.spT (.lf 9122551 9122551) (.lf 9709164 9765358))) (.lf 12211748 12211748)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14693469 14693469) (.lf 15878070 15980092)) (.spT (.lf 14680654 14680654) (.lf 15862564 15964586))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217241108593703307527707426816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9116435 9116435) (.lf 9704472 9760707)) (.spT (.lf 9110331 9110331) (.lf 9699729 9755964))) (.lf 12199224 12199224)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217241108593703307527707426816, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9104239 9104239) (.lf 9694995 9751242)) (.spT (.lf 9098159 9098159) (.lf 9685518 9741765))) (.lf 12186755 12186755)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14667899 14667899) (.lf 15847149 15949135)) (.spT (.lf 14655201 14655201) (.lf 15839411 15941397))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_113_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20859616 20859616) (.lf 25797665 25797665)) (.spT (.lf 20832942 20832942) (.lf 25770062 25770062))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_113 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9190644 9190644) (.lf 9780196 9840511)) (.spT (.lf 9184392 9184392) (.lf 9770645 9830960))) (.lf 12275184 12275184)) (.spT (.spC (.spT (.lf 9178152 9178152) (.lf 9765888 9826210)) (.spT (.lf 9171924 9171924) (.lf 9761117 9821439))) (.lf 12262387 12262387))) (.spC (.spT (.lf 14745319 14745319) (.lf 15924091 16031009)) (.spT (.lf 14732267 14732267) (.lf 15916312 16023230)))) (.spT (.spC (.spT (.spC (.spT (.lf 9165709 9165709) (.lf 9756297 9812435)) (.spT (.lf 9159507 9159507) (.lf 9746770 9802908))) (.lf 12249644 12249644)) (.spT (.spC (.spT (.lf 9153317 9153317) (.lf 9742020 9798170)) (.spT (.lf 9147139 9147139) (.lf 9737261 9793410))) (.lf 12236957 12236957))) (.spC (.spT (.lf 14719275 14719275) (.lf 15900692 16002748)) (.spT (.lf 14706342 14706342) (.lf 15892928 15994984))))) (.spC (.spT (.lf 20913802 20913802) (.lf 25853816 25853816)) (.spT (.lf 20886568 20886568) (.lf 25825581 25825581)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9140974 9140974) (.lf 9728155 9784331)) (.spT (.lf 9134821 9134821) (.lf 9723400 9779576))) (.lf 12224325 12224325)) (.spT (.spC (.spT (.lf 9128680 9128680) (.lf 9718660 9774853)) (.spT (.lf 9122551 9122551) (.lf 9709164 9765358))) (.lf 12211748 12211748))) (.spC (.spT (.lf 14693469 14693469) (.lf 15878070 15980092)) (.spT (.lf 14680654 14680654) (.lf 15862564 15964586)))) (.spT (.spC (.spT (.spC (.spT (.lf 9116435 9116435) (.lf 9704472 9760707)) (.spT (.lf 9110331 9110331) (.lf 9699729 9755964))) (.lf 12199224 12199224)) (.spT (.spC (.spT (.lf 9104239 9104239) (.lf 9694995 9751242)) (.spT (.lf 9098159 9098159) (.lf 9685518 9741765))) (.lf 12186755 12186755))) (.spC (.spT (.lf 14667899 14667899) (.lf 15847149 15949135)) (.spT (.lf 14655201 14655201) (.lf 15839411 15941397))))) (.spC (.spT (.lf 20859616 20859616) (.lf 25797665 25797665)) (.spT (.lf 20832942 20832942) (.lf 25770062 25770062))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217183080154361805327321530368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217144394528134137193730932736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217125051715020303126935633920, 0, true⟩) (by decide +kernel) c4_B0a_sub_113_p0 c4_B0a_sub_113_p1) c4_B0a_sub_113_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217163737341247971260526231552, 0, true⟩) (by decide +kernel) c4_B0a_sub_113_p3 c4_B0a_sub_113_p4) c4_B0a_sub_113_p5)) c4_B0a_sub_113_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217221765780589473460912128000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217202422967475639394116829184, 0, true⟩) (by decide +kernel) c4_B0a_sub_113_p7 c4_B0a_sub_113_p8) c4_B0a_sub_113_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217241108593703307527707426816, 0, true⟩) (by decide +kernel) c4_B0a_sub_113_p10 c4_B0a_sub_113_p11) c4_B0a_sub_113_p12)) c4_B0a_sub_113_p13))

private theorem c4_B0a_sub_114_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217279794219930975661298024448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9092090 9092090) (.lf 9680666 9738184)) (.spT (.lf 9086034 9086034) (.lf 9675934 9733453))) (.lf 12174339 12174339)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217279794219930975661298024448, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9079990 9079990) (.lf 9668823 9726332)) (.spT (.lf 9073958 9073958) (.lf 9664106 9721615))) (.lf 12161977 12161977)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14642562 14642562) (.lf 15823712 15932194)) (.spT (.lf 14629980 14629980) (.lf 15808274 15916756))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217318479846158643794888622080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9067938 9067938) (.lf 9654788 9712349)) (.spT (.lf 9061930 9061930) (.lf 9650076 9707637))) (.lf 12149667 12149667)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217318479846158643794888622080, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9055933 9055933) (.lf 9645350 9702928)) (.spT (.lf 9049948 9049948) (.lf 9635940 9693518))) (.lf 12137411 12137411)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14617455 14617455) (.lf 15795927 15901475)) (.spT (.lf 14604988 14604988) (.lf 15788211 15893758))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20806545 20806545) (.lf 25742770 25742770)) (.spT (.lf 20780420 20780420) (.lf 25715784 25715784))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217357165472386311928479219712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9043975 9043975) (.lf 9631624 9689326)) (.spT (.lf 9038014 9038014) (.lf 9626923 9684625))) (.lf 12125206 12125206)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217357165472386311928479219712, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9032064 9032064) (.lf 9617536 9675249)) (.spT (.lf 9026126 9026126) (.lf 9612839 9670553))) (.lf 12113054 12113054)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14592577 14592577) (.lf 15772714 15878334)) (.spT (.lf 14580222 14580222) (.lf 15757303 15862923))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217395851098613980062069817344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9020200 9020200) (.lf 9608235 9666005)) (.spT (.lf 9014286 9014286) (.lf 9603545 9661316))) (.lf 12100953 12100953)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217395851098613980062069817344, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9008382 9008382) (.lf 9594174 9653749)) (.spT (.lf 9002491 9002491) (.lf 9589487 9644375))) (.lf 12088904 12088904)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14567923 14567923) (.lf 15749778 15855368)) (.spT (.lf 14555680 14555680) (.lf 15734397 15839987))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_114_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20754564 20754564) (.lf 25689101 25689101)) (.spT (.spC (.lf 20673612 20839865) (.lf 20722618 20722618)) (.lf 25662718 25662718))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_114 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9092090 9092090) (.lf 9680666 9738184)) (.spT (.lf 9086034 9086034) (.lf 9675934 9733453))) (.lf 12174339 12174339)) (.spT (.spC (.spT (.lf 9079990 9079990) (.lf 9668823 9726332)) (.spT (.lf 9073958 9073958) (.lf 9664106 9721615))) (.lf 12161977 12161977))) (.spC (.spT (.lf 14642562 14642562) (.lf 15823712 15932194)) (.spT (.lf 14629980 14629980) (.lf 15808274 15916756)))) (.spT (.spC (.spT (.spC (.spT (.lf 9067938 9067938) (.lf 9654788 9712349)) (.spT (.lf 9061930 9061930) (.lf 9650076 9707637))) (.lf 12149667 12149667)) (.spT (.spC (.spT (.lf 9055933 9055933) (.lf 9645350 9702928)) (.spT (.lf 9049948 9049948) (.lf 9635940 9693518))) (.lf 12137411 12137411))) (.spC (.spT (.lf 14617455 14617455) (.lf 15795927 15901475)) (.spT (.lf 14604988 14604988) (.lf 15788211 15893758))))) (.spC (.spT (.lf 20806545 20806545) (.lf 25742770 25742770)) (.spT (.lf 20780420 20780420) (.lf 25715784 25715784)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9043975 9043975) (.lf 9631624 9689326)) (.spT (.lf 9038014 9038014) (.lf 9626923 9684625))) (.lf 12125206 12125206)) (.spT (.spC (.spT (.lf 9032064 9032064) (.lf 9617536 9675249)) (.spT (.lf 9026126 9026126) (.lf 9612839 9670553))) (.lf 12113054 12113054))) (.spC (.spT (.lf 14592577 14592577) (.lf 15772714 15878334)) (.spT (.lf 14580222 14580222) (.lf 15757303 15862923)))) (.spT (.spC (.spT (.spC (.spT (.lf 9020200 9020200) (.lf 9608235 9666005)) (.spT (.lf 9014286 9014286) (.lf 9603545 9661316))) (.lf 12100953 12100953)) (.spT (.spC (.spT (.lf 9008382 9008382) (.lf 9594174 9653749)) (.spT (.lf 9002491 9002491) (.lf 9589487 9644375))) (.lf 12088904 12088904))) (.spC (.spT (.lf 14567923 14567923) (.lf 15749778 15855368)) (.spT (.lf 14555680 14555680) (.lf 15734397 15839987))))) (.spC (.spT (.lf 20754564 20754564) (.lf 25689101 25689101)) (.spT (.spC (.lf 20673612 20839865) (.lf 20722618 20722618)) (.lf 25662718 25662718))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217337822659272477861683920896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217299137033044809728093323264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217279794219930975661298024448, 0, true⟩) (by decide +kernel) c4_B0a_sub_114_p0 c4_B0a_sub_114_p1) c4_B0a_sub_114_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217318479846158643794888622080, 0, true⟩) (by decide +kernel) c4_B0a_sub_114_p3 c4_B0a_sub_114_p4) c4_B0a_sub_114_p5)) c4_B0a_sub_114_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217376508285500145995274518528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217357165472386311928479219712, 0, true⟩) (by decide +kernel) c4_B0a_sub_114_p7 c4_B0a_sub_114_p8) c4_B0a_sub_114_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217395851098613980062069817344, 0, true⟩) (by decide +kernel) c4_B0a_sub_114_p10 c4_B0a_sub_114_p11) c4_B0a_sub_114_p12)) c4_B0a_sub_114_p13))

private theorem c4_B0a_sub_115_p0 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217434536724841648195660414976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8996611 8996611) (.lf 9584793 9644539)) (.spT (.lf 8990742 8990742) (.lf 9575433 9635179))) (.lf 12076907 12076907)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p1 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217434536724841648195660414976, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8984885 8984885) (.lf 9570767 9630517)) (.spT (.lf 8979039 8979039) (.lf 9566091 9621166))) (.lf 12064960 12064960)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p2 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14543492 14543492) (.lf 15726699 15829970)) (.spT (.lf 14531359 14531359) (.lf 15711349 15814619))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p3 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217473222351069316329251012608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8973205 8973205) (.lf 9561481 9620109)) (.spT (.lf 8967382 8967382) (.lf 9552139 9610767))) (.lf 12053064 12053064)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p4 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217473222351069316329251012608, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8961570 8961570) (.lf 9547482 9606120)) (.spT (.lf 8955769 8955769) (.lf 9542818 9601456))) (.lf 12041218 12041218)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p5 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14519281 14519281) (.lf 15703774 15805848)) (.spT (.lf 14507257 14507257) (.lf 15688446 15790520))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p6 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 20709955 20709955) (.lf 20697358 20697358)) (.lf 25636632 25636632)) (.spT (.spC (.lf 20684825 20684825) (.lf 20672356 20672356)) (.lf 25610839 25610839))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p7 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217511907977296984462841610240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8949980 8949980) (.lf 9538156 9595724)) (.spT (.lf 8944202 8944202) (.lf 9533497 9591065))) (.lf 12029422 12029422)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p8 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217511907977296984462841610240, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8938435 8938435) (.lf 9524187 9581762)) (.spT (.lf 8932679 8932679) (.lf 9519532 9577107))) (.lf 12017676 12017676)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p9 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14495288 14495288) (.lf 15673114 15776435)) (.spT (.lf 14483372 14483372) (.lf 15665465 15768786))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p10 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217550593603524652596432207872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8926935 8926935) (.lf 9514949 9572581)) (.spT (.lf 8921201 8921201) (.lf 9510298 9567930))) (.lf 12005979 12005979)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p11 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217550593603524652596432207872, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8915479 8915479) (.lf 9501011 9558650)) (.spT (.lf 8909767 8909767) (.lf 9496365 9554004))) (.lf 11994332 11994332)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p12 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14471510 14471510) (.lf 15655507 15758802)) (.spT (.lf 14459700 14459700) (.lf 15640226 15743521))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_115_p13 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 20659952 20659952) (.lf 20647612 20647612)) (.lf 25585335 25585335)) (.spT (.spC (.lf 20635335 20635335) (.lf 20623121 20623121)) (.lf 25560118 25560118))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_115 :
    evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8996611 8996611) (.lf 9584793 9644539)) (.spT (.lf 8990742 8990742) (.lf 9575433 9635179))) (.lf 12076907 12076907)) (.spT (.spC (.spT (.lf 8984885 8984885) (.lf 9570767 9630517)) (.spT (.lf 8979039 8979039) (.lf 9566091 9621166))) (.lf 12064960 12064960))) (.spC (.spT (.lf 14543492 14543492) (.lf 15726699 15829970)) (.spT (.lf 14531359 14531359) (.lf 15711349 15814619)))) (.spT (.spC (.spT (.spC (.spT (.lf 8973205 8973205) (.lf 9561481 9620109)) (.spT (.lf 8967382 8967382) (.lf 9552139 9610767))) (.lf 12053064 12053064)) (.spT (.spC (.spT (.lf 8961570 8961570) (.lf 9547482 9606120)) (.spT (.lf 8955769 8955769) (.lf 9542818 9601456))) (.lf 12041218 12041218))) (.spC (.spT (.lf 14519281 14519281) (.lf 15703774 15805848)) (.spT (.lf 14507257 14507257) (.lf 15688446 15790520))))) (.spC (.spT (.spC (.lf 20709955 20709955) (.lf 20697358 20697358)) (.lf 25636632 25636632)) (.spT (.spC (.lf 20684825 20684825) (.lf 20672356 20672356)) (.lf 25610839 25610839)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8949980 8949980) (.lf 9538156 9595724)) (.spT (.lf 8944202 8944202) (.lf 9533497 9591065))) (.lf 12029422 12029422)) (.spT (.spC (.spT (.lf 8938435 8938435) (.lf 9524187 9581762)) (.spT (.lf 8932679 8932679) (.lf 9519532 9577107))) (.lf 12017676 12017676))) (.spC (.spT (.lf 14495288 14495288) (.lf 15673114 15776435)) (.spT (.lf 14483372 14483372) (.lf 15665465 15768786)))) (.spT (.spC (.spT (.spC (.spT (.lf 8926935 8926935) (.lf 9514949 9572581)) (.spT (.lf 8921201 8921201) (.lf 9510298 9567930))) (.lf 12005979 12005979)) (.spT (.spC (.spT (.lf 8915479 8915479) (.lf 9501011 9558650)) (.spT (.lf 8909767 8909767) (.lf 9496365 9554004))) (.lf 11994332 11994332))) (.spC (.spT (.lf 14471510 14471510) (.lf 15655507 15758802)) (.spT (.lf 14459700 14459700) (.lf 15640226 15743521))))) (.spC (.spT (.spC (.lf 20659952 20659952) (.lf 20647612 20647612)) (.lf 25585335 25585335)) (.spT (.spC (.lf 20635335 20635335) (.lf 20623121 20623121)) (.lf 25560118 25560118))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217492565164183150396046311424, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217453879537955482262455713792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217434536724841648195660414976, 0, true⟩) (by decide +kernel) c4_B0a_sub_115_p0 c4_B0a_sub_115_p1) c4_B0a_sub_115_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217473222351069316329251012608, 0, true⟩) (by decide +kernel) c4_B0a_sub_115_p3 c4_B0a_sub_115_p4) c4_B0a_sub_115_p5)) c4_B0a_sub_115_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217531250790410818529636909056, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217511907977296984462841610240, 0, true⟩) (by decide +kernel) c4_B0a_sub_115_p7 c4_B0a_sub_115_p8) c4_B0a_sub_115_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423217550593603524652596432207872, 0, true⟩) (by decide +kernel) c4_B0a_sub_115_p10 c4_B0a_sub_115_p11) c4_B0a_sub_115_p12)) c4_B0a_sub_115_p13))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217105708901906469060140335104, 0, true⟩ ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9190644 9190644) (.lf 9780196 9840511)) (.spT (.lf 9184392 9184392) (.lf 9770645 9830960))) (.lf 12275184 12275184)) (.spT (.spC (.spT (.lf 9178152 9178152) (.lf 9765888 9826210)) (.spT (.lf 9171924 9171924) (.lf 9761117 9821439))) (.lf 12262387 12262387))) (.spC (.spT (.lf 14745319 14745319) (.lf 15924091 16031009)) (.spT (.lf 14732267 14732267) (.lf 15916312 16023230)))) (.spT (.spC (.spT (.spC (.spT (.lf 9165709 9165709) (.lf 9756297 9812435)) (.spT (.lf 9159507 9159507) (.lf 9746770 9802908))) (.lf 12249644 12249644)) (.spT (.spC (.spT (.lf 9153317 9153317) (.lf 9742020 9798170)) (.spT (.lf 9147139 9147139) (.lf 9737261 9793410))) (.lf 12236957 12236957))) (.spC (.spT (.lf 14719275 14719275) (.lf 15900692 16002748)) (.spT (.lf 14706342 14706342) (.lf 15892928 15994984))))) (.spC (.spT (.lf 20913802 20913802) (.lf 25853816 25853816)) (.spT (.lf 20886568 20886568) (.lf 25825581 25825581)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9140974 9140974) (.lf 9728155 9784331)) (.spT (.lf 9134821 9134821) (.lf 9723400 9779576))) (.lf 12224325 12224325)) (.spT (.spC (.spT (.lf 9128680 9128680) (.lf 9718660 9774853)) (.spT (.lf 9122551 9122551) (.lf 9709164 9765358))) (.lf 12211748 12211748))) (.spC (.spT (.lf 14693469 14693469) (.lf 15878070 15980092)) (.spT (.lf 14680654 14680654) (.lf 15862564 15964586)))) (.spT (.spC (.spT (.spC (.spT (.lf 9116435 9116435) (.lf 9704472 9760707)) (.spT (.lf 9110331 9110331) (.lf 9699729 9755964))) (.lf 12199224 12199224)) (.spT (.spC (.spT (.lf 9104239 9104239) (.lf 9694995 9751242)) (.spT (.lf 9098159 9098159) (.lf 9685518 9741765))) (.lf 12186755 12186755))) (.spC (.spT (.lf 14667899 14667899) (.lf 15847149 15949135)) (.spT (.lf 14655201 14655201) (.lf 15839411 15941397))))) (.spC (.spT (.lf 20859616 20859616) (.lf 25797665 25797665)) (.spT (.lf 20832942 20832942) (.lf 25770062 25770062))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217260451406817141594502725632, 0, true⟩ ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9092090 9092090) (.lf 9680666 9738184)) (.spT (.lf 9086034 9086034) (.lf 9675934 9733453))) (.lf 12174339 12174339)) (.spT (.spC (.spT (.lf 9079990 9079990) (.lf 9668823 9726332)) (.spT (.lf 9073958 9073958) (.lf 9664106 9721615))) (.lf 12161977 12161977))) (.spC (.spT (.lf 14642562 14642562) (.lf 15823712 15932194)) (.spT (.lf 14629980 14629980) (.lf 15808274 15916756)))) (.spT (.spC (.spT (.spC (.spT (.lf 9067938 9067938) (.lf 9654788 9712349)) (.spT (.lf 9061930 9061930) (.lf 9650076 9707637))) (.lf 12149667 12149667)) (.spT (.spC (.spT (.lf 9055933 9055933) (.lf 9645350 9702928)) (.spT (.lf 9049948 9049948) (.lf 9635940 9693518))) (.lf 12137411 12137411))) (.spC (.spT (.lf 14617455 14617455) (.lf 15795927 15901475)) (.spT (.lf 14604988 14604988) (.lf 15788211 15893758))))) (.spC (.spT (.lf 20806545 20806545) (.lf 25742770 25742770)) (.spT (.lf 20780420 20780420) (.lf 25715784 25715784)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9043975 9043975) (.lf 9631624 9689326)) (.spT (.lf 9038014 9038014) (.lf 9626923 9684625))) (.lf 12125206 12125206)) (.spT (.spC (.spT (.lf 9032064 9032064) (.lf 9617536 9675249)) (.spT (.lf 9026126 9026126) (.lf 9612839 9670553))) (.lf 12113054 12113054))) (.spC (.spT (.lf 14592577 14592577) (.lf 15772714 15878334)) (.spT (.lf 14580222 14580222) (.lf 15757303 15862923)))) (.spT (.spC (.spT (.spC (.spT (.lf 9020200 9020200) (.lf 9608235 9666005)) (.spT (.lf 9014286 9014286) (.lf 9603545 9661316))) (.lf 12100953 12100953)) (.spT (.spC (.spT (.lf 9008382 9008382) (.lf 9594174 9653749)) (.spT (.lf 9002491 9002491) (.lf 9589487 9644375))) (.lf 12088904 12088904))) (.spC (.spT (.lf 14567923 14567923) (.lf 15749778 15855368)) (.spT (.lf 14555680 14555680) (.lf 15734397 15839987))))) (.spC (.spT (.lf 20754564 20754564) (.lf 25689101 25689101)) (.spT (.spC (.lf 20673612 20839865) (.lf 20722618 20722618)) (.lf 25662718 25662718))))) = true) ∧
    (evalC4Tree fn4_B0a_s1_0 ⟨6277101735386680763835789423217415193911727814128865116160, 0, true⟩ ⟨6277101735386680763835789423217569936416638486663227506688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8996611 8996611) (.lf 9584793 9644539)) (.spT (.lf 8990742 8990742) (.lf 9575433 9635179))) (.lf 12076907 12076907)) (.spT (.spC (.spT (.lf 8984885 8984885) (.lf 9570767 9630517)) (.spT (.lf 8979039 8979039) (.lf 9566091 9621166))) (.lf 12064960 12064960))) (.spC (.spT (.lf 14543492 14543492) (.lf 15726699 15829970)) (.spT (.lf 14531359 14531359) (.lf 15711349 15814619)))) (.spT (.spC (.spT (.spC (.spT (.lf 8973205 8973205) (.lf 9561481 9620109)) (.spT (.lf 8967382 8967382) (.lf 9552139 9610767))) (.lf 12053064 12053064)) (.spT (.spC (.spT (.lf 8961570 8961570) (.lf 9547482 9606120)) (.spT (.lf 8955769 8955769) (.lf 9542818 9601456))) (.lf 12041218 12041218))) (.spC (.spT (.lf 14519281 14519281) (.lf 15703774 15805848)) (.spT (.lf 14507257 14507257) (.lf 15688446 15790520))))) (.spC (.spT (.spC (.lf 20709955 20709955) (.lf 20697358 20697358)) (.lf 25636632 25636632)) (.spT (.spC (.lf 20684825 20684825) (.lf 20672356 20672356)) (.lf 25610839 25610839)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8949980 8949980) (.lf 9538156 9595724)) (.spT (.lf 8944202 8944202) (.lf 9533497 9591065))) (.lf 12029422 12029422)) (.spT (.spC (.spT (.lf 8938435 8938435) (.lf 9524187 9581762)) (.spT (.lf 8932679 8932679) (.lf 9519532 9577107))) (.lf 12017676 12017676))) (.spC (.spT (.lf 14495288 14495288) (.lf 15673114 15776435)) (.spT (.lf 14483372 14483372) (.lf 15665465 15768786)))) (.spT (.spC (.spT (.spC (.spT (.lf 8926935 8926935) (.lf 9514949 9572581)) (.spT (.lf 8921201 8921201) (.lf 9510298 9567930))) (.lf 12005979 12005979)) (.spT (.spC (.spT (.lf 8915479 8915479) (.lf 9501011 9558650)) (.spT (.lf 8909767 8909767) (.lf 9496365 9554004))) (.lf 11994332 11994332))) (.spC (.spT (.lf 14471510 14471510) (.lf 15655507 15758802)) (.spT (.lf 14459700 14459700) (.lf 15640226 15743521))))) (.spC (.spT (.spC (.lf 20659952 20659952) (.lf 20647612 20647612)) (.lf 25585335 25585335)) (.spT (.spC (.lf 20635335 20635335) (.lf 20623121 20623121)) (.lf 25560118 25560118))))) = true) :=
  ⟨c4_B0a_sub_113, c4_B0a_sub_114, c4_B0a_sub_115⟩
