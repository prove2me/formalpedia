-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0c_P09_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:31:05.355985+00:00
-- url     : https://prove2.me/submissions/c6f0b0a0-9970-4900-8092-06462b67537b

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
import Definitions.hex_a5.hex_b7.Def_YuHalf_Cert_Data_C4_B0c_Base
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

private theorem c4_B0c_sub_141_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14974047 14974047) (.lf 16061425 16407827)) (.spT (.lf 14953776 14953776) (.lf 16045770 16384345))) (.lf 21329989 21329989)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14933614 14933614) (.lf 16030146 16375446)) (.spT (.lf 14913559 14913559) (.lf 16014522 16352010))) (.lf 21294578 21294578)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26422861 26422861) (.lf 28632950 29274340)) (.spT (.lf 26391381 26391381) (.lf 28604974 29246364))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14893611 14893611) (.lf 15991071 16327645)) (.spT (.lf 14873769 14873769) (.lf 15975470 16312044))) (.lf 21259645 21259645)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14854032 14854032) (.lf 15952088 16292881)) (.spT (.lf 14834399 14834399) (.lf 15936525 16269536))) (.lf 21225184 21225184)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26360419 26360419) (.lf 28563120 29209191)) (.spT (.lf 26329969 26329969) (.lf 28549160 29181270))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14814870 14814870) (.lf 15913180 16247929)) (.spT (.lf 14795444 14795444) (.lf 15897640 16232389))) (.lf 21191188 21191188)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14776121 14776121) (.lf 15877155 16207940)) (.spT (.lf 14756900 14756900) (.lf 15861672 16192458))) (.lf 21157652 21157652)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26300023 26300023) (.lf 28521279 29150648)) (.spT (.lf 26270576 26270576) (.lf 28493440 29122809))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14737779 14737779) (.lf 15846205 16175768)) (.spT (.lf 14718759 14718759) (.lf 15823027 16152590))) (.lf 21124570 21124570)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14699838 14699838) (.lf 15807544 16137208)) (.spT (.lf 14681017 14681017) (.lf 15792122 16114075))) (.lf 21091935 21091935)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_141_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26241621 26241621) (.lf 28469702 29088860)) (.spT (.lf 26213151 26213151) (.lf 28441900 29061057))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_141 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14974047 14974047) (.lf 16061425 16407827)) (.spT (.lf 14953776 14953776) (.lf 16045770 16384345))) (.lf 21329989 21329989)) (.spT (.spC (.spT (.lf 14933614 14933614) (.lf 16030146 16375446)) (.spT (.lf 14913559 14913559) (.lf 16014522 16352010))) (.lf 21294578 21294578))) (.spC (.spT (.lf 26422861 26422861) (.lf 28632950 29274340)) (.spT (.lf 26391381 26391381) (.lf 28604974 29246364)))) (.spT (.spC (.spT (.spC (.spT (.lf 14893611 14893611) (.lf 15991071 16327645)) (.spT (.lf 14873769 14873769) (.lf 15975470 16312044))) (.lf 21259645 21259645)) (.spT (.spC (.spT (.lf 14854032 14854032) (.lf 15952088 16292881)) (.spT (.lf 14834399 14834399) (.lf 15936525 16269536))) (.lf 21225184 21225184))) (.spC (.spT (.lf 26360419 26360419) (.lf 28563120 29209191)) (.spT (.lf 26329969 26329969) (.lf 28549160 29181270))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14814870 14814870) (.lf 15913180 16247929)) (.spT (.lf 14795444 14795444) (.lf 15897640 16232389))) (.lf 21191188 21191188)) (.spT (.spC (.spT (.lf 14776121 14776121) (.lf 15877155 16207940)) (.spT (.lf 14756900 14756900) (.lf 15861672 16192458))) (.lf 21157652 21157652))) (.spC (.spT (.lf 26300023 26300023) (.lf 28521279 29150648)) (.spT (.lf 26270576 26270576) (.lf 28493440 29122809)))) (.spT (.spC (.spT (.spC (.spT (.lf 14737779 14737779) (.lf 15846205 16175768)) (.spT (.lf 14718759 14718759) (.lf 15823027 16152590))) (.lf 21124570 21124570)) (.spT (.spC (.spT (.lf 14699838 14699838) (.lf 15807544 16137208)) (.spT (.lf 14681017 14681017) (.lf 15792122 16114075))) (.lf 21091935 21091935))) (.spC (.spT (.lf 26241621 26241621) (.lf 28469702 29088860)) (.spT (.lf 26213151 26213151) (.lf 28441900 29061057)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩) (by decide +kernel) c4_B0c_sub_141_p0 c4_B0c_sub_141_p1) c4_B0c_sub_141_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩) (by decide +kernel) c4_B0c_sub_141_p3 c4_B0c_sub_141_p4) c4_B0c_sub_141_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩) (by decide +kernel) c4_B0c_sub_141_p6 c4_B0c_sub_141_p7) c4_B0c_sub_141_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩) (by decide +kernel) c4_B0c_sub_141_p9 c4_B0c_sub_141_p10) c4_B0c_sub_141_p11)))

private theorem c4_B0c_sub_142_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14662293 14662293) (.lf 15775515 16099750)) (.spT (.lf 14643668 14643668) (.lf 15752429 16076664))) (.lf 21059742 21059742)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14625139 14625139) (.lf 15737128 16061472)) (.spT (.lf 14606707 14606707) (.lf 15721768 16038431))) (.lf 21027985 21027985)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26185161 26185161) (.lf 28419041 29036203)) (.spT (.lf 26157644 26157644) (.lf 28391261 29008422))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14588370 14588370) (.lf 15706426 16027370)) (.spT (.lf 14570129 14570129) (.lf 15683418 16004363))) (.lf 20996658 20996658)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14551982 14551982) (.lf 15670810 15989158)) (.spT (.lf 14533929 14533929) (.lf 15647899 15966248))) (.lf 20965757 20965757)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26130594 26130594) (.lf 28377479 28983029)) (.spT (.lf 26104007 26104007) (.lf 28349753 28955303))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14515969 14515969) (.lf 15632607 15951317)) (.spT (.lf 14498102 14498102) (.lf 15617356 15936065))) (.lf 20935275 20935275)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14480327 14480327) (.lf 15602104 15912048)) (.spT (.lf 14462644 14462644) (.lf 15586883 15896827))) (.lf 20905207 20905207)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26077875 26077875) (.lf 28335931 28941191)) (.spT (.lf 26052194 26052194) (.lf 28308273 28913532))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14445051 14445051) (.lf 15571661 15883338)) (.spT (.lf 14427548 14427548) (.lf 15548874 15860550))) (.lf 20875549 20875549)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14410136 14410136) (.lf 15541218 15845422)) (.spT (.lf 14392812 14392812) (.lf 15518475 15830260))) (.lf 20846295 20846295)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_142_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26026958 26026958) (.lf 28294443 28888136)) (.spT (.lf 26002162 26002162) (.lf 28266839 28860532))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_142 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14662293 14662293) (.lf 15775515 16099750)) (.spT (.lf 14643668 14643668) (.lf 15752429 16076664))) (.lf 21059742 21059742)) (.spT (.spC (.spT (.lf 14625139 14625139) (.lf 15737128 16061472)) (.spT (.lf 14606707 14606707) (.lf 15721768 16038431))) (.lf 21027985 21027985))) (.spC (.spT (.lf 26185161 26185161) (.lf 28419041 29036203)) (.spT (.lf 26157644 26157644) (.lf 28391261 29008422)))) (.spT (.spC (.spT (.spC (.spT (.lf 14588370 14588370) (.lf 15706426 16027370)) (.spT (.lf 14570129 14570129) (.lf 15683418 16004363))) (.lf 20996658 20996658)) (.spT (.spC (.spT (.lf 14551982 14551982) (.lf 15670810 15989158)) (.spT (.lf 14533929 14533929) (.lf 15647899 15966248))) (.lf 20965757 20965757))) (.spC (.spT (.lf 26130594 26130594) (.lf 28377479 28983029)) (.spT (.lf 26104007 26104007) (.lf 28349753 28955303))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14515969 14515969) (.lf 15632607 15951317)) (.spT (.lf 14498102 14498102) (.lf 15617356 15936065))) (.lf 20935275 20935275)) (.spT (.spC (.spT (.lf 14480327 14480327) (.lf 15602104 15912048)) (.spT (.lf 14462644 14462644) (.lf 15586883 15896827))) (.lf 20905207 20905207))) (.spC (.spT (.lf 26077875 26077875) (.lf 28335931 28941191)) (.spT (.lf 26052194 26052194) (.lf 28308273 28913532)))) (.spT (.spC (.spT (.spC (.spT (.lf 14445051 14445051) (.lf 15571661 15883338)) (.spT (.lf 14427548 14427548) (.lf 15548874 15860550))) (.lf 20875549 20875549)) (.spT (.spC (.spT (.lf 14410136 14410136) (.lf 15541218 15845422)) (.spT (.lf 14392812 14392812) (.lf 15518475 15830260))) (.lf 20846295 20846295))) (.spC (.spT (.lf 26026958 26026958) (.lf 28294443 28888136)) (.spT (.lf 26002162 26002162) (.lf 28266839 28860532)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩) (by decide +kernel) c4_B0c_sub_142_p0 c4_B0c_sub_142_p1) c4_B0c_sub_142_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩) (by decide +kernel) c4_B0c_sub_142_p3 c4_B0c_sub_142_p4) c4_B0c_sub_142_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩) (by decide +kernel) c4_B0c_sub_142_p6 c4_B0c_sub_142_p7) c4_B0c_sub_142_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩) (by decide +kernel) c4_B0c_sub_142_p9 c4_B0c_sub_142_p10) c4_B0c_sub_142_p11)))

private theorem c4_B0c_sub_143_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14375577 14375577) (.lf 15501368 15813730)) (.spT (.lf 14358430 14358430) (.lf 15486230 15791023))) (.lf 20817441 20817441)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14341370 14341370) (.lf 15473711 15774785)) (.spT (.lf 14324397 14324397) (.lf 15458622 15759696))) (.lf 20788980 20788980)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25977799 25977799) (.lf 28246942 28840573)) (.spT (.lf 25953867 25953867) (.lf 28233129 28812947))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14307510 14307510) (.lf 15435989 15742412)) (.spT (.lf 14290710 14290710) (.lf 15420929 15727352))) (.lf 20760910 20760910)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14273994 14273994) (.lf 15410853 15712382)) (.spT (.lf 14257363 14257363) (.lf 15388245 15689774))) (.lf 20733224 20733224)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25930358 25930358) (.lf 28205612 28787726)) (.spT (.lf 25907268 25907268) (.lf 28191826 28773940))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14240816 14240816) (.lf 15380794 15677643)) (.spT (.lf 14224353 14224353) (.lf 15358230 15662601))) (.lf 20705918 20705918)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14207973 14207973) (.lf 15348301 15643914)) (.spT (.lf 14191676 14191676) (.lf 15333342 15628955))) (.lf 20678988 20678988)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25884592 25884592) (.lf 28164369 28743659)) (.spT (.lf 25862326 25862326) (.lf 28150616 28729906))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14175461 14175461) (.lf 15320157 15620138)) (.spT (.lf 14159327 14159327) (.lf 15297759 15597740))) (.lf 20652429 20652429)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14143274 14143274) (.lf 15294633 15575255)) (.spT (.lf 14127302 14127302) (.lf 15272359 15567830))) (.lf 20626237 20626237)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_143_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25840465 25840465) (.lf 28136864 28704715)) (.spT (.lf 25819003 25819003) (.lf 28109414 28677265))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_143 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14375577 14375577) (.lf 15501368 15813730)) (.spT (.lf 14358430 14358430) (.lf 15486230 15791023))) (.lf 20817441 20817441)) (.spT (.spC (.spT (.lf 14341370 14341370) (.lf 15473711 15774785)) (.spT (.lf 14324397 14324397) (.lf 15458622 15759696))) (.lf 20788980 20788980))) (.spC (.spT (.lf 25977799 25977799) (.lf 28246942 28840573)) (.spT (.lf 25953867 25953867) (.lf 28233129 28812947)))) (.spT (.spC (.spT (.spC (.spT (.lf 14307510 14307510) (.lf 15435989 15742412)) (.spT (.lf 14290710 14290710) (.lf 15420929 15727352))) (.lf 20760910 20760910)) (.spT (.spC (.spT (.lf 14273994 14273994) (.lf 15410853 15712382)) (.spT (.lf 14257363 14257363) (.lf 15388245 15689774))) (.lf 20733224 20733224))) (.spC (.spT (.lf 25930358 25930358) (.lf 28205612 28787726)) (.spT (.lf 25907268 25907268) (.lf 28191826 28773940))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14240816 14240816) (.lf 15380794 15677643)) (.spT (.lf 14224353 14224353) (.lf 15358230 15662601))) (.lf 20705918 20705918)) (.spT (.spC (.spT (.lf 14207973 14207973) (.lf 15348301 15643914)) (.spT (.lf 14191676 14191676) (.lf 15333342 15628955))) (.lf 20678988 20678988))) (.spC (.spT (.lf 25884592 25884592) (.lf 28164369 28743659)) (.spT (.lf 25862326 25862326) (.lf 28150616 28729906)))) (.spT (.spC (.spT (.spC (.spT (.lf 14175461 14175461) (.lf 15320157 15620138)) (.spT (.lf 14159327 14159327) (.lf 15297759 15597740))) (.lf 20652429 20652429)) (.spT (.spC (.spT (.lf 14143274 14143274) (.lf 15294633 15575255)) (.spT (.lf 14127302 14127302) (.lf 15272359 15567830))) (.lf 20626237 20626237))) (.spC (.spT (.lf 25840465 25840465) (.lf 28136864 28704715)) (.spT (.lf 25819003 25819003) (.lf 28109414 28677265)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩) (by decide +kernel) c4_B0c_sub_143_p0 c4_B0c_sub_143_p1) c4_B0c_sub_143_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩) (by decide +kernel) c4_B0c_sub_143_p3 c4_B0c_sub_143_p4) c4_B0c_sub_143_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩) (by decide +kernel) c4_B0c_sub_143_p6 c4_B0c_sub_143_p7) c4_B0c_sub_143_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩) (by decide +kernel) c4_B0c_sub_143_p9 c4_B0c_sub_143_p10) c4_B0c_sub_143_p11)))

private theorem c4_B0c_sub_144_p0 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14111411 14111411) (.lf 15264429 15551032)) (.spT (.lf 14095598 14095598) (.lf 15249609 15536212))) (.lf 20600407 20600407)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p1 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14079865 14079865) (.lf 15234587 15521305)) (.spT (.lf 14064210 14064210) (.lf 15219796 15506515))) (.lf 20574936 20574936)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p2 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25797937 25797937) (.lf 30995468 30995468)) (.spT (.lf 25777263 25777263) (.lf 28084472 28640752))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p3 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14048634 14048634) (.lf 15190200 15480735)) (.spT (.lf 14033135 14033135) (.lf 15182811 15473347))) (.lf 20549819 20549819)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p4 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14017714 14017714) (.lf 15167905 15458505)) (.spT (.lf 14002369 14002369) (.lf 15153150 15436373))) (.lf 20525052 20525052)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p5 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25756974 25756974) (.lf 30964130 30964130)) (.spT (.lf 25737069 25737069) (.lf 30949085 30949085))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p6 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13987100 13987100) (.lf 15143455 15424068)) (.spT (.lf 13971907 13971907) (.lf 15121348 15409330))) (.lf 20500631 20500631)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p7 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13956790 13956790) (.lf 15113935 15394649)) (.spT (.lf 13941748 13941748) (.lf 15091871 15379939))) (.lf 20476553 20476553)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p8 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25717541 25717541) (.lf 30934450 30934450)) (.spT (.lf 25698387 25698387) (.lf 30920222 30920222))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p9 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13926780 13926780) (.lf 15091828 15365458)) (.spT (.lf 13911886 13911886) (.lf 15077133 15350763))) (.lf 20452812 20452812)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p10 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13897066 13897066) (.lf 15062381 15336125)) (.spT (.lf 13882319 13882319) (.lf 15040381 15321459))) (.lf 20429407 20429407)) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0c_sub_144_p11 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25679603 25679603) (.lf 30906394 30906394)) (.spT (.lf 25661185 25661185) (.lf 30892964 30892964))) = true :=
  (evalC4Tree_of_params p_fn4_B0c_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0c_sub_144 :
    evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14111411 14111411) (.lf 15264429 15551032)) (.spT (.lf 14095598 14095598) (.lf 15249609 15536212))) (.lf 20600407 20600407)) (.spT (.spC (.spT (.lf 14079865 14079865) (.lf 15234587 15521305)) (.spT (.lf 14064210 14064210) (.lf 15219796 15506515))) (.lf 20574936 20574936))) (.spC (.spT (.lf 25797937 25797937) (.lf 30995468 30995468)) (.spT (.lf 25777263 25777263) (.lf 28084472 28640752)))) (.spT (.spC (.spT (.spC (.spT (.lf 14048634 14048634) (.lf 15190200 15480735)) (.spT (.lf 14033135 14033135) (.lf 15182811 15473347))) (.lf 20549819 20549819)) (.spT (.spC (.spT (.lf 14017714 14017714) (.lf 15167905 15458505)) (.spT (.lf 14002369 14002369) (.lf 15153150 15436373))) (.lf 20525052 20525052))) (.spC (.spT (.lf 25756974 25756974) (.lf 30964130 30964130)) (.spT (.lf 25737069 25737069) (.lf 30949085 30949085))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13987100 13987100) (.lf 15143455 15424068)) (.spT (.lf 13971907 13971907) (.lf 15121348 15409330))) (.lf 20500631 20500631)) (.spT (.spC (.spT (.lf 13956790 13956790) (.lf 15113935 15394649)) (.spT (.lf 13941748 13941748) (.lf 15091871 15379939))) (.lf 20476553 20476553))) (.spC (.spT (.lf 25717541 25717541) (.lf 30934450 30934450)) (.spT (.lf 25698387 25698387) (.lf 30920222 30920222)))) (.spT (.spC (.spT (.spC (.spT (.lf 13926780 13926780) (.lf 15091828 15365458)) (.spT (.lf 13911886 13911886) (.lf 15077133 15350763))) (.lf 20452812 20452812)) (.spT (.spC (.spT (.lf 13897066 13897066) (.lf 15062381 15336125)) (.spT (.lf 13882319 13882319) (.lf 15040381 15321459))) (.lf 20429407 20429407))) (.spC (.spT (.lf 25679603 25679603) (.lf 30906394 30906394)) (.spT (.lf 25661185 25661185) (.lf 30892964 30892964)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩) (by decide +kernel) c4_B0c_sub_144_p0 c4_B0c_sub_144_p1) c4_B0c_sub_144_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩) (by decide +kernel) c4_B0c_sub_144_p3 c4_B0c_sub_144_p4) c4_B0c_sub_144_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩) (by decide +kernel) c4_B0c_sub_144_p6 c4_B0c_sub_144_p7) c4_B0c_sub_144_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩) (by decide +kernel) c4_B0c_sub_144_p9 c4_B0c_sub_144_p10) c4_B0c_sub_144_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14974047 14974047) (.lf 16061425 16407827)) (.spT (.lf 14953776 14953776) (.lf 16045770 16384345))) (.lf 21329989 21329989)) (.spT (.spC (.spT (.lf 14933614 14933614) (.lf 16030146 16375446)) (.spT (.lf 14913559 14913559) (.lf 16014522 16352010))) (.lf 21294578 21294578))) (.spC (.spT (.lf 26422861 26422861) (.lf 28632950 29274340)) (.spT (.lf 26391381 26391381) (.lf 28604974 29246364)))) (.spT (.spC (.spT (.spC (.spT (.lf 14893611 14893611) (.lf 15991071 16327645)) (.spT (.lf 14873769 14873769) (.lf 15975470 16312044))) (.lf 21259645 21259645)) (.spT (.spC (.spT (.lf 14854032 14854032) (.lf 15952088 16292881)) (.spT (.lf 14834399 14834399) (.lf 15936525 16269536))) (.lf 21225184 21225184))) (.spC (.spT (.lf 26360419 26360419) (.lf 28563120 29209191)) (.spT (.lf 26329969 26329969) (.lf 28549160 29181270))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14814870 14814870) (.lf 15913180 16247929)) (.spT (.lf 14795444 14795444) (.lf 15897640 16232389))) (.lf 21191188 21191188)) (.spT (.spC (.spT (.lf 14776121 14776121) (.lf 15877155 16207940)) (.spT (.lf 14756900 14756900) (.lf 15861672 16192458))) (.lf 21157652 21157652))) (.spC (.spT (.lf 26300023 26300023) (.lf 28521279 29150648)) (.spT (.lf 26270576 26270576) (.lf 28493440 29122809)))) (.spT (.spC (.spT (.spC (.spT (.lf 14737779 14737779) (.lf 15846205 16175768)) (.spT (.lf 14718759 14718759) (.lf 15823027 16152590))) (.lf 21124570 21124570)) (.spT (.spC (.spT (.lf 14699838 14699838) (.lf 15807544 16137208)) (.spT (.lf 14681017 14681017) (.lf 15792122 16114075))) (.lf 21091935 21091935))) (.spC (.spT (.lf 26241621 26241621) (.lf 28469702 29088860)) (.spT (.lf 26213151 26213151) (.lf 28441900 29061057)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14662293 14662293) (.lf 15775515 16099750)) (.spT (.lf 14643668 14643668) (.lf 15752429 16076664))) (.lf 21059742 21059742)) (.spT (.spC (.spT (.lf 14625139 14625139) (.lf 15737128 16061472)) (.spT (.lf 14606707 14606707) (.lf 15721768 16038431))) (.lf 21027985 21027985))) (.spC (.spT (.lf 26185161 26185161) (.lf 28419041 29036203)) (.spT (.lf 26157644 26157644) (.lf 28391261 29008422)))) (.spT (.spC (.spT (.spC (.spT (.lf 14588370 14588370) (.lf 15706426 16027370)) (.spT (.lf 14570129 14570129) (.lf 15683418 16004363))) (.lf 20996658 20996658)) (.spT (.spC (.spT (.lf 14551982 14551982) (.lf 15670810 15989158)) (.spT (.lf 14533929 14533929) (.lf 15647899 15966248))) (.lf 20965757 20965757))) (.spC (.spT (.lf 26130594 26130594) (.lf 28377479 28983029)) (.spT (.lf 26104007 26104007) (.lf 28349753 28955303))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14515969 14515969) (.lf 15632607 15951317)) (.spT (.lf 14498102 14498102) (.lf 15617356 15936065))) (.lf 20935275 20935275)) (.spT (.spC (.spT (.lf 14480327 14480327) (.lf 15602104 15912048)) (.spT (.lf 14462644 14462644) (.lf 15586883 15896827))) (.lf 20905207 20905207))) (.spC (.spT (.lf 26077875 26077875) (.lf 28335931 28941191)) (.spT (.lf 26052194 26052194) (.lf 28308273 28913532)))) (.spT (.spC (.spT (.spC (.spT (.lf 14445051 14445051) (.lf 15571661 15883338)) (.spT (.lf 14427548 14427548) (.lf 15548874 15860550))) (.lf 20875549 20875549)) (.spT (.spC (.spT (.lf 14410136 14410136) (.lf 15541218 15845422)) (.spT (.lf 14392812 14392812) (.lf 15518475 15830260))) (.lf 20846295 20846295))) (.spC (.spT (.lf 26026958 26026958) (.lf 28294443 28888136)) (.spT (.lf 26002162 26002162) (.lf 28266839 28860532)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14375577 14375577) (.lf 15501368 15813730)) (.spT (.lf 14358430 14358430) (.lf 15486230 15791023))) (.lf 20817441 20817441)) (.spT (.spC (.spT (.lf 14341370 14341370) (.lf 15473711 15774785)) (.spT (.lf 14324397 14324397) (.lf 15458622 15759696))) (.lf 20788980 20788980))) (.spC (.spT (.lf 25977799 25977799) (.lf 28246942 28840573)) (.spT (.lf 25953867 25953867) (.lf 28233129 28812947)))) (.spT (.spC (.spT (.spC (.spT (.lf 14307510 14307510) (.lf 15435989 15742412)) (.spT (.lf 14290710 14290710) (.lf 15420929 15727352))) (.lf 20760910 20760910)) (.spT (.spC (.spT (.lf 14273994 14273994) (.lf 15410853 15712382)) (.spT (.lf 14257363 14257363) (.lf 15388245 15689774))) (.lf 20733224 20733224))) (.spC (.spT (.lf 25930358 25930358) (.lf 28205612 28787726)) (.spT (.lf 25907268 25907268) (.lf 28191826 28773940))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14240816 14240816) (.lf 15380794 15677643)) (.spT (.lf 14224353 14224353) (.lf 15358230 15662601))) (.lf 20705918 20705918)) (.spT (.spC (.spT (.lf 14207973 14207973) (.lf 15348301 15643914)) (.spT (.lf 14191676 14191676) (.lf 15333342 15628955))) (.lf 20678988 20678988))) (.spC (.spT (.lf 25884592 25884592) (.lf 28164369 28743659)) (.spT (.lf 25862326 25862326) (.lf 28150616 28729906)))) (.spT (.spC (.spT (.spC (.spT (.lf 14175461 14175461) (.lf 15320157 15620138)) (.spT (.lf 14159327 14159327) (.lf 15297759 15597740))) (.lf 20652429 20652429)) (.spT (.spC (.spT (.lf 14143274 14143274) (.lf 15294633 15575255)) (.spT (.lf 14127302 14127302) (.lf 15272359 15567830))) (.lf 20626237 20626237))) (.spC (.spT (.lf 25840465 25840465) (.lf 28136864 28704715)) (.spT (.lf 25819003 25819003) (.lf 28109414 28677265)))))) = true) ∧
    (evalC4Tree fn4_B0c_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14111411 14111411) (.lf 15264429 15551032)) (.spT (.lf 14095598 14095598) (.lf 15249609 15536212))) (.lf 20600407 20600407)) (.spT (.spC (.spT (.lf 14079865 14079865) (.lf 15234587 15521305)) (.spT (.lf 14064210 14064210) (.lf 15219796 15506515))) (.lf 20574936 20574936))) (.spC (.spT (.lf 25797937 25797937) (.lf 30995468 30995468)) (.spT (.lf 25777263 25777263) (.lf 28084472 28640752)))) (.spT (.spC (.spT (.spC (.spT (.lf 14048634 14048634) (.lf 15190200 15480735)) (.spT (.lf 14033135 14033135) (.lf 15182811 15473347))) (.lf 20549819 20549819)) (.spT (.spC (.spT (.lf 14017714 14017714) (.lf 15167905 15458505)) (.spT (.lf 14002369 14002369) (.lf 15153150 15436373))) (.lf 20525052 20525052))) (.spC (.spT (.lf 25756974 25756974) (.lf 30964130 30964130)) (.spT (.lf 25737069 25737069) (.lf 30949085 30949085))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13987100 13987100) (.lf 15143455 15424068)) (.spT (.lf 13971907 13971907) (.lf 15121348 15409330))) (.lf 20500631 20500631)) (.spT (.spC (.spT (.lf 13956790 13956790) (.lf 15113935 15394649)) (.spT (.lf 13941748 13941748) (.lf 15091871 15379939))) (.lf 20476553 20476553))) (.spC (.spT (.lf 25717541 25717541) (.lf 30934450 30934450)) (.spT (.lf 25698387 25698387) (.lf 30920222 30920222)))) (.spT (.spC (.spT (.spC (.spT (.lf 13926780 13926780) (.lf 15091828 15365458)) (.spT (.lf 13911886 13911886) (.lf 15077133 15350763))) (.lf 20452812 20452812)) (.spT (.spC (.spT (.lf 13897066 13897066) (.lf 15062381 15336125)) (.spT (.lf 13882319 13882319) (.lf 15040381 15321459))) (.lf 20429407 20429407))) (.spC (.spT (.lf 25679603 25679603) (.lf 30906394 30906394)) (.spT (.lf 25661185 25661185) (.lf 30892964 30892964)))))) = true) :=
  ⟨c4_B0c_sub_141, c4_B0c_sub_142, c4_B0c_sub_143, c4_B0c_sub_144⟩
