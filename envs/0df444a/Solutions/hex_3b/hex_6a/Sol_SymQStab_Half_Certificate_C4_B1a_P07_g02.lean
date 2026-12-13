-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P07_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:36:43.284624+00:00
-- url     : https://prove2.me/submissions/9f94b447-38e1-4d5d-b099-06cbb4c3b0a7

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
import Definitions.hex_eb.hex_86.Def_YuHalf_Cert_Data_C4_B1a_Base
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

private theorem c4_B1a_sub_128_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15139495 15139495) (.lf 16064753 16722186)) (.spT (.lf 15119000 15119000) (.lf 16049096 16706528))) (.lf 21565663 21565663)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15098615 15098615) (.lf 16025475 16676624)) (.spT (.lf 15078338 15078338) (.lf 16009856 16661005))) (.lf 21529860 21529860)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26714806 26714806) (.lf 28628052 29831580)) (.spT (.lf 26682978 26682978) (.lf 28600177 29803704))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15058170 15058170) (.lf 15985248 16640004)) (.spT (.lf 15038108 15038108) (.lf 15969652 16616611))) (.lf 21494542 21494542)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15018153 15018153) (.lf 15954072 16599170)) (.spT (.lf 14998303 14998303) (.lf 15930725 16575822))) (.lf 21459700 21459700)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26651674 26651674) (.lf 28566673 29766338)) (.spT (.lf 26620888 26620888) (.lf 28552718 29738427))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14978559 14978559) (.lf 15915209 16560760)) (.spT (.lf 14958919 14958919) (.lf 15899667 16537447))) (.lf 21425329 21425329)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14939382 14939382) (.lf 15884155 16527821)) (.spT (.lf 14919948 14919948) (.lf 15860887 16496798))) (.lf 21391422 21391422)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26590611 26590611) (.lf 28524916 29704261)) (.spT (.lf 26560839 26560839) (.lf 28497086 29676432))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14900616 14900616) (.lf 15845421 16481933)) (.spT (.lf 14881386 14881386) (.lf 15822198 16458711))) (.lf 21357974 21357974)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14862256 14862256) (.lf 15806717 16446256)) (.spT (.lf 14843226 14843226) (.lf 15791265 16423079))) (.lf 21324979 21324979)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_128_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26531563 26531563) (.lf 28469257 29639177)) (.spT (.lf 26502779 26502779) (.lf 28455370 29611402))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_128 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15139495 15139495) (.lf 16064753 16722186)) (.spT (.lf 15119000 15119000) (.lf 16049096 16706528))) (.lf 21565663 21565663)) (.spT (.spC (.spT (.lf 15098615 15098615) (.lf 16025475 16676624)) (.spT (.lf 15078338 15078338) (.lf 16009856 16661005))) (.lf 21529860 21529860))) (.spC (.spT (.lf 26714806 26714806) (.lf 28628052 29831580)) (.spT (.lf 26682978 26682978) (.lf 28600177 29803704)))) (.spT (.spC (.spT (.spC (.spT (.lf 15058170 15058170) (.lf 15985248 16640004)) (.spT (.lf 15038108 15038108) (.lf 15969652 16616611))) (.lf 21494542 21494542)) (.spT (.spC (.spT (.lf 15018153 15018153) (.lf 15954072 16599170)) (.spT (.lf 14998303 14998303) (.lf 15930725 16575822))) (.lf 21459700 21459700))) (.spC (.spT (.lf 26651674 26651674) (.lf 28566673 29766338)) (.spT (.lf 26620888 26620888) (.lf 28552718 29738427))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14978559 14978559) (.lf 15915209 16560760)) (.spT (.lf 14958919 14958919) (.lf 15899667 16537447))) (.lf 21425329 21425329)) (.spT (.spC (.spT (.lf 14939382 14939382) (.lf 15884155 16527821)) (.spT (.lf 14919948 14919948) (.lf 15860887 16496798))) (.lf 21391422 21391422))) (.spC (.spT (.lf 26590611 26590611) (.lf 28524916 29704261)) (.spT (.lf 26560839 26560839) (.lf 28497086 29676432)))) (.spT (.spC (.spT (.spC (.spT (.lf 14900616 14900616) (.lf 15845421 16481933)) (.spT (.lf 14881386 14881386) (.lf 15822198 16458711))) (.lf 21357974 21357974)) (.spT (.spC (.spT (.lf 14862256 14862256) (.lf 15806717 16446256)) (.spT (.lf 14843226 14843226) (.lf 15791265 16423079))) (.lf 21324979 21324979))) (.spC (.spT (.lf 26531563 26531563) (.lf 28469257 29639177)) (.spT (.lf 26502779 26502779) (.lf 28455370 29611402)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩) (by decide +kernel) c4_B1a_sub_128_p0 c4_B1a_sub_128_p1) c4_B1a_sub_128_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩) (by decide +kernel) c4_B1a_sub_128_p3 c4_B1a_sub_128_p4) c4_B1a_sub_128_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩) (by decide +kernel) c4_B1a_sub_128_p6 c4_B1a_sub_128_p7) c4_B1a_sub_128_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩) (by decide +kernel) c4_B1a_sub_128_p9 c4_B1a_sub_128_p10) c4_B1a_sub_128_p11)))

private theorem c4_B1a_sub_129_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14824296 14824296) (.lf 15774898 16394011)) (.spT (.lf 14805465 14805465) (.lf 15751767 16378591))) (.lf 21292430 21292430)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14786732 14786732) (.lf 15744177 16363509)) (.spT (.lf 14768096 14768096) (.lf 15721092 16340423))) (.lf 21260322 21260322)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26474479 26474479) (.lf 28422898 29582226)) (.spT (.lf 26446658 26446658) (.lf 28395114 29554442))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14749557 14749557) (.lf 15703533 16321891)) (.spT (.lf 14731114 14731114) (.lf 15688227 16306585))) (.lf 21228649 21228649)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14712766 14712766) (.lf 15672922 16283840)) (.spT (.lf 14694514 14694514) (.lf 15657646 16260927))) (.lf 21197406 21197406)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26419310 26419310) (.lf 28381304 29528834)) (.spT (.lf 26392429 26392429) (.lf 28353574 29501104))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14676356 14676356) (.lf 15634673 16250137)) (.spT (.lf 14658291 14658291) (.lf 15619419 16227257))) (.lf 21166588 21166588)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14640320 14640320) (.lf 15604166 16212202)) (.spT (.lf 14622441 14622441) (.lf 15588942 16196979))) (.lf 21136188 21136188)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26366008 26366008) (.lf 28325844 29475295)) (.spT (.lf 26340044 26340044) (.lf 28312013 29447633))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14604654 14604654) (.lf 15566141 16177618)) (.spT (.lf 14586958 14586958) (.lf 15550939 16162416))) (.lf 21106202 21106202)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14569353 14569353) (.lf 15535738 16139817)) (.spT (.lf 14551837 14551837) (.lf 15528152 16124645))) (.lf 21076625 21076625)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_129_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26314529 26314529) (.lf 28284385 29415946)) (.spT (.lf 26289458 26289458) (.lf 28284385 29388351))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_129 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14824296 14824296) (.lf 15774898 16394011)) (.spT (.lf 14805465 14805465) (.lf 15751767 16378591))) (.lf 21292430 21292430)) (.spT (.spC (.spT (.lf 14786732 14786732) (.lf 15744177 16363509)) (.spT (.lf 14768096 14768096) (.lf 15721092 16340423))) (.lf 21260322 21260322))) (.spC (.spT (.lf 26474479 26474479) (.lf 28422898 29582226)) (.spT (.lf 26446658 26446658) (.lf 28395114 29554442)))) (.spT (.spC (.spT (.spC (.spT (.lf 14749557 14749557) (.lf 15703533 16321891)) (.spT (.lf 14731114 14731114) (.lf 15688227 16306585))) (.lf 21228649 21228649)) (.spT (.spC (.spT (.lf 14712766 14712766) (.lf 15672922 16283840)) (.spT (.lf 14694514 14694514) (.lf 15657646 16260927))) (.lf 21197406 21197406))) (.spC (.spT (.lf 26419310 26419310) (.lf 28381304 29528834)) (.spT (.lf 26392429 26392429) (.lf 28353574 29501104))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14676356 14676356) (.lf 15634673 16250137)) (.spT (.lf 14658291 14658291) (.lf 15619419 16227257))) (.lf 21166588 21166588)) (.spT (.spC (.spT (.lf 14640320 14640320) (.lf 15604166 16212202)) (.spT (.lf 14622441 14622441) (.lf 15588942 16196979))) (.lf 21136188 21136188))) (.spC (.spT (.lf 26366008 26366008) (.lf 28325844 29475295)) (.spT (.lf 26340044 26340044) (.lf 28312013 29447633)))) (.spT (.spC (.spT (.spC (.spT (.lf 14604654 14604654) (.lf 15566141 16177618)) (.spT (.lf 14586958 14586958) (.lf 15550939 16162416))) (.lf 21106202 21106202)) (.spT (.spC (.spT (.lf 14569353 14569353) (.lf 15535738 16139817)) (.spT (.lf 14551837 14551837) (.lf 15528152 16124645))) (.lf 21076625 21076625))) (.spC (.spT (.lf 26314529 26314529) (.lf 28284385 29415946)) (.spT (.lf 26289458 26289458) (.lf 28284385 29388351)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩) (by decide +kernel) c4_B1a_sub_129_p0 c4_B1a_sub_129_p1) c4_B1a_sub_129_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩) (by decide +kernel) c4_B1a_sub_129_p3 c4_B1a_sub_129_p4) c4_B1a_sub_129_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩) (by decide +kernel) c4_B1a_sub_129_p6 c4_B1a_sub_129_p7) c4_B1a_sub_129_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩) (by decide +kernel) c4_B1a_sub_129_p9 c4_B1a_sub_129_p10) c4_B1a_sub_129_p11)))

private theorem c4_B1a_sub_130_p0 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14534412 14534412) (.lf 15503420 16101890)) (.spT (.lf 14517075 14517075) (.lf 15488265 16086735))) (.lf 21047452 21047452)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p1 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14499827 14499827) (.lf 15473258 16071913)) (.spT (.lf 14482667 14482667) (.lf 15465695 16049225))) (.lf 21018677 21018677)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p2 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26264827 26264827) (.lf 28256924 29365444)) (.spT (.lf 26240630 26240630) (.lf 28229383 29337903))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p3 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14465593 14465593) (.lf 15445032 16026949)) (.spT (.lf 14448607 14448607) (.lf 15429935 16019400))) (.lf 20990296 20990296)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p4 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14431707 14431707) (.lf 15419827 15994241)) (.spT (.lf 14414892 14414892) (.lf 15397305 15979227))) (.lf 20962304 20962304)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p5 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26216861 26216861) (.lf 28215532 29323630)) (.spT (.lf 26193516 26193516) (.lf 28201788 29296143))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p6 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14398163 14398163) (.lf 15387853 15958908)) (.spT (.lf 14381518 14381518) (.lf 15372870 15943925))) (.lf 20934696 20934696)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p7 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14364957 14364957) (.lf 15357872 15933994)) (.spT (.lf 14348479 14348479) (.lf 15342903 15911541))) (.lf 20907469 20907469)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p8 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26170590 26170590) (.lf 28181932 29281915)) (.spT (.lf 26148078 26148078) (.lf 28168171 29254394))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p9 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14332085 14332085) (.lf 15327906 15900883)) (.spT (.lf 14315773 14315773) (.lf 15312966 15878474))) (.lf 20880616 20880616)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p10 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14299543 14299543) (.lf 15297968 15863685)) (.spT (.lf 14283394 14283394) (.lf 15283058 15856230))) (.lf 20854135 20854135)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_130_p11 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26125975 26125975) (.lf 28140676 29231501)) (.spT (.lf 26104276 26104276) (.lf 28126942 29204034))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_130 :
    evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14534412 14534412) (.lf 15503420 16101890)) (.spT (.lf 14517075 14517075) (.lf 15488265 16086735))) (.lf 21047452 21047452)) (.spT (.spC (.spT (.lf 14499827 14499827) (.lf 15473258 16071913)) (.spT (.lf 14482667 14482667) (.lf 15465695 16049225))) (.lf 21018677 21018677))) (.spC (.spT (.lf 26264827 26264827) (.lf 28256924 29365444)) (.spT (.lf 26240630 26240630) (.lf 28229383 29337903)))) (.spT (.spC (.spT (.spC (.spT (.lf 14465593 14465593) (.lf 15445032 16026949)) (.spT (.lf 14448607 14448607) (.lf 15429935 16019400))) (.lf 20990296 20990296)) (.spT (.spC (.spT (.lf 14431707 14431707) (.lf 15419827 15994241)) (.spT (.lf 14414892 14414892) (.lf 15397305 15979227))) (.lf 20962304 20962304))) (.spC (.spT (.lf 26216861 26216861) (.lf 28215532 29323630)) (.spT (.lf 26193516 26193516) (.lf 28201788 29296143))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14398163 14398163) (.lf 15387853 15958908)) (.spT (.lf 14381518 14381518) (.lf 15372870 15943925))) (.lf 20934696 20934696)) (.spT (.spC (.spT (.lf 14364957 14364957) (.lf 15357872 15933994)) (.spT (.lf 14348479 14348479) (.lf 15342903 15911541))) (.lf 20907469 20907469))) (.spC (.spT (.lf 26170590 26170590) (.lf 28181932 29281915)) (.spT (.lf 26148078 26148078) (.lf 28168171 29254394)))) (.spT (.spC (.spT (.spC (.spT (.lf 14332085 14332085) (.lf 15327906 15900883)) (.spT (.lf 14315773 14315773) (.lf 15312966 15878474))) (.lf 20880616 20880616)) (.spT (.spC (.spT (.lf 14299543 14299543) (.lf 15297968 15863685)) (.spT (.lf 14283394 14283394) (.lf 15283058 15856230))) (.lf 20854135 20854135))) (.spC (.spT (.lf 26125975 26125975) (.lf 28140676 29231501)) (.spT (.lf 26104276 26104276) (.lf 28126942 29204034)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩) (by decide +kernel) c4_B1a_sub_130_p0 c4_B1a_sub_130_p1) c4_B1a_sub_130_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩) (by decide +kernel) c4_B1a_sub_130_p3 c4_B1a_sub_130_p4) c4_B1a_sub_130_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩) (by decide +kernel) c4_B1a_sub_130_p6 c4_B1a_sub_130_p7) c4_B1a_sub_130_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩) (by decide +kernel) c4_B1a_sub_130_p9 c4_B1a_sub_130_p10) c4_B1a_sub_130_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15139495 15139495) (.lf 16064753 16722186)) (.spT (.lf 15119000 15119000) (.lf 16049096 16706528))) (.lf 21565663 21565663)) (.spT (.spC (.spT (.lf 15098615 15098615) (.lf 16025475 16676624)) (.spT (.lf 15078338 15078338) (.lf 16009856 16661005))) (.lf 21529860 21529860))) (.spC (.spT (.lf 26714806 26714806) (.lf 28628052 29831580)) (.spT (.lf 26682978 26682978) (.lf 28600177 29803704)))) (.spT (.spC (.spT (.spC (.spT (.lf 15058170 15058170) (.lf 15985248 16640004)) (.spT (.lf 15038108 15038108) (.lf 15969652 16616611))) (.lf 21494542 21494542)) (.spT (.spC (.spT (.lf 15018153 15018153) (.lf 15954072 16599170)) (.spT (.lf 14998303 14998303) (.lf 15930725 16575822))) (.lf 21459700 21459700))) (.spC (.spT (.lf 26651674 26651674) (.lf 28566673 29766338)) (.spT (.lf 26620888 26620888) (.lf 28552718 29738427))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14978559 14978559) (.lf 15915209 16560760)) (.spT (.lf 14958919 14958919) (.lf 15899667 16537447))) (.lf 21425329 21425329)) (.spT (.spC (.spT (.lf 14939382 14939382) (.lf 15884155 16527821)) (.spT (.lf 14919948 14919948) (.lf 15860887 16496798))) (.lf 21391422 21391422))) (.spC (.spT (.lf 26590611 26590611) (.lf 28524916 29704261)) (.spT (.lf 26560839 26560839) (.lf 28497086 29676432)))) (.spT (.spC (.spT (.spC (.spT (.lf 14900616 14900616) (.lf 15845421 16481933)) (.spT (.lf 14881386 14881386) (.lf 15822198 16458711))) (.lf 21357974 21357974)) (.spT (.spC (.spT (.lf 14862256 14862256) (.lf 15806717 16446256)) (.spT (.lf 14843226 14843226) (.lf 15791265 16423079))) (.lf 21324979 21324979))) (.spC (.spT (.lf 26531563 26531563) (.lf 28469257 29639177)) (.spT (.lf 26502779 26502779) (.lf 28455370 29611402)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14824296 14824296) (.lf 15774898 16394011)) (.spT (.lf 14805465 14805465) (.lf 15751767 16378591))) (.lf 21292430 21292430)) (.spT (.spC (.spT (.lf 14786732 14786732) (.lf 15744177 16363509)) (.spT (.lf 14768096 14768096) (.lf 15721092 16340423))) (.lf 21260322 21260322))) (.spC (.spT (.lf 26474479 26474479) (.lf 28422898 29582226)) (.spT (.lf 26446658 26446658) (.lf 28395114 29554442)))) (.spT (.spC (.spT (.spC (.spT (.lf 14749557 14749557) (.lf 15703533 16321891)) (.spT (.lf 14731114 14731114) (.lf 15688227 16306585))) (.lf 21228649 21228649)) (.spT (.spC (.spT (.lf 14712766 14712766) (.lf 15672922 16283840)) (.spT (.lf 14694514 14694514) (.lf 15657646 16260927))) (.lf 21197406 21197406))) (.spC (.spT (.lf 26419310 26419310) (.lf 28381304 29528834)) (.spT (.lf 26392429 26392429) (.lf 28353574 29501104))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14676356 14676356) (.lf 15634673 16250137)) (.spT (.lf 14658291 14658291) (.lf 15619419 16227257))) (.lf 21166588 21166588)) (.spT (.spC (.spT (.lf 14640320 14640320) (.lf 15604166 16212202)) (.spT (.lf 14622441 14622441) (.lf 15588942 16196979))) (.lf 21136188 21136188))) (.spC (.spT (.lf 26366008 26366008) (.lf 28325844 29475295)) (.spT (.lf 26340044 26340044) (.lf 28312013 29447633)))) (.spT (.spC (.spT (.spC (.spT (.lf 14604654 14604654) (.lf 15566141 16177618)) (.spT (.lf 14586958 14586958) (.lf 15550939 16162416))) (.lf 21106202 21106202)) (.spT (.spC (.spT (.lf 14569353 14569353) (.lf 15535738 16139817)) (.spT (.lf 14551837 14551837) (.lf 15528152 16124645))) (.lf 21076625 21076625))) (.spC (.spT (.lf 26314529 26314529) (.lf 28284385 29415946)) (.spT (.lf 26289458 26289458) (.lf 28284385 29388351)))))) = true) ∧
    (evalC4Tree fn4_B1a_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14534412 14534412) (.lf 15503420 16101890)) (.spT (.lf 14517075 14517075) (.lf 15488265 16086735))) (.lf 21047452 21047452)) (.spT (.spC (.spT (.lf 14499827 14499827) (.lf 15473258 16071913)) (.spT (.lf 14482667 14482667) (.lf 15465695 16049225))) (.lf 21018677 21018677))) (.spC (.spT (.lf 26264827 26264827) (.lf 28256924 29365444)) (.spT (.lf 26240630 26240630) (.lf 28229383 29337903)))) (.spT (.spC (.spT (.spC (.spT (.lf 14465593 14465593) (.lf 15445032 16026949)) (.spT (.lf 14448607 14448607) (.lf 15429935 16019400))) (.lf 20990296 20990296)) (.spT (.spC (.spT (.lf 14431707 14431707) (.lf 15419827 15994241)) (.spT (.lf 14414892 14414892) (.lf 15397305 15979227))) (.lf 20962304 20962304))) (.spC (.spT (.lf 26216861 26216861) (.lf 28215532 29323630)) (.spT (.lf 26193516 26193516) (.lf 28201788 29296143))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14398163 14398163) (.lf 15387853 15958908)) (.spT (.lf 14381518 14381518) (.lf 15372870 15943925))) (.lf 20934696 20934696)) (.spT (.spC (.spT (.lf 14364957 14364957) (.lf 15357872 15933994)) (.spT (.lf 14348479 14348479) (.lf 15342903 15911541))) (.lf 20907469 20907469))) (.spC (.spT (.lf 26170590 26170590) (.lf 28181932 29281915)) (.spT (.lf 26148078 26148078) (.lf 28168171 29254394)))) (.spT (.spC (.spT (.spC (.spT (.lf 14332085 14332085) (.lf 15327906 15900883)) (.spT (.lf 14315773 14315773) (.lf 15312966 15878474))) (.lf 20880616 20880616)) (.spT (.spC (.spT (.lf 14299543 14299543) (.lf 15297968 15863685)) (.spT (.lf 14283394 14283394) (.lf 15283058 15856230))) (.lf 20854135 20854135))) (.spC (.spT (.lf 26125975 26125975) (.lf 28140676 29231501)) (.spT (.lf 26104276 26104276) (.lf 28126942 29204034)))))) = true) :=
  ⟨c4_B1a_sub_128, c4_B1a_sub_129, c4_B1a_sub_130⟩
