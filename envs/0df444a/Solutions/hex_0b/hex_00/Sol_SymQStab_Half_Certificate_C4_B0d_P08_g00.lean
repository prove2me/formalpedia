-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P08_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:29:19.522117+00:00
-- url     : https://prove2.me/submissions/112c0ff6-6f72-477c-9230-9354230a35cc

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
import Definitions.hex_eb.hex_5b.Def_YuHalf_Cert_Data_C4_B0d_Base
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

private theorem c4_B0d_sub_135_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15057234 15057234) (.lf 16080267 16559284)) (.spT (.lf 15036851 15036851) (.lf 16064594 16535774))) (.lf 21448486 21448486)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 15016577 15016577) (.lf 16048799 16520136)) (.spT (.lf 14996410 14996410) (.lf 16025336 16496673))) (.lf 21412878 21412878)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26569651 26569651) (.lf 28650177 29544279)) (.spT (.lf 26537997 26537997) (.lf 28636174 29502270))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14976351 14976351) (.lf 16000708 16475282)) (.spT (.lf 14956399 14956399) (.lf 15985097 16451866))) (.lf 21377751 21377751)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14936552 14936552) (.lf 15969487 16436412)) (.spT (.lf 14916810 14916810) (.lf 15953907 16413042))) (.lf 21343099 21343099)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩ ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26506863 26506863) (.lf 28608250 29473180)) (.spT (.lf 26476243 26476243) (.lf 28580298 29445229))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14897173 14897173) (.lf 15930597 16395635)) (.spT (.lf 14877640 14877640) (.lf 15922823 16380086))) (.lf 21308915 21308915)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14858209 14858209) (.lf 15899498 16355647)) (.spT (.lf 14838881 14838881) (.lf 15883971 16332356))) (.lf 21275192 21275192)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩ ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26446131 26446131) (.lf 28552496 29419383)) (.spT (.lf 26416521 26416521) (.lf 28524627 29377578))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14819654 14819654) (.lf 15852978 16312482)) (.spT (.lf 14800528 14800528) (.lf 15845230 16296985))) (.lf 21241926 21241926)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14781502 14781502) (.lf 15821985 16281639)) (.spT (.lf 14762576 14762576) (.lf 15806519 16258439))) (.lf 21209110 21209110)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_135_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26387404 26387404) (.lf 28496757 29349295)) (.spT (.lf 26358776 26358776) (.lf 28482856 29321493))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_135 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15057234 15057234) (.lf 16080267 16559284)) (.spT (.lf 15036851 15036851) (.lf 16064594 16535774))) (.lf 21448486 21448486)) (.spT (.spC (.spT (.lf 15016577 15016577) (.lf 16048799 16520136)) (.spT (.lf 14996410 14996410) (.lf 16025336 16496673))) (.lf 21412878 21412878))) (.spC (.spT (.lf 26569651 26569651) (.lf 28650177 29544279)) (.spT (.lf 26537997 26537997) (.lf 28636174 29502270)))) (.spT (.spC (.spT (.spC (.spT (.lf 14976351 14976351) (.lf 16000708 16475282)) (.spT (.lf 14956399 14956399) (.lf 15985097 16451866))) (.lf 21377751 21377751)) (.spT (.spC (.spT (.lf 14936552 14936552) (.lf 15969487 16436412)) (.spT (.lf 14916810 14916810) (.lf 15953907 16413042))) (.lf 21343099 21343099))) (.spC (.spT (.lf 26506863 26506863) (.lf 28608250 29473180)) (.spT (.lf 26476243 26476243) (.lf 28580298 29445229))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14897173 14897173) (.lf 15930597 16395635)) (.spT (.lf 14877640 14877640) (.lf 15922823 16380086))) (.lf 21308915 21308915)) (.spT (.spC (.spT (.lf 14858209 14858209) (.lf 15899498 16355647)) (.spT (.lf 14838881 14838881) (.lf 15883971 16332356))) (.lf 21275192 21275192))) (.spC (.spT (.lf 26446131 26446131) (.lf 28552496 29419383)) (.spT (.lf 26416521 26416521) (.lf 28524627 29377578)))) (.spT (.spC (.spT (.spC (.spT (.lf 14819654 14819654) (.lf 15852978 16312482)) (.spT (.lf 14800528 14800528) (.lf 15845230 16296985))) (.lf 21241926 21241926)) (.spT (.spC (.spT (.lf 14781502 14781502) (.lf 15821985 16281639)) (.spT (.lf 14762576 14762576) (.lf 15806519 16258439))) (.lf 21209110 21209110))) (.spC (.spT (.lf 26387404 26387404) (.lf 28496757 29349295)) (.spT (.lf 26358776 26358776) (.lf 28482856 29321493)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223450151603244042968998346752, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223295409098333370434635956224, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223218037845878034167454760960, 0, true⟩) (by decide +kernel) c4_B0d_sub_135_p0 c4_B0d_sub_135_p1) c4_B0d_sub_135_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223372780350788706701817151488, 0, true⟩) (by decide +kernel) c4_B0d_sub_135_p3 c4_B0d_sub_135_p4) c4_B0d_sub_135_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223604894108154715503360737280, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223527522855699379236179542016, 0, true⟩) (by decide +kernel) c4_B0d_sub_135_p6 c4_B0d_sub_135_p7) c4_B0d_sub_135_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223682265360610051770541932544, 0, true⟩) (by decide +kernel) c4_B0d_sub_135_p9 c4_B0d_sub_135_p10) c4_B0d_sub_135_p11)))

private theorem c4_B0d_sub_136_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14743749 14743749) (.lf 15794384 16242699)) (.spT (.lf 14725020 14725020) (.lf 15771270 16219585))) (.lf 21176738 21176738)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14706388 14706388) (.lf 15755827 16202994)) (.spT (.lf 14687853 14687853) (.lf 15740440 16187607))) (.lf 21144804 21144804)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26330630 26330630) (.lf 28449916 29307877)) (.spT (.lf 26302961 26302961) (.lf 28436011 29266162))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14669415 14669415) (.lf 15723460 16169566)) (.spT (.lf 14651072 14651072) (.lf 15708105 16154211))) (.lf 21113304 21113304)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14632825 14632825) (.lf 15687805 16126405)) (.spT (.lf 14614671 14614671) (.lf 15672515 16111115))) (.lf 21082230 21082230)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩ ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26275761 26275761) (.lf 28408255 29244508)) (.spT (.lf 26249026 26249026) (.lf 28394377 29216752))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14596612 14596612) (.lf 15649539 16093893)) (.spT (.lf 14578646 14578646) (.lf 15634271 16070991))) (.lf 21051579 21051579)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14560772 14560772) (.lf 15619003 16055862)) (.spT (.lf 14542990 14542990) (.lf 15603765 16040624))) (.lf 21021345 21021345)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩ ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26222749 26222749) (.lf 28366621 29188562)) (.spT (.lf 26196925 26196925) (.lf 28338933 29160873))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14525299 14525299) (.lf 15587548 16020938)) (.spT (.lf 14507700 14507700) (.lf 15572333 16005723))) (.lf 20991522 20991522)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14490190 14490190) (.lf 15557163 15983098)) (.spT (.lf 14472770 14472770) (.lf 15541978 15967913))) (.lf 20962106 20962106)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_136_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26171549 26171549) (.lf 28325089 29141754)) (.spT (.lf 26146615 26146615) (.lf 28297455 29114120))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_136 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14743749 14743749) (.lf 15794384 16242699)) (.spT (.lf 14725020 14725020) (.lf 15771270 16219585))) (.lf 21176738 21176738)) (.spT (.spC (.spT (.lf 14706388 14706388) (.lf 15755827 16202994)) (.spT (.lf 14687853 14687853) (.lf 15740440 16187607))) (.lf 21144804 21144804))) (.spC (.spT (.lf 26330630 26330630) (.lf 28449916 29307877)) (.spT (.lf 26302961 26302961) (.lf 28436011 29266162)))) (.spT (.spC (.spT (.spC (.spT (.lf 14669415 14669415) (.lf 15723460 16169566)) (.spT (.lf 14651072 14651072) (.lf 15708105 16154211))) (.lf 21113304 21113304)) (.spT (.spC (.spT (.lf 14632825 14632825) (.lf 15687805 16126405)) (.spT (.lf 14614671 14614671) (.lf 15672515 16111115))) (.lf 21082230 21082230))) (.spC (.spT (.lf 26275761 26275761) (.lf 28408255 29244508)) (.spT (.lf 26249026 26249026) (.lf 28394377 29216752))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14596612 14596612) (.lf 15649539 16093893)) (.spT (.lf 14578646 14578646) (.lf 15634271 16070991))) (.lf 21051579 21051579)) (.spT (.spC (.spT (.lf 14560772 14560772) (.lf 15619003 16055862)) (.spT (.lf 14542990 14542990) (.lf 15603765 16040624))) (.lf 21021345 21021345))) (.spC (.spT (.lf 26222749 26222749) (.lf 28366621 29188562)) (.spT (.lf 26196925 26196925) (.lf 28338933 29160873)))) (.spT (.spC (.spT (.spC (.spT (.lf 14525299 14525299) (.lf 15587548 16020938)) (.spT (.lf 14507700 14507700) (.lf 15572333 16005723))) (.lf 20991522 20991522)) (.spT (.spC (.spT (.lf 14490190 14490190) (.lf 15557163 15983098)) (.spT (.lf 14472770 14472770) (.lf 15541978 15967913))) (.lf 20962106 20962106))) (.spC (.spT (.lf 26171549 26171549) (.lf 28325089 29141754)) (.spT (.lf 26146615 26146615) (.lf 28297455 29114120)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224069121622886733106447908864, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223914379117976060572085518336, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223837007865520724304904323072, 0, true⟩) (by decide +kernel) c4_B0d_sub_136_p0 c4_B0d_sub_136_p1) c4_B0d_sub_136_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423223991750370431396839266713600, 0, true⟩) (by decide +kernel) c4_B0d_sub_136_p3 c4_B0d_sub_136_p4) c4_B0d_sub_136_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224223864127797405640810299392, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224146492875342069373629104128, 0, true⟩) (by decide +kernel) c4_B0d_sub_136_p6 c4_B0d_sub_136_p7) c4_B0d_sub_136_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224301235380252741907991494656, 0, true⟩) (by decide +kernel) c4_B0d_sub_136_p9 c4_B0d_sub_136_p10) c4_B0d_sub_136_p11)))

private theorem c4_B0d_sub_137_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14455439 14455439) (.lf 15519395 15945796)) (.spT (.lf 14438197 14438197) (.lf 15511814 15930633))) (.lf 20933091 20933091)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14421042 14421042) (.lf 15489113 15915667)) (.spT (.lf 14403975 14403975) (.lf 15481547 15900533))) (.lf 20904472 20904472)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26122117 26122117) (.lf 28283905 29086380)) (.spT (.lf 26098051 26098051) (.lf 28256338 29058813))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14386995 14386995) (.lf 15459795 15881923)) (.spT (.lf 14370101 14370101) (.lf 15444683 15866810))) (.lf 20876245 20876245)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14353292 14353292) (.lf 15429537 15844223)) (.spT (.lf 14336569 14336569) (.lf 15421992 15829133))) (.lf 20848405 20848405)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩ ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26074412 26074412) (.lf 28256257 29047140)) (.spT (.lf 26051194 26051194) (.lf 28228744 29019627))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14319930 14319930) (.lf 15389457 15809626)) (.spT (.lf 14303376 14303376) (.lf 15374457 15794627))) (.lf 20820948 20820948)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14286905 14286905) (.lf 15374252 15785757)) (.spT (.lf 14270517 14270517) (.lf 15344311 15755817))) (.lf 20793868 20793868)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩ ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26028392 26028392) (.lf 28208882 29001902)) (.spT (.lf 26006002 26006002) (.lf 28181334 28960581))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14254212 14254212) (.lf 15335087 15746776)) (.spT (.lf 14237988 14237988) (.lf 15320133 15731822))) (.lf 20767162 20767162)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14221846 14221846) (.lf 15305157 15716949)) (.spT (.lf 14205786 14205786) (.lf 15290225 15694551))) (.lf 20740824 20740824)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_137_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25984020 25984020) (.lf 28167587 28960283)) (.spT (.lf 25962439 25962439) (.lf 28153840 28932789))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_137 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14455439 14455439) (.lf 15519395 15945796)) (.spT (.lf 14438197 14438197) (.lf 15511814 15930633))) (.lf 20933091 20933091)) (.spT (.spC (.spT (.lf 14421042 14421042) (.lf 15489113 15915667)) (.spT (.lf 14403975 14403975) (.lf 15481547 15900533))) (.lf 20904472 20904472))) (.spC (.spT (.lf 26122117 26122117) (.lf 28283905 29086380)) (.spT (.lf 26098051 26098051) (.lf 28256338 29058813)))) (.spT (.spC (.spT (.spC (.spT (.lf 14386995 14386995) (.lf 15459795 15881923)) (.spT (.lf 14370101 14370101) (.lf 15444683 15866810))) (.lf 20876245 20876245)) (.spT (.spC (.spT (.lf 14353292 14353292) (.lf 15429537 15844223)) (.spT (.lf 14336569 14336569) (.lf 15421992 15829133))) (.lf 20848405 20848405))) (.spC (.spT (.lf 26074412 26074412) (.lf 28256257 29047140)) (.spT (.lf 26051194 26051194) (.lf 28228744 29019627))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14319930 14319930) (.lf 15389457 15809626)) (.spT (.lf 14303376 14303376) (.lf 15374457 15794627))) (.lf 20820948 20820948)) (.spT (.spC (.spT (.lf 14286905 14286905) (.lf 15374252 15785757)) (.spT (.lf 14270517 14270517) (.lf 15344311 15755817))) (.lf 20793868 20793868))) (.spC (.spT (.lf 26028392 26028392) (.lf 28208882 29001902)) (.spT (.lf 26006002 26006002) (.lf 28181334 28960581)))) (.spT (.spC (.spT (.spC (.spT (.lf 14254212 14254212) (.lf 15335087 15746776)) (.spT (.lf 14237988 14237988) (.lf 15320133 15731822))) (.lf 20767162 20767162)) (.spT (.spC (.spT (.lf 14221846 14221846) (.lf 15305157 15716949)) (.spT (.lf 14205786 14205786) (.lf 15290225 15694551))) (.lf 20740824 20740824))) (.spC (.spT (.lf 25984020 25984020) (.lf 28167587 28960283)) (.spT (.lf 25962439 25962439) (.lf 28153840 28932789)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224688091642529423243897470976, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224533349137618750709535080448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224455977885163414442353885184, 0, true⟩) (by decide +kernel) c4_B0d_sub_137_p0 c4_B0d_sub_137_p1) c4_B0d_sub_137_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224610720390074086976716275712, 0, true⟩) (by decide +kernel) c4_B0d_sub_137_p3 c4_B0d_sub_137_p4) c4_B0d_sub_137_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224842834147440095778259861504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224765462894984759511078666240, 0, true⟩) (by decide +kernel) c4_B0d_sub_137_p6 c4_B0d_sub_137_p7) c4_B0d_sub_137_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423224920205399895432045441056768, 0, true⟩) (by decide +kernel) c4_B0d_sub_137_p9 c4_B0d_sub_137_p10) c4_B0d_sub_137_p11)))

private theorem c4_B0d_sub_138_p0 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14189805 14189805) (.lf 15274117 15681597)) (.spT (.lf 14173905 14173905) (.lf 15259215 15666695))) (.lf 20714851 20714851)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p1 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14158085 14158085) (.lf 15248858 15650694)) (.spT (.lf 14142343 14142343) (.lf 15234039 15635875))) (.lf 20689239 20689239)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p2 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25941256 25941256) (.lf 28149781 28920950)) (.spT (.lf 25920466 25920466) (.lf 28122264 28893433))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p3 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14126680 14126680) (.lf 15226532 15626148)) (.spT (.lf 14111095 14111095) (.lf 15211734 15611351))) (.lf 20663982 20663982)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p4 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14095588 14095588) (.lf 15182111 15581871)) (.spT (.lf 14080158 14080158) (.lf 15167342 15567103))) (.lf 20639078 20639078)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p5 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25900065 25900065) (.lf 28108566 28868311)) (.spT (.lf 25880049 25880049) (.lf 28081089 28854573))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p6 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14064805 14064805) (.lf 15167288 15564411)) (.spT (.lf 14049527 14049527) (.lf 15152534 15549657))) (.lf 20614521 20614521)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p7 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14034326 14034326) (.lf 15130381 15518966)) (.spT (.lf 14019200 14019200) (.lf 15115648 15504233))) (.lf 20590309 20590309)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p8 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25860413 25860413) (.lf 28067465 28826912)) (.spT (.lf 25841153 25841153) (.lf 28053753 28813200))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p9 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14004149 14004149) (.lf 15103639 15494470)) (.spT (.lf 13989172 13989172) (.lf 15088861 15479691))) (.lf 20566437 20566437)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p10 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13974270 13974270) (.lf 15071418 15462350)) (.spT (.lf 13959441 13959441) (.lf 15064073 15455005))) (.lf 20542901 20542901)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_138_p11 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 25822265 25822265) (.lf 28040062 28795275)) (.spT (.lf 25803744 25803744) (.lf 28026371 28781584))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_138 :
    evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14189805 14189805) (.lf 15274117 15681597)) (.spT (.lf 14173905 14173905) (.lf 15259215 15666695))) (.lf 20714851 20714851)) (.spT (.spC (.spT (.lf 14158085 14158085) (.lf 15248858 15650694)) (.spT (.lf 14142343 14142343) (.lf 15234039 15635875))) (.lf 20689239 20689239))) (.spC (.spT (.lf 25941256 25941256) (.lf 28149781 28920950)) (.spT (.lf 25920466 25920466) (.lf 28122264 28893433)))) (.spT (.spC (.spT (.spC (.spT (.lf 14126680 14126680) (.lf 15226532 15626148)) (.spT (.lf 14111095 14111095) (.lf 15211734 15611351))) (.lf 20663982 20663982)) (.spT (.spC (.spT (.lf 14095588 14095588) (.lf 15182111 15581871)) (.spT (.lf 14080158 14080158) (.lf 15167342 15567103))) (.lf 20639078 20639078))) (.spC (.spT (.lf 25900065 25900065) (.lf 28108566 28868311)) (.spT (.lf 25880049 25880049) (.lf 28081089 28854573))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14064805 14064805) (.lf 15167288 15564411)) (.spT (.lf 14049527 14049527) (.lf 15152534 15549657))) (.lf 20614521 20614521)) (.spT (.spC (.spT (.lf 14034326 14034326) (.lf 15130381 15518966)) (.spT (.lf 14019200 14019200) (.lf 15115648 15504233))) (.lf 20590309 20590309))) (.spC (.spT (.lf 25860413 25860413) (.lf 28067465 28826912)) (.spT (.lf 25841153 25841153) (.lf 28053753 28813200)))) (.spT (.spC (.spT (.spC (.spT (.lf 14004149 14004149) (.lf 15103639 15494470)) (.spT (.lf 13989172 13989172) (.lf 15088861 15479691))) (.lf 20566437 20566437)) (.spT (.spC (.spT (.lf 13974270 13974270) (.lf 15071418 15462350)) (.spT (.lf 13959441 13959441) (.lf 15064073 15455005))) (.lf 20542901 20542901))) (.spC (.spT (.lf 25822265 25822265) (.lf 28040062 28795275)) (.spT (.lf 25803744 25803744) (.lf 28026371 28781584)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225074947904806104579803447296, 0, true⟩) (by decide +kernel) c4_B0d_sub_138_p0 c4_B0d_sub_138_p1) c4_B0d_sub_138_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225229690409716777114165837824, 0, true⟩) (by decide +kernel) c4_B0d_sub_138_p3 c4_B0d_sub_138_p4) c4_B0d_sub_138_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225384432914627449648528228352, 0, true⟩) (by decide +kernel) c4_B0d_sub_138_p6 c4_B0d_sub_138_p7) c4_B0d_sub_138_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225539175419538122182890618880, 0, true⟩) (by decide +kernel) c4_B0d_sub_138_p9 c4_B0d_sub_138_p10) c4_B0d_sub_138_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223140666593422697900273565696, 0, true⟩ ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 15057234 15057234) (.lf 16080267 16559284)) (.spT (.lf 15036851 15036851) (.lf 16064594 16535774))) (.lf 21448486 21448486)) (.spT (.spC (.spT (.lf 15016577 15016577) (.lf 16048799 16520136)) (.spT (.lf 14996410 14996410) (.lf 16025336 16496673))) (.lf 21412878 21412878))) (.spC (.spT (.lf 26569651 26569651) (.lf 28650177 29544279)) (.spT (.lf 26537997 26537997) (.lf 28636174 29502270)))) (.spT (.spC (.spT (.spC (.spT (.lf 14976351 14976351) (.lf 16000708 16475282)) (.spT (.lf 14956399 14956399) (.lf 15985097 16451866))) (.lf 21377751 21377751)) (.spT (.spC (.spT (.lf 14936552 14936552) (.lf 15969487 16436412)) (.spT (.lf 14916810 14916810) (.lf 15953907 16413042))) (.lf 21343099 21343099))) (.spC (.spT (.lf 26506863 26506863) (.lf 28608250 29473180)) (.spT (.lf 26476243 26476243) (.lf 28580298 29445229))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14897173 14897173) (.lf 15930597 16395635)) (.spT (.lf 14877640 14877640) (.lf 15922823 16380086))) (.lf 21308915 21308915)) (.spT (.spC (.spT (.lf 14858209 14858209) (.lf 15899498 16355647)) (.spT (.lf 14838881 14838881) (.lf 15883971 16332356))) (.lf 21275192 21275192))) (.spC (.spT (.lf 26446131 26446131) (.lf 28552496 29419383)) (.spT (.lf 26416521 26416521) (.lf 28524627 29377578)))) (.spT (.spC (.spT (.spC (.spT (.lf 14819654 14819654) (.lf 15852978 16312482)) (.spT (.lf 14800528 14800528) (.lf 15845230 16296985))) (.lf 21241926 21241926)) (.spT (.spC (.spT (.lf 14781502 14781502) (.lf 15821985 16281639)) (.spT (.lf 14762576 14762576) (.lf 15806519 16258439))) (.lf 21209110 21209110))) (.spC (.spT (.lf 26387404 26387404) (.lf 28496757 29349295)) (.spT (.lf 26358776 26358776) (.lf 28482856 29321493)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423223759636613065388037723127808, 0, true⟩ ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14743749 14743749) (.lf 15794384 16242699)) (.spT (.lf 14725020 14725020) (.lf 15771270 16219585))) (.lf 21176738 21176738)) (.spT (.spC (.spT (.lf 14706388 14706388) (.lf 15755827 16202994)) (.spT (.lf 14687853 14687853) (.lf 15740440 16187607))) (.lf 21144804 21144804))) (.spC (.spT (.lf 26330630 26330630) (.lf 28449916 29307877)) (.spT (.lf 26302961 26302961) (.lf 28436011 29266162)))) (.spT (.spC (.spT (.spC (.spT (.lf 14669415 14669415) (.lf 15723460 16169566)) (.spT (.lf 14651072 14651072) (.lf 15708105 16154211))) (.lf 21113304 21113304)) (.spT (.spC (.spT (.lf 14632825 14632825) (.lf 15687805 16126405)) (.spT (.lf 14614671 14614671) (.lf 15672515 16111115))) (.lf 21082230 21082230))) (.spC (.spT (.lf 26275761 26275761) (.lf 28408255 29244508)) (.spT (.lf 26249026 26249026) (.lf 28394377 29216752))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14596612 14596612) (.lf 15649539 16093893)) (.spT (.lf 14578646 14578646) (.lf 15634271 16070991))) (.lf 21051579 21051579)) (.spT (.spC (.spT (.lf 14560772 14560772) (.lf 15619003 16055862)) (.spT (.lf 14542990 14542990) (.lf 15603765 16040624))) (.lf 21021345 21021345))) (.spC (.spT (.lf 26222749 26222749) (.lf 28366621 29188562)) (.spT (.lf 26196925 26196925) (.lf 28338933 29160873)))) (.spT (.spC (.spT (.spC (.spT (.lf 14525299 14525299) (.lf 15587548 16020938)) (.spT (.lf 14507700 14507700) (.lf 15572333 16005723))) (.lf 20991522 20991522)) (.spT (.spC (.spT (.lf 14490190 14490190) (.lf 15557163 15983098)) (.spT (.lf 14472770 14472770) (.lf 15541978 15967913))) (.lf 20962106 20962106))) (.spC (.spT (.lf 26171549 26171549) (.lf 28325089 29141754)) (.spT (.lf 26146615 26146615) (.lf 28297455 29114120)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224378606632708078175172689920, 0, true⟩ ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14455439 14455439) (.lf 15519395 15945796)) (.spT (.lf 14438197 14438197) (.lf 15511814 15930633))) (.lf 20933091 20933091)) (.spT (.spC (.spT (.lf 14421042 14421042) (.lf 15489113 15915667)) (.spT (.lf 14403975 14403975) (.lf 15481547 15900533))) (.lf 20904472 20904472))) (.spC (.spT (.lf 26122117 26122117) (.lf 28283905 29086380)) (.spT (.lf 26098051 26098051) (.lf 28256338 29058813)))) (.spT (.spC (.spT (.spC (.spT (.lf 14386995 14386995) (.lf 15459795 15881923)) (.spT (.lf 14370101 14370101) (.lf 15444683 15866810))) (.lf 20876245 20876245)) (.spT (.spC (.spT (.lf 14353292 14353292) (.lf 15429537 15844223)) (.spT (.lf 14336569 14336569) (.lf 15421992 15829133))) (.lf 20848405 20848405))) (.spC (.spT (.lf 26074412 26074412) (.lf 28256257 29047140)) (.spT (.lf 26051194 26051194) (.lf 28228744 29019627))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14319930 14319930) (.lf 15389457 15809626)) (.spT (.lf 14303376 14303376) (.lf 15374457 15794627))) (.lf 20820948 20820948)) (.spT (.spC (.spT (.lf 14286905 14286905) (.lf 15374252 15785757)) (.spT (.lf 14270517 14270517) (.lf 15344311 15755817))) (.lf 20793868 20793868))) (.spC (.spT (.lf 26028392 26028392) (.lf 28208882 29001902)) (.spT (.lf 26006002 26006002) (.lf 28181334 28960581)))) (.spT (.spC (.spT (.spC (.spT (.lf 14254212 14254212) (.lf 15335087 15746776)) (.spT (.lf 14237988 14237988) (.lf 15320133 15731822))) (.lf 20767162 20767162)) (.spT (.spC (.spT (.lf 14221846 14221846) (.lf 15305157 15716949)) (.spT (.lf 14205786 14205786) (.lf 15290225 15694551))) (.lf 20740824 20740824))) (.spC (.spT (.lf 25984020 25984020) (.lf 28167587 28960283)) (.spT (.lf 25962439 25962439) (.lf 28153840 28932789)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14189805 14189805) (.lf 15274117 15681597)) (.spT (.lf 14173905 14173905) (.lf 15259215 15666695))) (.lf 20714851 20714851)) (.spT (.spC (.spT (.lf 14158085 14158085) (.lf 15248858 15650694)) (.spT (.lf 14142343 14142343) (.lf 15234039 15635875))) (.lf 20689239 20689239))) (.spC (.spT (.lf 25941256 25941256) (.lf 28149781 28920950)) (.spT (.lf 25920466 25920466) (.lf 28122264 28893433)))) (.spT (.spC (.spT (.spC (.spT (.lf 14126680 14126680) (.lf 15226532 15626148)) (.spT (.lf 14111095 14111095) (.lf 15211734 15611351))) (.lf 20663982 20663982)) (.spT (.spC (.spT (.lf 14095588 14095588) (.lf 15182111 15581871)) (.spT (.lf 14080158 14080158) (.lf 15167342 15567103))) (.lf 20639078 20639078))) (.spC (.spT (.lf 25900065 25900065) (.lf 28108566 28868311)) (.spT (.lf 25880049 25880049) (.lf 28081089 28854573))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14064805 14064805) (.lf 15167288 15564411)) (.spT (.lf 14049527 14049527) (.lf 15152534 15549657))) (.lf 20614521 20614521)) (.spT (.spC (.spT (.lf 14034326 14034326) (.lf 15130381 15518966)) (.spT (.lf 14019200 14019200) (.lf 15115648 15504233))) (.lf 20590309 20590309))) (.spC (.spT (.lf 25860413 25860413) (.lf 28067465 28826912)) (.spT (.lf 25841153 25841153) (.lf 28053753 28813200)))) (.spT (.spC (.spT (.spC (.spT (.lf 14004149 14004149) (.lf 15103639 15494470)) (.spT (.lf 13989172 13989172) (.lf 15088861 15479691))) (.lf 20566437 20566437)) (.spT (.spC (.spT (.lf 13974270 13974270) (.lf 15071418 15462350)) (.spT (.lf 13959441 13959441) (.lf 15064073 15455005))) (.lf 20542901 20542901))) (.spC (.spT (.lf 25822265 25822265) (.lf 28040062 28795275)) (.spT (.lf 25803744 25803744) (.lf 28026371 28781584)))))) = true) :=
  ⟨c4_B0d_sub_135, c4_B0d_sub_136, c4_B0d_sub_137, c4_B0d_sub_138⟩
