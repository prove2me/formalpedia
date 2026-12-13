-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B4_P00_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:41.823895+00:00
-- url     : https://prove2.me/submissions/25bf757c-0476-4429-9245-2a9918bd6fa9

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
import Definitions.hex_6f.hex_03.Def_YuHalf_Cert_Data_C4_B4_Base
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

private theorem c4_B4_sub_14_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16927346 23185901) (.lf 20833656 28536733)) (.spT (.lf 16755241 22923786) (.lf 20671527 28293539))) (.spC (.spT (.lf 16568654 22669476) (.lf 20490702 28032277)) (.spT (.lf 16455722 22486557) (.lf 20351038 27812805)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_14_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩ ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 16288188 22211515) (.lf 20192621 27575180)) (.spT (.lf 16122300 21978412) (.lf 20035480 27339468))) (.spC (.spT (.lf 16012392 21839582) (.lf 19898895 27125226)) (.spT (.lf 15733652 21513705) (.lf 19744190 26912507)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_14_p2 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩ ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.lf 15627274 21358960) (.lf 19610697 26721260)) (.spT (.lf 15520863 21185631) (.lf 19477162 26511418))) (.spC (.spT (.lf 15415160 20881119) (.lf 19344515 26321764)) (.spT (.lf 15325013 20733820) (.lf 19231389 26142648)))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_14_p3 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩ ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 15086243 20587260) (.lf 15086243 20587260)) (.lf 19119199 25964535)) (.spT (.spC (.lf 14983515 20437891) (.lf 14983515 20437891)) (.lf 18989010 25778550))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_14_p4 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.lf 14895635 20154782) (.lf 14895635 20154782)) (.lf 18877636 25611598)) (.spT (.spC (.lf 14808610 20021230) (.lf 14765226 19992307)) (.lf 18767348 25446166))) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_14 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16927346 23185901) (.lf 20833656 28536733)) (.spT (.lf 16755241 22923786) (.lf 20671527 28293539))) (.spC (.spT (.lf 16568654 22669476) (.lf 20490702 28032277)) (.spT (.lf 16455722 22486557) (.lf 20351038 27812805)))) (.spC (.spC (.spT (.lf 16288188 22211515) (.lf 20192621 27575180)) (.spT (.lf 16122300 21978412) (.lf 20035480 27339468))) (.spC (.spT (.lf 16012392 21839582) (.lf 19898895 27125226)) (.spT (.lf 15733652 21513705) (.lf 19744190 26912507))))) (.spC (.spC (.spC (.spT (.lf 15627274 21358960) (.lf 19610697 26721260)) (.spT (.lf 15520863 21185631) (.lf 19477162 26511418))) (.spC (.spT (.lf 15415160 20881119) (.lf 19344515 26321764)) (.spT (.lf 15325013 20733820) (.lf 19231389 26142648)))) (.spC (.spC (.spT (.spC (.lf 15086243 20587260) (.lf 15086243 20587260)) (.lf 19119199 25964535)) (.spT (.spC (.lf 14983515 20437891) (.lf 14983515 20437891)) (.lf 18989010 25778550))) (.spC (.spT (.spC (.lf 14895635 20154782) (.lf 14895635 20154782)) (.lf 18877636 25611598)) (.spT (.spC (.lf 14808610 20021230) (.lf 14765226 19992307)) (.lf 18767348 25446166)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208362757374453470868665270272, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208324071748225802735074672640, 0, true⟩) (by decide +kernel) c4_B4_sub_14_p0 c4_B4_sub_14_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208401443000681139002255867904, 0, true⟩) (by decide +kernel) c4_B4_sub_14_p2 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208420785813794973069051166720, 0, true⟩) (by decide +kernel) c4_B4_sub_14_p3 c4_B4_sub_14_p4)))

private theorem c4_B4_sub_15_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15046287 15046287) (.lf 14702778 19902352)) (.spT (.lf 14975704 14975704) (.lf 14645290 19830491))) (.lf 18651438 25279411)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩ ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14906000 14906000) (.lf 14595372 19748067)) (.spT (.lf 14837159 14837159) (.lf 14538191 19662296))) (.lf 18551455 25124892)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p2 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩ ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14769166 14769166) (.lf 14472020 19577717)) (.spT (.lf 14702004 14702004) (.lf 14429787 19507328))) (.lf 18452107 24971219)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p3 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩ ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14635658 14635658) (.lf 14373475 19430502)) (.spT (.lf 14570113 14570113) (.lf 14324491 19353526))) (.lf 18344305 24827483)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p4 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩ ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14505356 14505356) (.lf 14275333 19276705)) (.spT (.lf 14441372 14441372) (.lf 14219624 19200106))) (.lf 18254599 24675148)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p5 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩ ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14378146 14378146) (.lf 14171103 19128677)) (.spT (.lf 14315666 14315666) (.lf 14129546 19059414))) (.lf 18156743 24532812)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p6 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩ ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14253919 14253919) (.lf 14067657 18974672)) (.spT (.lf 14192892 14192892) (.lf 14026322 18919559))) (.lf 18059509 24391202)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p7 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩ ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14132571 14132571) (.lf 13971745 18838444)) (.spT (.lf 14072945 14072945) (.lf 13930611 18769888))) (.lf 17971586 24259316)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p8 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩ ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14014003 14014003) (.lf 13873877 18699523)) (.spT (.lf 13955731 13955731) (.lf 13833350 18631977))) (.lf 17885543 24122006)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p9 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩ ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13898120 13898120) (.lf 13786101 18570314)) (.spT (.lf 13841157 13841157) (.lf 13739049 18509819))) (.lf 17798381 23999980)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p10 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩ ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13784831 13784831) (.lf 13705479 18443773)) (.spT (.lf 13729133 13729133) (.lf 13651942 18376851))) (.lf 17720216 23869669)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p11 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩ ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13674052 13674052) (.lf 13605478 18311540)) (.spT (.lf 13619576 13619576) (.lf 13565501 18258237))) (.lf 17642609 23740325)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p12 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩ ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13565698 13565698) (.lf 13521388 18187124)) (.spT (.lf 13512406 13512406) (.lf 13482005 18121486))) (.lf 17557711 23621399)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p13 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩ ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13459691 13459691) (.lf 13442430 18067690)) (.spT (.lf 13407544 13407544) (.lf 13403240 18002373))) (.lf 17472147 23501609)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p14 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩ ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13355956 13355956) (.lf 13363870 17943446)) (.spT (.lf 13304918 13304918) (.lf 13311820 17878383))) (.lf 17403862 23382153)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_15_p15 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13254421 13254421) (.lf 13279415 17824065)) (.spT (.lf 13204456 13204456) (.lf 13234048 17772218))) (.lf 17336077 23280475)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_15 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15046287 15046287) (.lf 14702778 19902352)) (.spT (.lf 14975704 14975704) (.lf 14645290 19830491))) (.lf 18651438 25279411)) (.spT (.spC (.spT (.lf 14906000 14906000) (.lf 14595372 19748067)) (.spT (.lf 14837159 14837159) (.lf 14538191 19662296))) (.lf 18551455 25124892))) (.spC (.spT (.spC (.spT (.lf 14769166 14769166) (.lf 14472020 19577717)) (.spT (.lf 14702004 14702004) (.lf 14429787 19507328))) (.lf 18452107 24971219)) (.spT (.spC (.spT (.lf 14635658 14635658) (.lf 14373475 19430502)) (.spT (.lf 14570113 14570113) (.lf 14324491 19353526))) (.lf 18344305 24827483)))) (.spC (.spC (.spT (.spC (.spT (.lf 14505356 14505356) (.lf 14275333 19276705)) (.spT (.lf 14441372 14441372) (.lf 14219624 19200106))) (.lf 18254599 24675148)) (.spT (.spC (.spT (.lf 14378146 14378146) (.lf 14171103 19128677)) (.spT (.lf 14315666 14315666) (.lf 14129546 19059414))) (.lf 18156743 24532812))) (.spC (.spT (.spC (.spT (.lf 14253919 14253919) (.lf 14067657 18974672)) (.spT (.lf 14192892 14192892) (.lf 14026322 18919559))) (.lf 18059509 24391202)) (.spT (.spC (.spT (.lf 14132571 14132571) (.lf 13971745 18838444)) (.spT (.lf 14072945 14072945) (.lf 13930611 18769888))) (.lf 17971586 24259316))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14014003 14014003) (.lf 13873877 18699523)) (.spT (.lf 13955731 13955731) (.lf 13833350 18631977))) (.lf 17885543 24122006)) (.spT (.spC (.spT (.lf 13898120 13898120) (.lf 13786101 18570314)) (.spT (.lf 13841157 13841157) (.lf 13739049 18509819))) (.lf 17798381 23999980))) (.spC (.spT (.spC (.spT (.lf 13784831 13784831) (.lf 13705479 18443773)) (.spT (.lf 13729133 13729133) (.lf 13651942 18376851))) (.lf 17720216 23869669)) (.spT (.spC (.spT (.lf 13674052 13674052) (.lf 13605478 18311540)) (.spT (.lf 13619576 13619576) (.lf 13565501 18258237))) (.lf 17642609 23740325)))) (.spC (.spC (.spT (.spC (.spT (.lf 13565698 13565698) (.lf 13521388 18187124)) (.spT (.lf 13512406 13512406) (.lf 13482005 18121486))) (.lf 17557711 23621399)) (.spT (.spC (.spT (.lf 13459691 13459691) (.lf 13442430 18067690)) (.spT (.lf 13407544 13407544) (.lf 13403240 18002373))) (.lf 17472147 23501609))) (.spC (.spT (.spC (.spT (.lf 13355956 13355956) (.lf 13363870 17943446)) (.spT (.lf 13304918 13304918) (.lf 13311820 17878383))) (.lf 17403862 23382153)) (.spT (.spC (.spT (.lf 13254421 13254421) (.lf 13279415 17824065)) (.spT (.lf 13204456 13204456) (.lf 13234048 17772218))) (.lf 17336077 23280475)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208517499879364143403027660800, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208478814253136475269437063168, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208459471440022641202641764352, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208449800033465724169244114944, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p0 c4_B4_sub_15_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208469142846579558236039413760, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p2 c4_B4_sub_15_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208498157066250309336232361984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208488485659693392302834712576, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p4 c4_B4_sub_15_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208507828472807226369630011392, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p6 c4_B4_sub_15_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208556185505591811536618258432, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208536842692477977469822959616, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208527171285921060436425310208, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p8 c4_B4_sub_15_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208546514099034894503220609024, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p10 c4_B4_sub_15_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208575528318705645603413557248, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208565856912148728570015907840, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p12 c4_B4_sub_15_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208585199725262562636811206656, 0, true⟩) (by decide +kernel) c4_B4_sub_15_p14 c4_B4_sub_15_p15))))

private theorem c4_B4_sub_16_p0 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13155015 13155015) (.lf 13195735 17706795)) (.spT (.lf 13106090 13106090) (.lf 13163488 17655199))) (.lf 17252094 23168361)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p1 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩ ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 13057673 13057673) (.lf 13131441 17605942)) (.spT (.lf 13009756 13009756) (.lf 13080046 17541698))) (.lf 17184834 23059064)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p2 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩ ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12962332 12962332) (.lf 13048119 17492439)) (.spT (.lf 12915392 12915392) (.lf 13010115 17429099))) (.lf 17117836 22950160)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p3 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩ ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12868929 12868929) (.lf 12972012 17375757)) (.spT (.lf 12822937 12822937) (.lf 12934155 17325282))) (.lf 17051100 22850056)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p4 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩ ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12777407 12777407) (.lf 12896689 17278422)) (.spT (.lf 12732334 12732334) (.lf 12865264 17221857))) (.lf 16985137 22751111)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p5 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩ ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12687710 12687710) (.lf 12833888 17175388)) (.spT (.lf 12643529 12643529) (.lf 12796326 17119044))) (.lf 16918918 22651783)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p6 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩ ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12599783 12599783) (.lf 12758909 17072853)) (.spT (.lf 12556468 12556468) (.lf 12727729 17016728))) (.lf 16852957 22552841)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p7 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩ ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12513575 12513575) (.lf 12690532 16970815)) (.spT (.lf 12471100 12471100) (.lf 12647050 16921121))) (.lf 16787253 22454286)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p8 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩ ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 12429036 12429036) (.lf 12621703 16871998)) (.spT (.lf 10530267 14066918) (.lf 12596955 16822502))) (.lf 16720759 22370872)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p9 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩ ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10496659 14027542) (.lf 12556751 16774332)) (.spT (.lf 10471007 13991294) (.lf 12526065 16731371))) (.lf 16671868 22273090)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p10 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩ ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10452340 13950617) (.lf 12503734 16685808)) (.spT (.lf 10421837 13909946) (.lf 12467245 16637156))) (.lf 16606775 22191668)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p11 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩ ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10391295 13866636) (.lf 12430708 16585853)) (.spT (.lf 10365975 13830856) (.lf 12400418 16543448))) (.lf 16541968 22094458)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p12 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩ ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10340721 13791240) (.lf 12370209 16497223)) (.spT (.lf 10219069 13659159) (.lf 12340008 16454942))) (.lf 16493611 22013885)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p13 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩ ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10194176 13619913) (.lf 12309948 16408885)) (.spT (.lf 10169239 13584578) (.lf 12279836 16366728))) (.lf 16445384 21933507)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p14 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩ ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10151023 13545008) (.lf 12257840 16322175)) (.spT (.lf 10121371 13511346) (.lf 12222033 16280401))) (.lf 16381363 21853472)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B4_sub_16_p15 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10096675 13476266) (.lf 12192211 16238564)) (.spT (.lf 10076965 13440006) (.lf 12168410 16196911))) (.lf 16333418 21765572)) = true :=
  (evalC4Tree_of_params p_fn4_B4_s0_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B4_sub_16 :
    evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13155015 13155015) (.lf 13195735 17706795)) (.spT (.lf 13106090 13106090) (.lf 13163488 17655199))) (.lf 17252094 23168361)) (.spT (.spC (.spT (.lf 13057673 13057673) (.lf 13131441 17605942)) (.spT (.lf 13009756 13009756) (.lf 13080046 17541698))) (.lf 17184834 23059064))) (.spC (.spT (.spC (.spT (.lf 12962332 12962332) (.lf 13048119 17492439)) (.spT (.lf 12915392 12915392) (.lf 13010115 17429099))) (.lf 17117836 22950160)) (.spT (.spC (.spT (.lf 12868929 12868929) (.lf 12972012 17375757)) (.spT (.lf 12822937 12822937) (.lf 12934155 17325282))) (.lf 17051100 22850056)))) (.spC (.spC (.spT (.spC (.spT (.lf 12777407 12777407) (.lf 12896689 17278422)) (.spT (.lf 12732334 12732334) (.lf 12865264 17221857))) (.lf 16985137 22751111)) (.spT (.spC (.spT (.lf 12687710 12687710) (.lf 12833888 17175388)) (.spT (.lf 12643529 12643529) (.lf 12796326 17119044))) (.lf 16918918 22651783))) (.spC (.spT (.spC (.spT (.lf 12599783 12599783) (.lf 12758909 17072853)) (.spT (.lf 12556468 12556468) (.lf 12727729 17016728))) (.lf 16852957 22552841)) (.spT (.spC (.spT (.lf 12513575 12513575) (.lf 12690532 16970815)) (.spT (.lf 12471100 12471100) (.lf 12647050 16921121))) (.lf 16787253 22454286))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12429036 12429036) (.lf 12621703 16871998)) (.spT (.lf 10530267 14066918) (.lf 12596955 16822502))) (.lf 16720759 22370872)) (.spT (.spC (.spT (.lf 10496659 14027542) (.lf 12556751 16774332)) (.spT (.lf 10471007 13991294) (.lf 12526065 16731371))) (.lf 16671868 22273090))) (.spC (.spT (.spC (.spT (.lf 10452340 13950617) (.lf 12503734 16685808)) (.spT (.lf 10421837 13909946) (.lf 12467245 16637156))) (.lf 16606775 22191668)) (.spT (.spC (.spT (.lf 10391295 13866636) (.lf 12430708 16585853)) (.spT (.lf 10365975 13830856) (.lf 12400418 16543448))) (.lf 16541968 22094458)))) (.spC (.spC (.spT (.spC (.spT (.lf 10340721 13791240) (.lf 12370209 16497223)) (.spT (.lf 10219069 13659159) (.lf 12340008 16454942))) (.lf 16493611 22013885)) (.spT (.spC (.spT (.lf 10194176 13619913) (.lf 12309948 16408885)) (.spT (.lf 10169239 13584578) (.lf 12279836 16366728))) (.lf 16445384 21933507))) (.spC (.spT (.spC (.spT (.lf 10151023 13545008) (.lf 12257840 16322175)) (.spT (.lf 10121371 13511346) (.lf 12222033 16280401))) (.lf 16381363 21853472)) (.spT (.spC (.spT (.lf 10096675 13476266) (.lf 12192211 16238564)) (.spT (.lf 10076965 13440006) (.lf 12168410 16196911))) (.lf 16333418 21765572)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208672242384274815937390051328, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208633556758047147803799453696, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208614213944933313737004154880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208604542538376396703606505472, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p0 c4_B4_sub_16_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208623885351490230770401804288, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p2 c4_B4_sub_16_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208652899571160981870594752512, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208643228164604064837197103104, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p4 c4_B4_sub_16_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208662570977717898903992401920, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p6 c4_B4_sub_16_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208710928010502484070980648960, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208691585197388650004185350144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208681913790831732970787700736, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p8 c4_B4_sub_16_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208701256603945567037582999552, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p10 c4_B4_sub_16_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208730270823616318137775947776, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208720599417059401104378298368, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p12 c4_B4_sub_16_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208739942230173235171173597184, 0, true⟩) (by decide +kernel) c4_B4_sub_16_p14 c4_B4_sub_16_p15))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.lf 16927346 23185901) (.lf 20833656 28536733)) (.spT (.lf 16755241 22923786) (.lf 20671527 28293539))) (.spC (.spT (.lf 16568654 22669476) (.lf 20490702 28032277)) (.spT (.lf 16455722 22486557) (.lf 20351038 27812805)))) (.spC (.spC (.spT (.lf 16288188 22211515) (.lf 20192621 27575180)) (.spT (.lf 16122300 21978412) (.lf 20035480 27339468))) (.spC (.spT (.lf 16012392 21839582) (.lf 19898895 27125226)) (.spT (.lf 15733652 21513705) (.lf 19744190 26912507))))) (.spC (.spC (.spC (.spT (.lf 15627274 21358960) (.lf 19610697 26721260)) (.spT (.lf 15520863 21185631) (.lf 19477162 26511418))) (.spC (.spT (.lf 15415160 20881119) (.lf 19344515 26321764)) (.spT (.lf 15325013 20733820) (.lf 19231389 26142648)))) (.spC (.spC (.spT (.spC (.lf 15086243 20587260) (.lf 15086243 20587260)) (.lf 19119199 25964535)) (.spT (.spC (.lf 14983515 20437891) (.lf 14983515 20437891)) (.lf 18989010 25778550))) (.spC (.spT (.spC (.lf 14895635 20154782) (.lf 14895635 20154782)) (.lf 18877636 25611598)) (.spT (.spC (.lf 14808610 20021230) (.lf 14765226 19992307)) (.lf 18767348 25446166)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208440128626908807135846465536, 0, true⟩ ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15046287 15046287) (.lf 14702778 19902352)) (.spT (.lf 14975704 14975704) (.lf 14645290 19830491))) (.lf 18651438 25279411)) (.spT (.spC (.spT (.lf 14906000 14906000) (.lf 14595372 19748067)) (.spT (.lf 14837159 14837159) (.lf 14538191 19662296))) (.lf 18551455 25124892))) (.spC (.spT (.spC (.spT (.lf 14769166 14769166) (.lf 14472020 19577717)) (.spT (.lf 14702004 14702004) (.lf 14429787 19507328))) (.lf 18452107 24971219)) (.spT (.spC (.spT (.lf 14635658 14635658) (.lf 14373475 19430502)) (.spT (.lf 14570113 14570113) (.lf 14324491 19353526))) (.lf 18344305 24827483)))) (.spC (.spC (.spT (.spC (.spT (.lf 14505356 14505356) (.lf 14275333 19276705)) (.spT (.lf 14441372 14441372) (.lf 14219624 19200106))) (.lf 18254599 24675148)) (.spT (.spC (.spT (.lf 14378146 14378146) (.lf 14171103 19128677)) (.spT (.lf 14315666 14315666) (.lf 14129546 19059414))) (.lf 18156743 24532812))) (.spC (.spT (.spC (.spT (.lf 14253919 14253919) (.lf 14067657 18974672)) (.spT (.lf 14192892 14192892) (.lf 14026322 18919559))) (.lf 18059509 24391202)) (.spT (.spC (.spT (.lf 14132571 14132571) (.lf 13971745 18838444)) (.spT (.lf 14072945 14072945) (.lf 13930611 18769888))) (.lf 17971586 24259316))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14014003 14014003) (.lf 13873877 18699523)) (.spT (.lf 13955731 13955731) (.lf 13833350 18631977))) (.lf 17885543 24122006)) (.spT (.spC (.spT (.lf 13898120 13898120) (.lf 13786101 18570314)) (.spT (.lf 13841157 13841157) (.lf 13739049 18509819))) (.lf 17798381 23999980))) (.spC (.spT (.spC (.spT (.lf 13784831 13784831) (.lf 13705479 18443773)) (.spT (.lf 13729133 13729133) (.lf 13651942 18376851))) (.lf 17720216 23869669)) (.spT (.spC (.spT (.lf 13674052 13674052) (.lf 13605478 18311540)) (.spT (.lf 13619576 13619576) (.lf 13565501 18258237))) (.lf 17642609 23740325)))) (.spC (.spC (.spT (.spC (.spT (.lf 13565698 13565698) (.lf 13521388 18187124)) (.spT (.lf 13512406 13512406) (.lf 13482005 18121486))) (.lf 17557711 23621399)) (.spT (.spC (.spT (.lf 13459691 13459691) (.lf 13442430 18067690)) (.spT (.lf 13407544 13407544) (.lf 13403240 18002373))) (.lf 17472147 23501609))) (.spC (.spT (.spC (.spT (.lf 13355956 13355956) (.lf 13363870 17943446)) (.spT (.lf 13304918 13304918) (.lf 13311820 17878383))) (.lf 17403862 23382153)) (.spT (.spC (.spT (.lf 13254421 13254421) (.lf 13279415 17824065)) (.spT (.lf 13204456 13204456) (.lf 13234048 17772218))) (.lf 17336077 23280475)))))) = true) ∧
    (evalC4Tree fn4_B4_s0_2 ⟨6277101735386680763835789423208594871131819479670208856064, 0, true⟩ ⟨6277101735386680763835789423208749613636730152204571246592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 13155015 13155015) (.lf 13195735 17706795)) (.spT (.lf 13106090 13106090) (.lf 13163488 17655199))) (.lf 17252094 23168361)) (.spT (.spC (.spT (.lf 13057673 13057673) (.lf 13131441 17605942)) (.spT (.lf 13009756 13009756) (.lf 13080046 17541698))) (.lf 17184834 23059064))) (.spC (.spT (.spC (.spT (.lf 12962332 12962332) (.lf 13048119 17492439)) (.spT (.lf 12915392 12915392) (.lf 13010115 17429099))) (.lf 17117836 22950160)) (.spT (.spC (.spT (.lf 12868929 12868929) (.lf 12972012 17375757)) (.spT (.lf 12822937 12822937) (.lf 12934155 17325282))) (.lf 17051100 22850056)))) (.spC (.spC (.spT (.spC (.spT (.lf 12777407 12777407) (.lf 12896689 17278422)) (.spT (.lf 12732334 12732334) (.lf 12865264 17221857))) (.lf 16985137 22751111)) (.spT (.spC (.spT (.lf 12687710 12687710) (.lf 12833888 17175388)) (.spT (.lf 12643529 12643529) (.lf 12796326 17119044))) (.lf 16918918 22651783))) (.spC (.spT (.spC (.spT (.lf 12599783 12599783) (.lf 12758909 17072853)) (.spT (.lf 12556468 12556468) (.lf 12727729 17016728))) (.lf 16852957 22552841)) (.spT (.spC (.spT (.lf 12513575 12513575) (.lf 12690532 16970815)) (.spT (.lf 12471100 12471100) (.lf 12647050 16921121))) (.lf 16787253 22454286))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 12429036 12429036) (.lf 12621703 16871998)) (.spT (.lf 10530267 14066918) (.lf 12596955 16822502))) (.lf 16720759 22370872)) (.spT (.spC (.spT (.lf 10496659 14027542) (.lf 12556751 16774332)) (.spT (.lf 10471007 13991294) (.lf 12526065 16731371))) (.lf 16671868 22273090))) (.spC (.spT (.spC (.spT (.lf 10452340 13950617) (.lf 12503734 16685808)) (.spT (.lf 10421837 13909946) (.lf 12467245 16637156))) (.lf 16606775 22191668)) (.spT (.spC (.spT (.lf 10391295 13866636) (.lf 12430708 16585853)) (.spT (.lf 10365975 13830856) (.lf 12400418 16543448))) (.lf 16541968 22094458)))) (.spC (.spC (.spT (.spC (.spT (.lf 10340721 13791240) (.lf 12370209 16497223)) (.spT (.lf 10219069 13659159) (.lf 12340008 16454942))) (.lf 16493611 22013885)) (.spT (.spC (.spT (.lf 10194176 13619913) (.lf 12309948 16408885)) (.spT (.lf 10169239 13584578) (.lf 12279836 16366728))) (.lf 16445384 21933507))) (.spC (.spT (.spC (.spT (.lf 10151023 13545008) (.lf 12257840 16322175)) (.spT (.lf 10121371 13511346) (.lf 12222033 16280401))) (.lf 16381363 21853472)) (.spT (.spC (.spT (.lf 10096675 13476266) (.lf 12192211 16238564)) (.spT (.lf 10076965 13440006) (.lf 12168410 16196911))) (.lf 16333418 21765572)))))) = true) :=
  ⟨c4_B4_sub_14, c4_B4_sub_15, c4_B4_sub_16⟩
