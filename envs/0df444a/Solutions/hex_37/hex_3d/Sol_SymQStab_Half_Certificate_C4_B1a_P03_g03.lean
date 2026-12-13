-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P03_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:32:21.922471+00:00
-- url     : https://prove2.me/submissions/bc5b55c7-4c05-45b2-8587-afbd738f5b53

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

private theorem c4_B1a_sub_64_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9883453 9883453) (.lf 12664870 12664870)) (.spT (.lf 9870081 9870081) (.lf 12652715 12652715))) (.spC (.lf 16335514 17291260) (.spT (.lf 15435349 15435349) (.lf 16367420 17259355)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9856763 9856763) (.lf 12640613 12640613)) (.spT (.lf 9843499 9843499) (.lf 12628565 12628565))) (.spC (.spT (.lf 15424464 15424464) (.lf 16359443 17251160)) (.spT (.lf 15413632 15413632) (.lf 16351479 17243195)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22395877 22395877) (.lf 24470961 25846018)) (.spT (.lf 22380188 22380188) (.lf 24447110 25822167))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9830290 9830290) (.lf 12616570 12616570)) (.spT (.lf 9817134 9817134) (.lf 12604628 12604628))) (.spC (.spT (.lf 15402851 15402851) (.lf 16336678 17227224)) (.spT (.lf 15392123 15392123) (.lf 16320771 17219271)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9804032 9804032) (.lf 12592739 12592739)) (.spT (.lf 9790983 9790983) (.lf 12580901 12580901))) (.spC (.spT (.lf 15381446 15381446) (.lf 16320521 17210759)) (.spT (.lf 15370820 15370820) (.lf 16312583 17194883)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22364699 22364699) (.lf 24458966 25824253)) (.spT (.lf 22349408 22349408) (.lf 24435150 25800438))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9777987 9777987) (.lf 12569116 12569116)) (.spT (.lf 9765043 9765043) (.lf 12557382 12557382))) (.spC (.spT (.lf 15360245 15360245) (.lf 16301554 17184450)) (.spT (.lf 15349721 15349721) (.lf 16285697 17176522)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9752152 9752152) (.lf 12545700 12545700)) (.spT (.lf 9739312 9739312) (.lf 12534068 12534068))) (.spC (.spT (.lf 15339248 15339248) (.lf 16285727 17168335)) (.spT (.lf 15328824 15328824) (.lf 16269901 17152508)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22334313 22334313) (.lf 24411253 25781729)) (.spT (.lf 22319410 22319410) (.lf 24411253 25781729))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9726524 9726524) (.lf 12522487 12522487)) (.spT (.lf 9713787 9713787) (.lf 12510957 12510957))) (.spC (.spT (.lf 15318450 15318450) (.lf 16261895 17149958)) (.spT (.lf 15308126 15308126) (.lf 16253993 17142056)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9701102 9701102) (.lf 12499476 12499476)) (.spT (.lf 9688466 9688466) (.lf 12488045 12488045))) (.spC (.spT (.lf 15297851 15297851) (.lf 16238166 17126002)) (.spT (.lf 15287624 15287624) (.lf 16230276 17118111)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_64_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22304698 22304698) (.lf 24399264 25759996)) (.spT (.lf 22290174 22290174) (.lf 24399264 25748128))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_64 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9883453 9883453) (.lf 12664870 12664870)) (.spT (.lf 9870081 9870081) (.lf 12652715 12652715))) (.spC (.lf 16335514 17291260) (.spT (.lf 15435349 15435349) (.lf 16367420 17259355)))) (.spT (.spC (.spT (.lf 9856763 9856763) (.lf 12640613 12640613)) (.spT (.lf 9843499 9843499) (.lf 12628565 12628565))) (.spC (.spT (.lf 15424464 15424464) (.lf 16359443 17251160)) (.spT (.lf 15413632 15413632) (.lf 16351479 17243195))))) (.spC (.spT (.lf 22395877 22395877) (.lf 24470961 25846018)) (.spT (.lf 22380188 22380188) (.lf 24447110 25822167)))) (.spT (.spC (.spT (.spC (.spT (.lf 9830290 9830290) (.lf 12616570 12616570)) (.spT (.lf 9817134 9817134) (.lf 12604628 12604628))) (.spC (.spT (.lf 15402851 15402851) (.lf 16336678 17227224)) (.spT (.lf 15392123 15392123) (.lf 16320771 17219271)))) (.spT (.spC (.spT (.lf 9804032 9804032) (.lf 12592739 12592739)) (.spT (.lf 9790983 9790983) (.lf 12580901 12580901))) (.spC (.spT (.lf 15381446 15381446) (.lf 16320521 17210759)) (.spT (.lf 15370820 15370820) (.lf 16312583 17194883))))) (.spC (.spT (.lf 22364699 22364699) (.lf 24458966 25824253)) (.spT (.lf 22349408 22349408) (.lf 24435150 25800438))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9777987 9777987) (.lf 12569116 12569116)) (.spT (.lf 9765043 9765043) (.lf 12557382 12557382))) (.spC (.spT (.lf 15360245 15360245) (.lf 16301554 17184450)) (.spT (.lf 15349721 15349721) (.lf 16285697 17176522)))) (.spT (.spC (.spT (.lf 9752152 9752152) (.lf 12545700 12545700)) (.spT (.lf 9739312 9739312) (.lf 12534068 12534068))) (.spC (.spT (.lf 15339248 15339248) (.lf 16285727 17168335)) (.spT (.lf 15328824 15328824) (.lf 16269901 17152508))))) (.spC (.spT (.lf 22334313 22334313) (.lf 24411253 25781729)) (.spT (.lf 22319410 22319410) (.lf 24411253 25781729)))) (.spT (.spC (.spT (.spC (.spT (.lf 9726524 9726524) (.lf 12522487 12522487)) (.spT (.lf 9713787 9713787) (.lf 12510957 12510957))) (.spC (.spT (.lf 15318450 15318450) (.lf 16261895 17149958)) (.spT (.lf 15308126 15308126) (.lf 16253993 17142056)))) (.spT (.spC (.spT (.lf 9701102 9701102) (.lf 12499476 12499476)) (.spT (.lf 9688466 9688466) (.lf 12488045 12488045))) (.spC (.spT (.lf 15297851 15297851) (.lf 16238166 17126002)) (.spT (.lf 15287624 15287624) (.lf 16230276 17118111))))) (.spC (.spT (.lf 22304698 22304698) (.lf 24399264 25759996)) (.spT (.lf 22290174 22290174) (.lf 24399264 25748128)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) c4_B1a_sub_64_p0 c4_B1a_sub_64_p1) c4_B1a_sub_64_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) c4_B1a_sub_64_p3 c4_B1a_sub_64_p4) c4_B1a_sub_64_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212424748128358624895678021632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212405405315244790828882722816, 0, true⟩) (by decide +kernel) c4_B1a_sub_64_p6 c4_B1a_sub_64_p7) c4_B1a_sub_64_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212444090941472458962473320448, 0, true⟩) (by decide +kernel) c4_B1a_sub_64_p9 c4_B1a_sub_64_p10) c4_B1a_sub_64_p11)))

private theorem c4_B1a_sub_65_p0 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9675882 9675882) (.lf 12476664 12476664)) (.spT (.lf 9663347 9663347) (.lf 12465332 12465332))) (.spC (.spT (.lf 15277447 15277447) (.lf 16225143 17107799)) (.spT (.lf 15267317 15267317) (.lf 16217217 17099873)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p1 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9650862 9650862) (.lf 12454049 12454049)) (.spT (.lf 9638427 9638427) (.lf 12442815 12442815))) (.spC (.spT (.lf 15257236 15257236) (.lf 16201434 17083870)) (.spT (.lf 15247202 15247202) (.lf 16193519 17075956)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p2 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22275836 22275836) (.lf 24375233 25735368)) (.spT (.lf 22261681 22261681) (.lf 24375233 25723524))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p3 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9626041 9626041) (.lf 12431628 12431628)) (.spT (.lf 9613704 9613704) (.lf 12420490 12420490))) (.spC (.spT (.lf 15237216 15237216) (.lf 16185612 17068419)) (.spT (.lf 15227277 15227277) (.lf 16177709 17060516)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p4 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9601415 9601415) (.lf 12409400 12409400)) (.spT (.lf 9589175 9589175) (.lf 12398357 12398357))) (.spC (.spT (.lf 15217384 15217384) (.lf 16169829 17052417)) (.spT (.lf 15207539 15207539) (.lf 16161937 17044525)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p5 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩ ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22247708 22247708) (.lf 24357080 25703966)) (.spT (.lf 22233915 22233915) (.lf 24333293 25692073))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p6 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9576983 9576983) (.lf 12387361 12387361)) (.spT (.lf 9564838 9564838) (.lf 12376412 12376412))) (.spC (.spT (.lf 15197740 15197740) (.lf 16146158 17029116)) (.spT (.lf 15187986 15187986) (.lf 16138278 17021236)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p7 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9552742 9552742) (.lf 12365510 12365510)) (.spT (.lf 9540692 9540692) (.lf 12354655 12354655))) (.spC (.spT (.lf 15178279 15178279) (.lf 16130367 17013034)) (.spT (.lf 15168617 15168617) (.lf 16122502 17005169)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p8 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩ ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22220298 22220298) (.lf 24333293 25686549)) (.spT (.lf 22206857 22206857) (.lf 24333293 25686549))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p9 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9528689 9528689) (.lf 12343845 12343845)) (.spT (.lf 9516733 9516733) (.lf 12333081 12333081))) (.spC (.spT (.lf 15159000 15159000) (.lf 16114638 17001582)) (.spT (.lf 15149429 15149429) (.lf 16098924 16985868)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p10 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9504824 9504824) (.lf 12322363 12322363)) (.spT (.lf 9492961 9492961) (.lf 12311690 12311690))) (.spC (.spT (.lf 15139902 15139902) (.lf 16096016 16982654)) (.spT (.lf 15130419 15130419) (.lf 16088149 16974787)))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_65_p11 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22193588 22193588) (.lf 24321389 25683378)) (.spT (.lf 22180491 22180491) (.lf 24297684 25659673))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_65 :
    evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9675882 9675882) (.lf 12476664 12476664)) (.spT (.lf 9663347 9663347) (.lf 12465332 12465332))) (.spC (.spT (.lf 15277447 15277447) (.lf 16225143 17107799)) (.spT (.lf 15267317 15267317) (.lf 16217217 17099873)))) (.spT (.spC (.spT (.lf 9650862 9650862) (.lf 12454049 12454049)) (.spT (.lf 9638427 9638427) (.lf 12442815 12442815))) (.spC (.spT (.lf 15257236 15257236) (.lf 16201434 17083870)) (.spT (.lf 15247202 15247202) (.lf 16193519 17075956))))) (.spC (.spT (.lf 22275836 22275836) (.lf 24375233 25735368)) (.spT (.lf 22261681 22261681) (.lf 24375233 25723524)))) (.spT (.spC (.spT (.spC (.spT (.lf 9626041 9626041) (.lf 12431628 12431628)) (.spT (.lf 9613704 9613704) (.lf 12420490 12420490))) (.spC (.spT (.lf 15237216 15237216) (.lf 16185612 17068419)) (.spT (.lf 15227277 15227277) (.lf 16177709 17060516)))) (.spT (.spC (.spT (.lf 9601415 9601415) (.lf 12409400 12409400)) (.spT (.lf 9589175 9589175) (.lf 12398357 12398357))) (.spC (.spT (.lf 15217384 15217384) (.lf 16169829 17052417)) (.spT (.lf 15207539 15207539) (.lf 16161937 17044525))))) (.spC (.spT (.lf 22247708 22247708) (.lf 24357080 25703966)) (.spT (.lf 22233915 22233915) (.lf 24333293 25692073))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9576983 9576983) (.lf 12387361 12387361)) (.spT (.lf 9564838 9564838) (.lf 12376412 12376412))) (.spC (.spT (.lf 15197740 15197740) (.lf 16146158 17029116)) (.spT (.lf 15187986 15187986) (.lf 16138278 17021236)))) (.spT (.spC (.spT (.lf 9552742 9552742) (.lf 12365510 12365510)) (.spT (.lf 9540692 9540692) (.lf 12354655 12354655))) (.spC (.spT (.lf 15178279 15178279) (.lf 16130367 17013034)) (.spT (.lf 15168617 15168617) (.lf 16122502 17005169))))) (.spC (.spT (.lf 22220298 22220298) (.lf 24333293 25686549)) (.spT (.lf 22206857 22206857) (.lf 24333293 25686549)))) (.spT (.spC (.spT (.spC (.spT (.lf 9528689 9528689) (.lf 12343845 12343845)) (.spT (.lf 9516733 9516733) (.lf 12333081 12333081))) (.spC (.spT (.lf 15159000 15159000) (.lf 16114638 17001582)) (.spT (.lf 15149429 15149429) (.lf 16098924 16985868)))) (.spT (.spC (.spT (.lf 9504824 9504824) (.lf 12322363 12322363)) (.spT (.lf 9492961 9492961) (.lf 12311690 12311690))) (.spC (.spT (.lf 15139902 15139902) (.lf 16096016 16982654)) (.spT (.lf 15130419 15130419) (.lf 16088149 16974787))))) (.spC (.spT (.lf 22193588 22193588) (.lf 24321389 25683378)) (.spT (.lf 22180491 22180491) (.lf 24297684 25659673)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212540805007041629296449814528, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212502119380813961162859216896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212482776567700127096063918080, 0, true⟩) (by decide +kernel) c4_B1a_sub_65_p0 c4_B1a_sub_65_p1) c4_B1a_sub_65_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212521462193927795229654515712, 0, true⟩) (by decide +kernel) c4_B1a_sub_65_p3 c4_B1a_sub_65_p4) c4_B1a_sub_65_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212579490633269297430040412160, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212560147820155463363245113344, 0, true⟩) (by decide +kernel) c4_B1a_sub_65_p6 c4_B1a_sub_65_p7) c4_B1a_sub_65_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212598833446383131496835710976, 0, true⟩) (by decide +kernel) c4_B1a_sub_65_p9 c4_B1a_sub_65_p10) c4_B1a_sub_65_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9883453 9883453) (.lf 12664870 12664870)) (.spT (.lf 9870081 9870081) (.lf 12652715 12652715))) (.spC (.lf 16335514 17291260) (.spT (.lf 15435349 15435349) (.lf 16367420 17259355)))) (.spT (.spC (.spT (.lf 9856763 9856763) (.lf 12640613 12640613)) (.spT (.lf 9843499 9843499) (.lf 12628565 12628565))) (.spC (.spT (.lf 15424464 15424464) (.lf 16359443 17251160)) (.spT (.lf 15413632 15413632) (.lf 16351479 17243195))))) (.spC (.spT (.lf 22395877 22395877) (.lf 24470961 25846018)) (.spT (.lf 22380188 22380188) (.lf 24447110 25822167)))) (.spT (.spC (.spT (.spC (.spT (.lf 9830290 9830290) (.lf 12616570 12616570)) (.spT (.lf 9817134 9817134) (.lf 12604628 12604628))) (.spC (.spT (.lf 15402851 15402851) (.lf 16336678 17227224)) (.spT (.lf 15392123 15392123) (.lf 16320771 17219271)))) (.spT (.spC (.spT (.lf 9804032 9804032) (.lf 12592739 12592739)) (.spT (.lf 9790983 9790983) (.lf 12580901 12580901))) (.spC (.spT (.lf 15381446 15381446) (.lf 16320521 17210759)) (.spT (.lf 15370820 15370820) (.lf 16312583 17194883))))) (.spC (.spT (.lf 22364699 22364699) (.lf 24458966 25824253)) (.spT (.lf 22349408 22349408) (.lf 24435150 25800438))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9777987 9777987) (.lf 12569116 12569116)) (.spT (.lf 9765043 9765043) (.lf 12557382 12557382))) (.spC (.spT (.lf 15360245 15360245) (.lf 16301554 17184450)) (.spT (.lf 15349721 15349721) (.lf 16285697 17176522)))) (.spT (.spC (.spT (.lf 9752152 9752152) (.lf 12545700 12545700)) (.spT (.lf 9739312 9739312) (.lf 12534068 12534068))) (.spC (.spT (.lf 15339248 15339248) (.lf 16285727 17168335)) (.spT (.lf 15328824 15328824) (.lf 16269901 17152508))))) (.spC (.spT (.lf 22334313 22334313) (.lf 24411253 25781729)) (.spT (.lf 22319410 22319410) (.lf 24411253 25781729)))) (.spT (.spC (.spT (.spC (.spT (.lf 9726524 9726524) (.lf 12522487 12522487)) (.spT (.lf 9713787 9713787) (.lf 12510957 12510957))) (.spC (.spT (.lf 15318450 15318450) (.lf 16261895 17149958)) (.spT (.lf 15308126 15308126) (.lf 16253993 17142056)))) (.spT (.spC (.spT (.lf 9701102 9701102) (.lf 12499476 12499476)) (.spT (.lf 9688466 9688466) (.lf 12488045 12488045))) (.spC (.spT (.lf 15297851 15297851) (.lf 16238166 17126002)) (.spT (.lf 15287624 15287624) (.lf 16230276 17118111))))) (.spC (.spT (.lf 22304698 22304698) (.lf 24399264 25759996)) (.spT (.lf 22290174 22290174) (.lf 24399264 25748128)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_4 ⟨6277101735386680763835789423212463433754586293029268619264, 0, true⟩ ⟨6277101735386680763835789423212618176259496965563631009792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9675882 9675882) (.lf 12476664 12476664)) (.spT (.lf 9663347 9663347) (.lf 12465332 12465332))) (.spC (.spT (.lf 15277447 15277447) (.lf 16225143 17107799)) (.spT (.lf 15267317 15267317) (.lf 16217217 17099873)))) (.spT (.spC (.spT (.lf 9650862 9650862) (.lf 12454049 12454049)) (.spT (.lf 9638427 9638427) (.lf 12442815 12442815))) (.spC (.spT (.lf 15257236 15257236) (.lf 16201434 17083870)) (.spT (.lf 15247202 15247202) (.lf 16193519 17075956))))) (.spC (.spT (.lf 22275836 22275836) (.lf 24375233 25735368)) (.spT (.lf 22261681 22261681) (.lf 24375233 25723524)))) (.spT (.spC (.spT (.spC (.spT (.lf 9626041 9626041) (.lf 12431628 12431628)) (.spT (.lf 9613704 9613704) (.lf 12420490 12420490))) (.spC (.spT (.lf 15237216 15237216) (.lf 16185612 17068419)) (.spT (.lf 15227277 15227277) (.lf 16177709 17060516)))) (.spT (.spC (.spT (.lf 9601415 9601415) (.lf 12409400 12409400)) (.spT (.lf 9589175 9589175) (.lf 12398357 12398357))) (.spC (.spT (.lf 15217384 15217384) (.lf 16169829 17052417)) (.spT (.lf 15207539 15207539) (.lf 16161937 17044525))))) (.spC (.spT (.lf 22247708 22247708) (.lf 24357080 25703966)) (.spT (.lf 22233915 22233915) (.lf 24333293 25692073))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9576983 9576983) (.lf 12387361 12387361)) (.spT (.lf 9564838 9564838) (.lf 12376412 12376412))) (.spC (.spT (.lf 15197740 15197740) (.lf 16146158 17029116)) (.spT (.lf 15187986 15187986) (.lf 16138278 17021236)))) (.spT (.spC (.spT (.lf 9552742 9552742) (.lf 12365510 12365510)) (.spT (.lf 9540692 9540692) (.lf 12354655 12354655))) (.spC (.spT (.lf 15178279 15178279) (.lf 16130367 17013034)) (.spT (.lf 15168617 15168617) (.lf 16122502 17005169))))) (.spC (.spT (.lf 22220298 22220298) (.lf 24333293 25686549)) (.spT (.lf 22206857 22206857) (.lf 24333293 25686549)))) (.spT (.spC (.spT (.spC (.spT (.lf 9528689 9528689) (.lf 12343845 12343845)) (.spT (.lf 9516733 9516733) (.lf 12333081 12333081))) (.spC (.spT (.lf 15159000 15159000) (.lf 16114638 17001582)) (.spT (.lf 15149429 15149429) (.lf 16098924 16985868)))) (.spT (.spC (.spT (.lf 9504824 9504824) (.lf 12322363 12322363)) (.spT (.lf 9492961 9492961) (.lf 12311690 12311690))) (.spC (.spT (.lf 15139902 15139902) (.lf 16096016 16982654)) (.spT (.lf 15130419 15130419) (.lf 16088149 16974787))))) (.spC (.spT (.lf 22193588 22193588) (.lf 24321389 25683378)) (.spT (.lf 22180491 22180491) (.lf 24297684 25659673)))))) = true) :=
  ⟨c4_B1a_sub_64, c4_B1a_sub_65⟩
