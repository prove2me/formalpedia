-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P02_g03
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:50:03.389101+00:00
-- url     : https://prove2.me/submissions/9f6cea8a-8190-4743-88ed-43399a82cdeb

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

private theorem c4_B0a_sub_48_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9750486 9750486) (.lf 12129755 12129755)) (.spT (.lf 9734706 9734706) (.lf 12114790 12114790))) (.spC (.spT (.lf 14509024 14509024) (.lf 15660341 15729582)) (.spT (.lf 14494873 14494873) (.lf 15652691 15721932)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9718995 9718995) (.lf 12099892 12099892)) (.spT (.lf 9703352 9703352) (.lf 12085062 12085062))) (.spC (.spT (.lf 14480790 14480790) (.lf 15637420 15707803)) (.spT (.lf 14466773 14466773) (.lf 15622149 15692532)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20451132 20451132) (.lf 22780383 22890195)) (.spT (.lf 20427034 20427034) (.lf 22758180 22867992))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9687777 9687777) (.lf 12070300 12070300)) (.spT (.lf 9672269 9672269) (.lf 12055604 12055604))) (.spC (.spT (.lf 14452823 14452823) (.lf 15614536 15680330)) (.spT (.lf 14438938 14438938) (.lf 15599295 15665089)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9656829 9656829) (.lf 12040974 12040974)) (.spT (.lf 9641455 9641455) (.lf 12026410 12026410))) (.spC (.spT (.lf 14425119 14425119) (.lf 15583987 15648611)) (.spT (.lf 14411365 14411365) (.lf 15568790 15633415)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20403194 20403194) (.lf 22735879 22845615)) (.spT (.lf 20379608 20379608) (.lf 22713741 22823477))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9626147 9626147) (.lf 12011911 12011911)) (.spT (.lf 9610905 9610905) (.lf 11997478 11997478))) (.spC (.spT (.lf 14397675 14397675) (.lf 15557895 15623117)) (.spT (.lf 14384050 14384050) (.lf 15542724 15607946)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9595729 9595729) (.lf 11983108 11983108)) (.spT (.lf 9580617 9580617) (.lf 11968803 11968803))) (.spC (.spT (.lf 14370488 14370488) (.lf 15527538 15596200)) (.spT (.lf 14356990 14356990) (.lf 15519967 15588629)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20356275 20356275) (.lf 22684197 22793720)) (.spT (.lf 20333189 20333189) (.lf 22662055 22771578))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9565570 9565570) (.lf 11954562 11954562)) (.spT (.lf 9550587 9550587) (.lf 11940384 11940384))) (.spC (.spT (.lf 14343554 14343554) (.lf 15501346 15570724)) (.spT (.lf 14330181 14330181) (.lf 15486238 15563170)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9535667 9535667) (.lf 11926269 11926269)) (.spT (.lf 9520811 9520811) (.lf 11912216 11912216))) (.spC (.spT (.lf 14316871 14316871) (.lf 15476971 15540456)) (.spT (.lf 14303622 14303622) (.lf 15469407 15532891)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_48_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20310347 20310347) (.lf 22639940 22751710)) (.spT (.lf 20287747 20287747) (.lf 25069755 25069755))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_48 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9750486 9750486) (.lf 12129755 12129755)) (.spT (.lf 9734706 9734706) (.lf 12114790 12114790))) (.spC (.spT (.lf 14509024 14509024) (.lf 15660341 15729582)) (.spT (.lf 14494873 14494873) (.lf 15652691 15721932)))) (.spT (.spC (.spT (.lf 9718995 9718995) (.lf 12099892 12099892)) (.spT (.lf 9703352 9703352) (.lf 12085062 12085062))) (.spC (.spT (.lf 14480790 14480790) (.lf 15637420 15707803)) (.spT (.lf 14466773 14466773) (.lf 15622149 15692532))))) (.spC (.spT (.lf 20451132 20451132) (.lf 22780383 22890195)) (.spT (.lf 20427034 20427034) (.lf 22758180 22867992)))) (.spT (.spC (.spT (.spC (.spT (.lf 9687777 9687777) (.lf 12070300 12070300)) (.spT (.lf 9672269 9672269) (.lf 12055604 12055604))) (.spC (.spT (.lf 14452823 14452823) (.lf 15614536 15680330)) (.spT (.lf 14438938 14438938) (.lf 15599295 15665089)))) (.spT (.spC (.spT (.lf 9656829 9656829) (.lf 12040974 12040974)) (.spT (.lf 9641455 9641455) (.lf 12026410 12026410))) (.spC (.spT (.lf 14425119 14425119) (.lf 15583987 15648611)) (.spT (.lf 14411365 14411365) (.lf 15568790 15633415))))) (.spC (.spT (.lf 20403194 20403194) (.lf 22735879 22845615)) (.spT (.lf 20379608 20379608) (.lf 22713741 22823477))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9626147 9626147) (.lf 12011911 12011911)) (.spT (.lf 9610905 9610905) (.lf 11997478 11997478))) (.spC (.spT (.lf 14397675 14397675) (.lf 15557895 15623117)) (.spT (.lf 14384050 14384050) (.lf 15542724 15607946)))) (.spT (.spC (.spT (.lf 9595729 9595729) (.lf 11983108 11983108)) (.spT (.lf 9580617 9580617) (.lf 11968803 11968803))) (.spC (.spT (.lf 14370488 14370488) (.lf 15527538 15596200)) (.spT (.lf 14356990 14356990) (.lf 15519967 15588629))))) (.spC (.spT (.lf 20356275 20356275) (.lf 22684197 22793720)) (.spT (.lf 20333189 20333189) (.lf 22662055 22771578)))) (.spT (.spC (.spT (.spC (.spT (.lf 9565570 9565570) (.lf 11954562 11954562)) (.spT (.lf 9550587 9550587) (.lf 11940384 11940384))) (.spC (.spT (.lf 14343554 14343554) (.lf 15501346 15570724)) (.spT (.lf 14330181 14330181) (.lf 15486238 15563170)))) (.spT (.spC (.spT (.lf 9535667 9535667) (.lf 11926269 11926269)) (.spT (.lf 9520811 9520811) (.lf 11912216 11912216))) (.spC (.spT (.lf 14316871 14316871) (.lf 15476971 15540456)) (.spT (.lf 14303622 14303622) (.lf 15469407 15532891))))) (.spC (.spT (.lf 20310347 20310347) (.lf 22639940 22751710)) (.spT (.lf 20287747 20287747) (.lf 25069755 25069755)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B0a_sub_48_p0 c4_B0a_sub_48_p1) c4_B0a_sub_48_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B0a_sub_48_p3 c4_B0a_sub_48_p4) c4_B0a_sub_48_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B0a_sub_48_p6 c4_B0a_sub_48_p7) c4_B0a_sub_48_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B0a_sub_48_p9 c4_B0a_sub_48_p10) c4_B0a_sub_48_p11)))

private theorem c4_B0a_sub_49_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9506018 9506018) (.lf 11898226 11898226)) (.spT (.lf 9491287 9491287) (.lf 11884297 11884297))) (.spC (.spT (.lf 14290434 14290434) (.lf 15450801 15520771)) (.spT (.lf 14277307 14277307) (.lf 15443257 15505682)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9476618 9476618) (.lf 11870429 11870429)) (.spT (.lf 9462011 9462011) (.lf 11856623 11856623))) (.spC (.spT (.lf 14264241 14264241) (.lf 15428234 15491837)) (.spT (.lf 14251235 14251235) (.lf 15413168 15476771)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20265386 20265386) (.lf 25050604 25050604)) (.spT (.lf 20243260 20243260) (.lf 25031683 25031683))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9447465 9447465) (.lf 11842877 11842877)) (.spT (.lf 9432980 9432980) (.lf 11829191 11829191))) (.spC (.spT (.lf 14238288 14238288) (.lf 15405634 15472118)) (.spT (.lf 14225401 14225401) (.lf 15390605 15457088)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9418555 9418555) (.lf 11815564 11815564)) (.spT (.lf 9404191 9404191) (.lf 11801997 11801997))) (.spC (.spT (.lf 14212573 14212573) (.lf 15375589 15442052)) (.spT (.lf 14199804 14199804) (.lf 15368089 15434552)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20221365 20221365) (.lf 25012988 25012988)) (.spT (.lf 20199701 20199701) (.lf 24994516 24994516))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9389886 9389886) (.lf 11788490 11788490)) (.spT (.lf 9375641 9375641) (.lf 11775040 11775040))) (.spC (.spT (.lf 14187093 14187093) (.lf 15353063 15419603)) (.spT (.lf 14174439 14174439) (.lf 15338091 15404631)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9361455 9361455) (.lf 11761649 11761649)) (.spT (.lf 9347327 9347327) (.lf 11748316 11748316))) (.spC (.spT (.lf 14161844 14161844) (.lf 15325912 15392407)) (.spT (.lf 14149305 14149305) (.lf 15318428 15384924)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20178262 20178262) (.lf 24976264 24976264)) (.spT (.lf 20157046 20157046) (.lf 24958230 24958230))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9333258 9333258) (.lf 11735041 11735041)) (.spT (.lf 9319247 9319247) (.lf 11721822 11721822))) (.spC (.spT (.lf 14136823 14136823) (.lf 15303556 15372517)) (.spT (.lf 14124398 14124398) (.lf 15288619 15357579)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9305293 9305293) (.lf 11708661 11708661)) (.spT (.lf 9291397 9291397) (.lf 11695556 11695556))) (.spC (.spT (.lf 14112029 14112029) (.lf 15278904 15347840)) (.spT (.lf 14099715 14099715) (.lf 15263983 15332919)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_49_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20136052 20136052) (.lf 24940410 24940410)) (.spT (.lf 20115274 20115274) (.lf 24922802 24922802))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_49 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9506018 9506018) (.lf 11898226 11898226)) (.spT (.lf 9491287 9491287) (.lf 11884297 11884297))) (.spC (.spT (.lf 14290434 14290434) (.lf 15450801 15520771)) (.spT (.lf 14277307 14277307) (.lf 15443257 15505682)))) (.spT (.spC (.spT (.lf 9476618 9476618) (.lf 11870429 11870429)) (.spT (.lf 9462011 9462011) (.lf 11856623 11856623))) (.spC (.spT (.lf 14264241 14264241) (.lf 15428234 15491837)) (.spT (.lf 14251235 14251235) (.lf 15413168 15476771))))) (.spC (.spT (.lf 20265386 20265386) (.lf 25050604 25050604)) (.spT (.lf 20243260 20243260) (.lf 25031683 25031683)))) (.spT (.spC (.spT (.spC (.spT (.lf 9447465 9447465) (.lf 11842877 11842877)) (.spT (.lf 9432980 9432980) (.lf 11829191 11829191))) (.spC (.spT (.lf 14238288 14238288) (.lf 15405634 15472118)) (.spT (.lf 14225401 14225401) (.lf 15390605 15457088)))) (.spT (.spC (.spT (.lf 9418555 9418555) (.lf 11815564 11815564)) (.spT (.lf 9404191 9404191) (.lf 11801997 11801997))) (.spC (.spT (.lf 14212573 14212573) (.lf 15375589 15442052)) (.spT (.lf 14199804 14199804) (.lf 15368089 15434552))))) (.spC (.spT (.lf 20221365 20221365) (.lf 25012988 25012988)) (.spT (.lf 20199701 20199701) (.lf 24994516 24994516))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9389886 9389886) (.lf 11788490 11788490)) (.spT (.lf 9375641 9375641) (.lf 11775040 11775040))) (.spC (.spT (.lf 14187093 14187093) (.lf 15353063 15419603)) (.spT (.lf 14174439 14174439) (.lf 15338091 15404631)))) (.spT (.spC (.spT (.lf 9361455 9361455) (.lf 11761649 11761649)) (.spT (.lf 9347327 9347327) (.lf 11748316 11748316))) (.spC (.spT (.lf 14161844 14161844) (.lf 15325912 15392407)) (.spT (.lf 14149305 14149305) (.lf 15318428 15384924))))) (.spC (.spT (.lf 20178262 20178262) (.lf 24976264 24976264)) (.spT (.lf 20157046 20157046) (.lf 24958230 24958230)))) (.spT (.spC (.spT (.spC (.spT (.lf 9333258 9333258) (.lf 11735041 11735041)) (.spT (.lf 9319247 9319247) (.lf 11721822 11721822))) (.spC (.spT (.lf 14136823 14136823) (.lf 15303556 15372517)) (.spT (.lf 14124398 14124398) (.lf 15288619 15357579)))) (.spT (.spC (.spT (.lf 9305293 9305293) (.lf 11708661 11708661)) (.spT (.lf 9291397 9291397) (.lf 11695556 11695556))) (.spC (.spT (.lf 14112029 14112029) (.lf 15278904 15347840)) (.spT (.lf 14099715 14099715) (.lf 15263983 15332919))))) (.spC (.spT (.lf 20136052 20136052) (.lf 24940410 24940410)) (.spT (.lf 20115274 20115274) (.lf 24922802 24922802)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B0a_sub_49_p0 c4_B0a_sub_49_p1) c4_B0a_sub_49_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B0a_sub_49_p3 c4_B0a_sub_49_p4) c4_B0a_sub_49_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B0a_sub_49_p6 c4_B0a_sub_49_p7) c4_B0a_sub_49_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B0a_sub_49_p9 c4_B0a_sub_49_p10) c4_B0a_sub_49_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9750486 9750486) (.lf 12129755 12129755)) (.spT (.lf 9734706 9734706) (.lf 12114790 12114790))) (.spC (.spT (.lf 14509024 14509024) (.lf 15660341 15729582)) (.spT (.lf 14494873 14494873) (.lf 15652691 15721932)))) (.spT (.spC (.spT (.lf 9718995 9718995) (.lf 12099892 12099892)) (.spT (.lf 9703352 9703352) (.lf 12085062 12085062))) (.spC (.spT (.lf 14480790 14480790) (.lf 15637420 15707803)) (.spT (.lf 14466773 14466773) (.lf 15622149 15692532))))) (.spC (.spT (.lf 20451132 20451132) (.lf 22780383 22890195)) (.spT (.lf 20427034 20427034) (.lf 22758180 22867992)))) (.spT (.spC (.spT (.spC (.spT (.lf 9687777 9687777) (.lf 12070300 12070300)) (.spT (.lf 9672269 9672269) (.lf 12055604 12055604))) (.spC (.spT (.lf 14452823 14452823) (.lf 15614536 15680330)) (.spT (.lf 14438938 14438938) (.lf 15599295 15665089)))) (.spT (.spC (.spT (.lf 9656829 9656829) (.lf 12040974 12040974)) (.spT (.lf 9641455 9641455) (.lf 12026410 12026410))) (.spC (.spT (.lf 14425119 14425119) (.lf 15583987 15648611)) (.spT (.lf 14411365 14411365) (.lf 15568790 15633415))))) (.spC (.spT (.lf 20403194 20403194) (.lf 22735879 22845615)) (.spT (.lf 20379608 20379608) (.lf 22713741 22823477))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9626147 9626147) (.lf 12011911 12011911)) (.spT (.lf 9610905 9610905) (.lf 11997478 11997478))) (.spC (.spT (.lf 14397675 14397675) (.lf 15557895 15623117)) (.spT (.lf 14384050 14384050) (.lf 15542724 15607946)))) (.spT (.spC (.spT (.lf 9595729 9595729) (.lf 11983108 11983108)) (.spT (.lf 9580617 9580617) (.lf 11968803 11968803))) (.spC (.spT (.lf 14370488 14370488) (.lf 15527538 15596200)) (.spT (.lf 14356990 14356990) (.lf 15519967 15588629))))) (.spC (.spT (.lf 20356275 20356275) (.lf 22684197 22793720)) (.spT (.lf 20333189 20333189) (.lf 22662055 22771578)))) (.spT (.spC (.spT (.spC (.spT (.lf 9565570 9565570) (.lf 11954562 11954562)) (.spT (.lf 9550587 9550587) (.lf 11940384 11940384))) (.spC (.spT (.lf 14343554 14343554) (.lf 15501346 15570724)) (.spT (.lf 14330181 14330181) (.lf 15486238 15563170)))) (.spT (.spC (.spT (.lf 9535667 9535667) (.lf 11926269 11926269)) (.spT (.lf 9520811 9520811) (.lf 11912216 11912216))) (.spC (.spT (.lf 14316871 14316871) (.lf 15476971 15540456)) (.spT (.lf 14303622 14303622) (.lf 15469407 15532891))))) (.spC (.spT (.lf 20310347 20310347) (.lf 22639940 22751710)) (.spT (.lf 20287747 20287747) (.lf 25069755 25069755)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9506018 9506018) (.lf 11898226 11898226)) (.spT (.lf 9491287 9491287) (.lf 11884297 11884297))) (.spC (.spT (.lf 14290434 14290434) (.lf 15450801 15520771)) (.spT (.lf 14277307 14277307) (.lf 15443257 15505682)))) (.spT (.spC (.spT (.lf 9476618 9476618) (.lf 11870429 11870429)) (.spT (.lf 9462011 9462011) (.lf 11856623 11856623))) (.spC (.spT (.lf 14264241 14264241) (.lf 15428234 15491837)) (.spT (.lf 14251235 14251235) (.lf 15413168 15476771))))) (.spC (.spT (.lf 20265386 20265386) (.lf 25050604 25050604)) (.spT (.lf 20243260 20243260) (.lf 25031683 25031683)))) (.spT (.spC (.spT (.spC (.spT (.lf 9447465 9447465) (.lf 11842877 11842877)) (.spT (.lf 9432980 9432980) (.lf 11829191 11829191))) (.spC (.spT (.lf 14238288 14238288) (.lf 15405634 15472118)) (.spT (.lf 14225401 14225401) (.lf 15390605 15457088)))) (.spT (.spC (.spT (.lf 9418555 9418555) (.lf 11815564 11815564)) (.spT (.lf 9404191 9404191) (.lf 11801997 11801997))) (.spC (.spT (.lf 14212573 14212573) (.lf 15375589 15442052)) (.spT (.lf 14199804 14199804) (.lf 15368089 15434552))))) (.spC (.spT (.lf 20221365 20221365) (.lf 25012988 25012988)) (.spT (.lf 20199701 20199701) (.lf 24994516 24994516))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9389886 9389886) (.lf 11788490 11788490)) (.spT (.lf 9375641 9375641) (.lf 11775040 11775040))) (.spC (.spT (.lf 14187093 14187093) (.lf 15353063 15419603)) (.spT (.lf 14174439 14174439) (.lf 15338091 15404631)))) (.spT (.spC (.spT (.lf 9361455 9361455) (.lf 11761649 11761649)) (.spT (.lf 9347327 9347327) (.lf 11748316 11748316))) (.spC (.spT (.lf 14161844 14161844) (.lf 15325912 15392407)) (.spT (.lf 14149305 14149305) (.lf 15318428 15384924))))) (.spC (.spT (.lf 20178262 20178262) (.lf 24976264 24976264)) (.spT (.lf 20157046 20157046) (.lf 24958230 24958230)))) (.spT (.spC (.spT (.spC (.spT (.lf 9333258 9333258) (.lf 11735041 11735041)) (.spT (.lf 9319247 9319247) (.lf 11721822 11721822))) (.spC (.spT (.lf 14136823 14136823) (.lf 15303556 15372517)) (.spT (.lf 14124398 14124398) (.lf 15288619 15357579)))) (.spT (.spC (.spT (.lf 9305293 9305293) (.lf 11708661 11708661)) (.spT (.lf 9291397 9291397) (.lf 11695556 11695556))) (.spC (.spT (.lf 14112029 14112029) (.lf 15278904 15347840)) (.spT (.lf 14099715 14099715) (.lf 15263983 15332919))))) (.spC (.spT (.lf 20136052 20136052) (.lf 24940410 24940410)) (.spT (.lf 20115274 20115274) (.lf 24922802 24922802)))))) = true) :=
  ⟨c4_B0a_sub_48, c4_B0a_sub_49⟩
