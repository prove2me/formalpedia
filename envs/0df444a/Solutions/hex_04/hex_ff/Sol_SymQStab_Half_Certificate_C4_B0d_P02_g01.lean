-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P02_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:42:36.203861+00:00
-- url     : https://prove2.me/submissions/e5ef562e-c85d-4a4b-afd5-d1cc3319e9cb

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

private theorem c4_B0d_sub_44_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9651235 9651235) (.lf 10614413 11108960)) (.spT (.lf 9636279 9636279) (.lf 10598888 11093434))) (.lf 15716647 15716647)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9621386 9621386) (.lf 10588497 11083791)) (.spT (.lf 9606555 9606555) (.lf 10573001 11068296))) (.lf 15690929 15690929)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20574966 20574966) (.lf 22442926 23556778)) (.spT (.lf 20552502 20552502) (.lf 22420988 23534839))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9591787 9591787) (.lf 10557949 11048908)) (.spT (.lf 9577081 9577081) (.lf 10542491 11038603))) (.lf 15665452 15665452)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9562436 9562436) (.lf 10532225 11022894)) (.spT (.lf 9547852 9547852) (.lf 10521940 11007466))) (.lf 15640215 15640215)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20530273 20530273) (.lf 22399135 23509482)) (.spT (.lf 20508277 20508277) (.lf 22377240 23476638))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9533329 9533329) (.lf 10501387 10993373)) (.spT (.lf 9518866 9518866) (.lf 10485996 10977983))) (.lf 15615213 15615213)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9504463 9504463) (.lf 10476256 10962169)) (.spT (.lf 9490120 9490120) (.lf 10460925 10946837))) (.lf 15590444 15590444)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20486511 20486511) (.lf 22366303 23464991)) (.spT (.lf 20464972 20464972) (.lf 22344471 23443159))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9475836 9475836) (.lf 10450732 10936097)) (.spT (.lf 9461610 9461610) (.lf 10435438 10920803))) (.lf 15565905 15565905)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9447444 9447444) (.lf 10425312 10908549)) (.spT (.lf 9433335 9433335) (.lf 10410048 10893285))) (.lf 15541593 15541593)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_44_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20443656 20443656) (.lf 22333555 23431749)) (.spT (.lf 20422561 20422561) (.lf 22311767 23409961))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_44 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9651235 9651235) (.lf 10614413 11108960)) (.spT (.lf 9636279 9636279) (.lf 10598888 11093434))) (.lf 15716647 15716647)) (.spT (.spC (.spT (.lf 9621386 9621386) (.lf 10588497 11083791)) (.spT (.lf 9606555 9606555) (.lf 10573001 11068296))) (.lf 15690929 15690929))) (.spC (.spT (.lf 20574966 20574966) (.lf 22442926 23556778)) (.spT (.lf 20552502 20552502) (.lf 22420988 23534839)))) (.spT (.spC (.spT (.spC (.spT (.lf 9591787 9591787) (.lf 10557949 11048908)) (.spT (.lf 9577081 9577081) (.lf 10542491 11038603))) (.lf 15665452 15665452)) (.spT (.spC (.spT (.lf 9562436 9562436) (.lf 10532225 11022894)) (.spT (.lf 9547852 9547852) (.lf 10521940 11007466))) (.lf 15640215 15640215))) (.spC (.spT (.lf 20530273 20530273) (.lf 22399135 23509482)) (.spT (.lf 20508277 20508277) (.lf 22377240 23476638))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9533329 9533329) (.lf 10501387 10993373)) (.spT (.lf 9518866 9518866) (.lf 10485996 10977983))) (.lf 15615213 15615213)) (.spT (.spC (.spT (.lf 9504463 9504463) (.lf 10476256 10962169)) (.spT (.lf 9490120 9490120) (.lf 10460925 10946837))) (.lf 15590444 15590444))) (.spC (.spT (.lf 20486511 20486511) (.lf 22366303 23464991)) (.spT (.lf 20464972 20464972) (.lf 22344471 23443159)))) (.spT (.spC (.spT (.spC (.spT (.lf 9475836 9475836) (.lf 10450732 10936097)) (.spT (.lf 9461610 9461610) (.lf 10435438 10920803))) (.lf 15565905 15565905)) (.spT (.spC (.spT (.lf 9447444 9447444) (.lf 10425312 10908549)) (.spT (.lf 9433335 9433335) (.lf 10410048 10893285))) (.lf 15541593 15541593))) (.spC (.spT (.lf 20443656 20443656) (.lf 22333555 23431749)) (.spT (.lf 20422561 20422561) (.lf 22311767 23409961)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B0d_sub_44_p0 c4_B0d_sub_44_p1) c4_B0d_sub_44_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B0d_sub_44_p3 c4_B0d_sub_44_p4) c4_B0d_sub_44_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B0d_sub_44_p6 c4_B0d_sub_44_p7) c4_B0d_sub_44_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B0d_sub_44_p9 c4_B0d_sub_44_p10) c4_B0d_sub_44_p11)))

private theorem c4_B0d_sub_45_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9419284 9419284) (.lf 10394694 10876583)) (.spT (.lf 9405290 9405290) (.lf 10384553 10866441))) (.lf 15517505 15517505)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9391353 9391353) (.lf 10369415 10851639)) (.spT (.lf 9377473 9377473) (.lf 10354247 10836472))) (.lf 15493638 15493638)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20401685 20401685) (.lf 22292131 23390008)) (.spT (.lf 20381024 20381024) (.lf 22270340 23368217))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9363649 9363649) (.lf 10344126 10825006)) (.spT (.lf 9349881 9349881) (.lf 10334024 10814904))) (.lf 15469990 15469990)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9336169 9336169) (.lf 10313880 10792738)) (.spT (.lf 9322513 9322513) (.lf 10303808 10782666))) (.lf 15446559 15446559)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩ ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20360576 20360576) (.lf 22259509 23350672)) (.spT (.lf 20340338 20340338) (.lf 22248634 23328924))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9308911 9308911) (.lf 10288704 10763779)) (.spT (.lf 9295364 9295364) (.lf 10278647 10753722))) (.lf 15423340 15423340)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9281871 9281871) (.lf 10263598 10738961)) (.spT (.lf 9268432 9268432) (.lf 10253565 10728928))) (.lf 15400332 15400332)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩ ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20320308 20320308) (.lf 22216022 23306418)) (.spT (.lf 20300482 20300482) (.lf 22205180 23284733))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9255047 9255047) (.lf 10239191 10708338)) (.spT (.lf 9241715 9241715) (.lf 10229221 10698368))) (.lf 15377532 15377532)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9228436 9228436) (.lf 10219192 10687317)) (.spT (.lf 9215210 9215210) (.lf 10204259 10672384))) (.lf 15354938 15354938)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_45_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20280859 20280859) (.lf 22183495 23262559)) (.spT (.lf 20261436 20261436) (.lf 22172674 23251738))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_45 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9419284 9419284) (.lf 10394694 10876583)) (.spT (.lf 9405290 9405290) (.lf 10384553 10866441))) (.lf 15517505 15517505)) (.spT (.spC (.spT (.lf 9391353 9391353) (.lf 10369415 10851639)) (.spT (.lf 9377473 9377473) (.lf 10354247 10836472))) (.lf 15493638 15493638))) (.spC (.spT (.lf 20401685 20401685) (.lf 22292131 23390008)) (.spT (.lf 20381024 20381024) (.lf 22270340 23368217)))) (.spT (.spC (.spT (.spC (.spT (.lf 9363649 9363649) (.lf 10344126 10825006)) (.spT (.lf 9349881 9349881) (.lf 10334024 10814904))) (.lf 15469990 15469990)) (.spT (.spC (.spT (.lf 9336169 9336169) (.lf 10313880 10792738)) (.spT (.lf 9322513 9322513) (.lf 10303808 10782666))) (.lf 15446559 15446559))) (.spC (.spT (.lf 20360576 20360576) (.lf 22259509 23350672)) (.spT (.lf 20340338 20340338) (.lf 22248634 23328924))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9308911 9308911) (.lf 10288704 10763779)) (.spT (.lf 9295364 9295364) (.lf 10278647 10753722))) (.lf 15423340 15423340)) (.spT (.spC (.spT (.lf 9281871 9281871) (.lf 10263598 10738961)) (.spT (.lf 9268432 9268432) (.lf 10253565 10728928))) (.lf 15400332 15400332))) (.spC (.spT (.lf 20320308 20320308) (.lf 22216022 23306418)) (.spT (.lf 20300482 20300482) (.lf 22205180 23284733)))) (.spT (.spC (.spT (.spC (.spT (.lf 9255047 9255047) (.lf 10239191 10708338)) (.spT (.lf 9241715 9241715) (.lf 10229221 10698368))) (.lf 15377532 15377532)) (.spT (.spC (.spT (.lf 9228436 9228436) (.lf 10219192 10687317)) (.spT (.lf 9215210 9215210) (.lf 10204259 10672384))) (.lf 15354938 15354938))) (.spC (.spT (.lf 20280859 20280859) (.lf 22183495 23262559)) (.spT (.lf 20261436 20261436) (.lf 22172674 23251738)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210026239302243200613060968448, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210006896489129366546265669632, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209997225082572449512868020224, 0, true⟩) (by decide +kernel) c4_B0d_sub_45_p0 c4_B0d_sub_45_p1) c4_B0d_sub_45_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210016567895686283579663319040, 0, true⟩) (by decide +kernel) c4_B0d_sub_45_p3 c4_B0d_sub_45_p4) c4_B0d_sub_45_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210045582115357034679856267264, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210035910708800117646458617856, 0, true⟩) (by decide +kernel) c4_B0d_sub_45_p6 c4_B0d_sub_45_p7) c4_B0d_sub_45_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210055253521913951713253916672, 0, true⟩) (by decide +kernel) c4_B0d_sub_45_p9 c4_B0d_sub_45_p10) c4_B0d_sub_45_p11)))

private theorem c4_B0d_sub_46_p0 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9202036 9202036) (.lf 10189462 10658360)) (.spT (.lf 9188915 9188915) (.lf 10184493 10648424))) (.lf 15332547 15332547)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p1 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9175845 9175845) (.lf 10164563 10633683)) (.spT (.lf 9162826 9162826) (.lf 10154646 10623767))) (.lf 15310357 15310357)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p2 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20242210 20242210) (.lf 22146001 23218742)) (.spT (.lf 20223179 20223179) (.lf 22146001 23218742))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p3 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9149859 9149859) (.lf 10144730 10613426)) (.spT (.lf 9136943 9136943) (.lf 10134832 10593632))) (.lf 15288365 15288365)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p4 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9124077 9124077) (.lf 10114960 10584413)) (.spT (.lf 9111261 9111261) (.lf 10105082 10564657))) (.lf 15266569 15266569)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p5 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩ ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20204341 20204341) (.lf 22124459 23188259)) (.spT (.lf 20185694 20185694) (.lf 22102790 23166590))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p6 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9098496 9098496) (.lf 10095265 10557624)) (.spT (.lf 9085780 9085780) (.lf 10080470 10547761))) (.lf 15244967 15244967)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p7 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9073114 9073114) (.lf 10070529 10528710)) (.spT (.lf 9060496 9060496) (.lf 10060685 10518866))) (.lf 15223555 15223555)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p8 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩ ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20167234 20167234) (.lf 22092103 23160597)) (.spT (.lf 20148961 20148961) (.lf 22070486 23138981))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p9 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9047928 9047928) (.lf 10050348 10505994)) (.spT (.lf 9035408 9035408) (.lf 10035611 10496170))) (.lf 15202333 15202333)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p10 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9022936 9022936) (.lf 10026109 10484214)) (.spT (.lf 9010512 9010512) (.lf 10016318 10469527))) (.lf 15181298 15181298)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_46_p11 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20130870 20130870) (.lf 22070571 23117006)) (.spT (.lf 20112962 20112962) (.lf 22048996 23117006))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_46 :
    evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9202036 9202036) (.lf 10189462 10658360)) (.spT (.lf 9188915 9188915) (.lf 10184493 10648424))) (.lf 15332547 15332547)) (.spT (.spC (.spT (.lf 9175845 9175845) (.lf 10164563 10633683)) (.spT (.lf 9162826 9162826) (.lf 10154646 10623767))) (.lf 15310357 15310357))) (.spC (.spT (.lf 20242210 20242210) (.lf 22146001 23218742)) (.spT (.lf 20223179 20223179) (.lf 22146001 23218742)))) (.spT (.spC (.spT (.spC (.spT (.lf 9149859 9149859) (.lf 10144730 10613426)) (.spT (.lf 9136943 9136943) (.lf 10134832 10593632))) (.lf 15288365 15288365)) (.spT (.spC (.spT (.lf 9124077 9124077) (.lf 10114960 10584413)) (.spT (.lf 9111261 9111261) (.lf 10105082 10564657))) (.lf 15266569 15266569))) (.spC (.spT (.lf 20204341 20204341) (.lf 22124459 23188259)) (.spT (.lf 20185694 20185694) (.lf 22102790 23166590))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9098496 9098496) (.lf 10095265 10557624)) (.spT (.lf 9085780 9085780) (.lf 10080470 10547761))) (.lf 15244967 15244967)) (.spT (.spC (.spT (.lf 9073114 9073114) (.lf 10070529 10528710)) (.spT (.lf 9060496 9060496) (.lf 10060685 10518866))) (.lf 15223555 15223555))) (.spC (.spT (.lf 20167234 20167234) (.lf 22092103 23160597)) (.spT (.lf 20148961 20148961) (.lf 22070486 23138981)))) (.spT (.spC (.spT (.spC (.spT (.lf 9047928 9047928) (.lf 10050348 10505994)) (.spT (.lf 9035408 9035408) (.lf 10035611 10496170))) (.lf 15202333 15202333)) (.spT (.spC (.spT (.lf 9022936 9022936) (.lf 10026109 10484214)) (.spT (.lf 9010512 9010512) (.lf 10016318 10469527))) (.lf 15181298 15181298))) (.spC (.spT (.lf 20130870 20130870) (.lf 22070571 23117006)) (.spT (.lf 20112962 20112962) (.lf 22048996 23117006)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210103610554698536880242163712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210084267741584702813446864896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210074596335027785780049215488, 0, true⟩) (by decide +kernel) c4_B0d_sub_46_p0 c4_B0d_sub_46_p1) c4_B0d_sub_46_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210093939148141619846844514304, 0, true⟩) (by decide +kernel) c4_B0d_sub_46_p3 c4_B0d_sub_46_p4) c4_B0d_sub_46_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210122953367812370947037462528, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210113281961255453913639813120, 0, true⟩) (by decide +kernel) c4_B0d_sub_46_p6 c4_B0d_sub_46_p7) c4_B0d_sub_46_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423210132624774369287980435111936, 0, true⟩) (by decide +kernel) c4_B0d_sub_46_p9 c4_B0d_sub_46_p10) c4_B0d_sub_46_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9651235 9651235) (.lf 10614413 11108960)) (.spT (.lf 9636279 9636279) (.lf 10598888 11093434))) (.lf 15716647 15716647)) (.spT (.spC (.spT (.lf 9621386 9621386) (.lf 10588497 11083791)) (.spT (.lf 9606555 9606555) (.lf 10573001 11068296))) (.lf 15690929 15690929))) (.spC (.spT (.lf 20574966 20574966) (.lf 22442926 23556778)) (.spT (.lf 20552502 20552502) (.lf 22420988 23534839)))) (.spT (.spC (.spT (.spC (.spT (.lf 9591787 9591787) (.lf 10557949 11048908)) (.spT (.lf 9577081 9577081) (.lf 10542491 11038603))) (.lf 15665452 15665452)) (.spT (.spC (.spT (.lf 9562436 9562436) (.lf 10532225 11022894)) (.spT (.lf 9547852 9547852) (.lf 10521940 11007466))) (.lf 15640215 15640215))) (.spC (.spT (.lf 20530273 20530273) (.lf 22399135 23509482)) (.spT (.lf 20508277 20508277) (.lf 22377240 23476638))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9533329 9533329) (.lf 10501387 10993373)) (.spT (.lf 9518866 9518866) (.lf 10485996 10977983))) (.lf 15615213 15615213)) (.spT (.spC (.spT (.lf 9504463 9504463) (.lf 10476256 10962169)) (.spT (.lf 9490120 9490120) (.lf 10460925 10946837))) (.lf 15590444 15590444))) (.spC (.spT (.lf 20486511 20486511) (.lf 22366303 23464991)) (.spT (.lf 20464972 20464972) (.lf 22344471 23443159)))) (.spT (.spC (.spT (.spC (.spT (.lf 9475836 9475836) (.lf 10450732 10936097)) (.spT (.lf 9461610 9461610) (.lf 10435438 10920803))) (.lf 15565905 15565905)) (.spT (.spC (.spT (.lf 9447444 9447444) (.lf 10425312 10908549)) (.spT (.lf 9433335 9433335) (.lf 10410048 10893285))) (.lf 15541593 15541593))) (.spC (.spT (.lf 20443656 20443656) (.lf 22333555 23431749)) (.spT (.lf 20422561 20422561) (.lf 22311767 23409961)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9419284 9419284) (.lf 10394694 10876583)) (.spT (.lf 9405290 9405290) (.lf 10384553 10866441))) (.lf 15517505 15517505)) (.spT (.spC (.spT (.lf 9391353 9391353) (.lf 10369415 10851639)) (.spT (.lf 9377473 9377473) (.lf 10354247 10836472))) (.lf 15493638 15493638))) (.spC (.spT (.lf 20401685 20401685) (.lf 22292131 23390008)) (.spT (.lf 20381024 20381024) (.lf 22270340 23368217)))) (.spT (.spC (.spT (.spC (.spT (.lf 9363649 9363649) (.lf 10344126 10825006)) (.spT (.lf 9349881 9349881) (.lf 10334024 10814904))) (.lf 15469990 15469990)) (.spT (.spC (.spT (.lf 9336169 9336169) (.lf 10313880 10792738)) (.spT (.lf 9322513 9322513) (.lf 10303808 10782666))) (.lf 15446559 15446559))) (.spC (.spT (.lf 20360576 20360576) (.lf 22259509 23350672)) (.spT (.lf 20340338 20340338) (.lf 22248634 23328924))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9308911 9308911) (.lf 10288704 10763779)) (.spT (.lf 9295364 9295364) (.lf 10278647 10753722))) (.lf 15423340 15423340)) (.spT (.spC (.spT (.lf 9281871 9281871) (.lf 10263598 10738961)) (.spT (.lf 9268432 9268432) (.lf 10253565 10728928))) (.lf 15400332 15400332))) (.spC (.spT (.lf 20320308 20320308) (.lf 22216022 23306418)) (.spT (.lf 20300482 20300482) (.lf 22205180 23284733)))) (.spT (.spC (.spT (.spC (.spT (.lf 9255047 9255047) (.lf 10239191 10708338)) (.spT (.lf 9241715 9241715) (.lf 10229221 10698368))) (.lf 15377532 15377532)) (.spT (.spC (.spT (.lf 9228436 9228436) (.lf 10219192 10687317)) (.spT (.lf 9215210 9215210) (.lf 10204259 10672384))) (.lf 15354938 15354938))) (.spC (.spT (.lf 20280859 20280859) (.lf 22183495 23262559)) (.spT (.lf 20261436 20261436) (.lf 22172674 23251738)))))) = true) ∧
    (evalC4Tree fn4_B0d_s0_3 ⟨6277101735386680763835789423210064924928470868746651566080, 0, true⟩ ⟨6277101735386680763835789423210142296180926205013832761344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9202036 9202036) (.lf 10189462 10658360)) (.spT (.lf 9188915 9188915) (.lf 10184493 10648424))) (.lf 15332547 15332547)) (.spT (.spC (.spT (.lf 9175845 9175845) (.lf 10164563 10633683)) (.spT (.lf 9162826 9162826) (.lf 10154646 10623767))) (.lf 15310357 15310357))) (.spC (.spT (.lf 20242210 20242210) (.lf 22146001 23218742)) (.spT (.lf 20223179 20223179) (.lf 22146001 23218742)))) (.spT (.spC (.spT (.spC (.spT (.lf 9149859 9149859) (.lf 10144730 10613426)) (.spT (.lf 9136943 9136943) (.lf 10134832 10593632))) (.lf 15288365 15288365)) (.spT (.spC (.spT (.lf 9124077 9124077) (.lf 10114960 10584413)) (.spT (.lf 9111261 9111261) (.lf 10105082 10564657))) (.lf 15266569 15266569))) (.spC (.spT (.lf 20204341 20204341) (.lf 22124459 23188259)) (.spT (.lf 20185694 20185694) (.lf 22102790 23166590))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9098496 9098496) (.lf 10095265 10557624)) (.spT (.lf 9085780 9085780) (.lf 10080470 10547761))) (.lf 15244967 15244967)) (.spT (.spC (.spT (.lf 9073114 9073114) (.lf 10070529 10528710)) (.spT (.lf 9060496 9060496) (.lf 10060685 10518866))) (.lf 15223555 15223555))) (.spC (.spT (.lf 20167234 20167234) (.lf 22092103 23160597)) (.spT (.lf 20148961 20148961) (.lf 22070486 23138981)))) (.spT (.spC (.spT (.spC (.spT (.lf 9047928 9047928) (.lf 10050348 10505994)) (.spT (.lf 9035408 9035408) (.lf 10035611 10496170))) (.lf 15202333 15202333)) (.spT (.spC (.spT (.lf 9022936 9022936) (.lf 10026109 10484214)) (.spT (.lf 9010512 9010512) (.lf 10016318 10469527))) (.lf 15181298 15181298))) (.spC (.spT (.lf 20130870 20130870) (.lf 22070571 23117006)) (.spT (.lf 20112962 20112962) (.lf 22048996 23117006)))))) = true) :=
  ⟨c4_B0d_sub_44, c4_B0d_sub_45, c4_B0d_sub_46⟩
