-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P05_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:37.537676+00:00
-- url     : https://prove2.me/submissions/1ed51614-5fec-424e-a8ee-ade43b69b7db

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

private theorem c4_B0d_sub_91_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11031097 11031097) (.lf 12029118 12553111)) (.spT (.lf 11013641 11013641) (.lf 12011532 12535524))) (.lf 16989155 17739670)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10996266 10996266) (.lf 11993922 12511057)) (.spT (.lf 10978974 10978974) (.lf 11976370 12499356))) (.lf 16955973 17699188)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22452605 22452605) (.lf 24412348 25523994)) (.spT (.lf 22411884 22411884) (.lf 24376658 25476406))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10961762 10961762) (.lf 11958827 12475857)) (.spT (.lf 10944630 10944630) (.lf 11941317 12464185))) (.spC (.lf 16914609 17663004) (.lf 16914609 17663004))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10927579 10927579) (.lf 11929602 12445690)) (.spT (.lf 10910606 10910606) (.lf 11912135 12428223))) (.spC (.lf 16873273 17614338) (.lf 16873273 17614338))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩ ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22371615 22371615) (.lf 24333421 25434807)) (.spT (.lf 22331792 22331792) (.lf 24309635 25399127))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10893712 10893712) (.lf 11896274 12405162)) (.spT (.lf 10876897 10876897) (.lf 11878848 12387735))) (.spC (.lf 16834350 17573504) (.lf 16834350 17573504))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10860159 10860159) (.lf 11861521 12369496)) (.spT (.lf 10843498 10843498) (.lf 11844137 12352113))) (.spC (.lf 16793371 17525258) (.lf 16793371 17525258))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩ ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22292410 22292410) (.lf 24262455 25353549)) (.spT (.lf 22253461 22253461) (.lf 24226897 25306138))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10826913 10826913) (.lf 11826796 12333515)) (.spT (.lf 10810405 10810405) (.lf 11815235 12321954))) (.spC (.lf 16752392 17482476) (.lf 16752392 17482476))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10793972 10793972) (.lf 11797978 12304969)) (.spT (.lf 10777615 10777615) (.lf 11774913 12281904))) (.spC (.lf 16711572 17441384) (.lf 16711572 17441384))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_91_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22214940 22214940) (.lf 24179671 25260432)) (.spT (.lf 22176842 22176842) (.lf 24156058 25225013))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_91 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11031097 11031097) (.lf 12029118 12553111)) (.spT (.lf 11013641 11013641) (.lf 12011532 12535524))) (.lf 16989155 17739670)) (.spT (.spC (.spT (.lf 10996266 10996266) (.lf 11993922 12511057)) (.spT (.lf 10978974 10978974) (.lf 11976370 12499356))) (.lf 16955973 17699188))) (.spC (.spT (.lf 22452605 22452605) (.lf 24412348 25523994)) (.spT (.lf 22411884 22411884) (.lf 24376658 25476406)))) (.spT (.spC (.spT (.spC (.spT (.lf 10961762 10961762) (.lf 11958827 12475857)) (.spT (.lf 10944630 10944630) (.lf 11941317 12464185))) (.spC (.lf 16914609 17663004) (.lf 16914609 17663004))) (.spT (.spC (.spT (.lf 10927579 10927579) (.lf 11929602 12445690)) (.spT (.lf 10910606 10910606) (.lf 11912135 12428223))) (.spC (.lf 16873273 17614338) (.lf 16873273 17614338)))) (.spC (.spT (.lf 22371615 22371615) (.lf 24333421 25434807)) (.spT (.lf 22331792 22331792) (.lf 24309635 25399127))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10893712 10893712) (.lf 11896274 12405162)) (.spT (.lf 10876897 10876897) (.lf 11878848 12387735))) (.spC (.lf 16834350 17573504) (.lf 16834350 17573504))) (.spT (.spC (.spT (.lf 10860159 10860159) (.lf 11861521 12369496)) (.spT (.lf 10843498 10843498) (.lf 11844137 12352113))) (.spC (.lf 16793371 17525258) (.lf 16793371 17525258)))) (.spC (.spT (.lf 22292410 22292410) (.lf 24262455 25353549)) (.spT (.lf 22253461 22253461) (.lf 24226897 25306138)))) (.spT (.spC (.spT (.spC (.spT (.lf 10826913 10826913) (.lf 11826796 12333515)) (.spT (.lf 10810405 10810405) (.lf 11815235 12321954))) (.spC (.lf 16752392 17482476) (.lf 16752392 17482476))) (.spT (.spC (.spT (.lf 10793972 10793972) (.lf 11797978 12304969)) (.spT (.lf 10777615 10777615) (.lf 11774913 12281904))) (.spC (.lf 16711572 17441384) (.lf 16711572 17441384)))) (.spC (.spT (.lf 22214940 22214940) (.lf 24179671 25260432)) (.spT (.lf 22176842 22176842) (.lf 24156058 25225013)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215867768862621088785241210880, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215790397610165752518060015616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215751711983938084384469417984, 0, true⟩) (by decide +kernel) c4_B0d_sub_91_p0 c4_B0d_sub_91_p1) c4_B0d_sub_91_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215829083236393420651650613248, 0, true⟩) (by decide +kernel) c4_B0d_sub_91_p3 c4_B0d_sub_91_p4) c4_B0d_sub_91_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215945140115076425052422406144, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215906454488848756918831808512, 0, true⟩) (by decide +kernel) c4_B0d_sub_91_p6 c4_B0d_sub_91_p7) c4_B0d_sub_91_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215983825741304093186013003776, 0, true⟩) (by decide +kernel) c4_B0d_sub_91_p9 c4_B0d_sub_91_p10) c4_B0d_sub_91_p11)))

private theorem c4_B0d_sub_92_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10761332 10761332) (.lf 11765214 12263989)) (.spT (.lf 10745122 10745122) (.lf 11748031 12252533))) (.spC (.lf 16678929 17400089) (.lf 16678929 17400089))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10728987 10728987) (.lf 11736519 12235564)) (.spT (.lf 10712925 10712925) (.lf 11719377 12218422))) (.spC (.lf 16677407 17398296) (.lf 16661105 17381993))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22139161 22139161) (.lf 24108891 25179639)) (.spT (.lf 22101891 22101891) (.lf 24073593 25144341))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10696935 10696935) (.lf 11696513 12196703)) (.spT (.lf 10681017 10681017) (.lf 11685112 12179603))) (.spC (.lf 16644890 17366383) (.lf 16628627 17341989))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10665171 10665171) (.lf 11673668 12171621)) (.spT (.lf 10649396 10649396) (.lf 13176088 13176088))) (.spC (.lf 16565278 17327941) (.spT (.lf 15702780 15702780) (.lf 16597632 17311764)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩ ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22065027 22065027) (.lf 24038340 25108167)) (.spT (.lf 22028563 22028563) (.lf 24003179 25061286))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10633692 10633692) (.lf 13159866 13159866)) (.spT (.lf 10618058 10618058) (.lf 13143720 13143720))) (.spC (.spT (.lf 15686040 15686040) (.lf 16579961 17295972)) (.spT (.lf 15669383 15669383) (.lf 16563770 17271684)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10602493 10602493) (.lf 13127651 13127651)) (.spT (.lf 10586999 10586999) (.lf 13111656 13111656))) (.spC (.spT (.lf 15652808 15652808) (.lf 16547547 17255246)) (.spT (.lf 15636314 15636314) (.lf 16531387 17239086)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩ ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21992495 21992495) (.lf 23967955 25025225)) (.spT (.lf 21956817 21956817) (.lf 23932914 24990184))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10571573 10571573) (.lf 13095737 13095737)) (.spT (.lf 10556215 10556215) (.lf 13079892 13079892))) (.spC (.spT (.lf 15619901 15619901) (.lf 16515310 17219077)) (.spT (.lf 15603568 15603568) (.lf 16499190 17202956)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10540925 10540925) (.lf 13064121 13064121)) (.spT (.lf 10525703 10525703) (.lf 13048423 13048423))) (.spC (.spT (.lf 15587316 15587316) (.lf 16482991 17188910)) (.spT (.lf 15571143 15571143) (.lf 16466902 17172821)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_92_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21921524 21921524) (.lf 23909474 24951641)) (.spT (.lf 21886611 21886611) (.lf 23862912 24905079))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_92 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10761332 10761332) (.lf 11765214 12263989)) (.spT (.lf 10745122 10745122) (.lf 11748031 12252533))) (.spC (.lf 16678929 17400089) (.lf 16678929 17400089))) (.spT (.spC (.spT (.lf 10728987 10728987) (.lf 11736519 12235564)) (.spT (.lf 10712925 10712925) (.lf 11719377 12218422))) (.spC (.lf 16677407 17398296) (.lf 16661105 17381993)))) (.spC (.spT (.lf 22139161 22139161) (.lf 24108891 25179639)) (.spT (.lf 22101891 22101891) (.lf 24073593 25144341)))) (.spT (.spC (.spT (.spC (.spT (.lf 10696935 10696935) (.lf 11696513 12196703)) (.spT (.lf 10681017 10681017) (.lf 11685112 12179603))) (.spC (.lf 16644890 17366383) (.lf 16628627 17341989))) (.spT (.spC (.spT (.lf 10665171 10665171) (.lf 11673668 12171621)) (.spT (.lf 10649396 10649396) (.lf 13176088 13176088))) (.spC (.lf 16565278 17327941) (.spT (.lf 15702780 15702780) (.lf 16597632 17311764))))) (.spC (.spT (.lf 22065027 22065027) (.lf 24038340 25108167)) (.spT (.lf 22028563 22028563) (.lf 24003179 25061286))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10633692 10633692) (.lf 13159866 13159866)) (.spT (.lf 10618058 10618058) (.lf 13143720 13143720))) (.spC (.spT (.lf 15686040 15686040) (.lf 16579961 17295972)) (.spT (.lf 15669383 15669383) (.lf 16563770 17271684)))) (.spT (.spC (.spT (.lf 10602493 10602493) (.lf 13127651 13127651)) (.spT (.lf 10586999 10586999) (.lf 13111656 13111656))) (.spC (.spT (.lf 15652808 15652808) (.lf 16547547 17255246)) (.spT (.lf 15636314 15636314) (.lf 16531387 17239086))))) (.spC (.spT (.lf 21992495 21992495) (.lf 23967955 25025225)) (.spT (.lf 21956817 21956817) (.lf 23932914 24990184)))) (.spT (.spC (.spT (.spC (.spT (.lf 10571573 10571573) (.lf 13095737 13095737)) (.spT (.lf 10556215 10556215) (.lf 13079892 13079892))) (.spC (.spT (.lf 15619901 15619901) (.lf 16515310 17219077)) (.spT (.lf 15603568 15603568) (.lf 16499190 17202956)))) (.spT (.spC (.spT (.lf 10540925 10540925) (.lf 13064121 13064121)) (.spT (.lf 10525703 10525703) (.lf 13048423 13048423))) (.spC (.spT (.lf 15587316 15587316) (.lf 16482991 17188910)) (.spT (.lf 15571143 15571143) (.lf 16466902 17172821))))) (.spC (.spT (.lf 21921524 21921524) (.lf 23909474 24951641)) (.spT (.lf 21886611 21886611) (.lf 23862912 24905079)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216177253872442433853965991936, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216099882619987097586784796672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216061196993759429453194199040, 0, true⟩) (by decide +kernel) c4_B0d_sub_92_p0 c4_B0d_sub_92_p1) c4_B0d_sub_92_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216138568246214765720375394304, 0, true⟩) (by decide +kernel) c4_B0d_sub_92_p3 c4_B0d_sub_92_p4) c4_B0d_sub_92_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216254625124897770121147187200, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216215939498670101987556589568, 0, true⟩) (by decide +kernel) c4_B0d_sub_92_p6 c4_B0d_sub_92_p7) c4_B0d_sub_92_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216293310751125438254737784832, 0, true⟩) (by decide +kernel) c4_B0d_sub_92_p9 c4_B0d_sub_92_p10) c4_B0d_sub_92_p11)))

private theorem c4_B0d_sub_93_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10510549 10510549) (.lf 13032798 13032798)) (.spT (.lf 10495460 10495460) (.lf 13017246 13017246))) (.spC (.spT (.lf 15555048 15555048) (.lf 16451381 17155303)) (.spT (.lf 15539032 15539032) (.lf 16435331 17139253)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10480438 10480438) (.lf 13001766 13001766)) (.spT (.lf 10465482 10465482) (.lf 12986358 12986358))) (.spC (.spT (.lf 15523094 15523094) (.lf 16419155 17125191)) (.spT (.lf 15507233 15507233) (.lf 16403136 17101163)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21852073 21852073) (.lf 23828620 24861873)) (.spT (.lf 21817906 21817906) (.lf 23805418 24838671))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10450592 10450592) (.lf 12971020 12971020)) (.spT (.lf 10435766 10435766) (.lf 12955754 12955754))) (.spC (.spT (.lf 15491449 15491449) (.lf 16387165 17085681)) (.spT (.lf 15475741 15475741) (.lf 16371185 17069701)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10421005 10421005) (.lf 12940557 12940557)) (.spT (.lf 10406308 10406308) (.lf 12925430 12925430))) (.spC (.spT (.lf 15460109 15460109) (.lf 16355033 17053320)) (.spT (.lf 15444553 15444553) (.lf 16347059 17037372)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩ ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21784104 21784104) (.lf 23770417 24802900)) (.spT (.lf 21750663 21750663) (.lf 23724171 24756654))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10391675 10391675) (.lf 12910373 12910373)) (.spT (.lf 10377105 10377105) (.lf 12895385 12895385))) (.spC (.spT (.lf 15429071 15429071) (.lf 16328181 17017491)) (.spT (.lf 15413664 15413664) (.lf 16312244 17001554)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10362598 10362598) (.lf 12880465 12880465)) (.spT (.lf 10348154 10348154) (.lf 12865613 12865613))) (.spC (.spT (.lf 15398331 15398331) (.lf 16301068 16983457)) (.spT (.lf 15383072 15383072) (.lf 16285180 16967569)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩ ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21717579 21717579) (.lf 23697394 24721185)) (.spT (.lf 21684847 21684847) (.lf 23674207 24697998))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10333772 10333772) (.lf 12850829 12850829)) (.spT (.lf 10319452 10319452) (.lf 12836111 12836111))) (.spC (.spT (.lf 15367885 15367885) (.lf 16272438 16957173)) (.spT (.lf 15352771 15352771) (.lf 16256563 16941297)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10305193 10305193) (.lf 12821461 12821461)) (.spT (.lf 10290995 10290995) (.lf 12806877 12806877))) (.spC (.spT (.lf 15337729 15337729) (.lf 16235816 16921476)) (.spT (.lf 15322759 15322759) (.lf 16227885 16905613)))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_93_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21652462 21652462) (.lf 23628036 24656011)) (.spT (.lf 21620421 21620421) (.lf 23604917 24621332))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_93 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10510549 10510549) (.lf 13032798 13032798)) (.spT (.lf 10495460 10495460) (.lf 13017246 13017246))) (.spC (.spT (.lf 15555048 15555048) (.lf 16451381 17155303)) (.spT (.lf 15539032 15539032) (.lf 16435331 17139253)))) (.spT (.spC (.spT (.lf 10480438 10480438) (.lf 13001766 13001766)) (.spT (.lf 10465482 10465482) (.lf 12986358 12986358))) (.spC (.spT (.lf 15523094 15523094) (.lf 16419155 17125191)) (.spT (.lf 15507233 15507233) (.lf 16403136 17101163))))) (.spC (.spT (.lf 21852073 21852073) (.lf 23828620 24861873)) (.spT (.lf 21817906 21817906) (.lf 23805418 24838671)))) (.spT (.spC (.spT (.spC (.spT (.lf 10450592 10450592) (.lf 12971020 12971020)) (.spT (.lf 10435766 10435766) (.lf 12955754 12955754))) (.spC (.spT (.lf 15491449 15491449) (.lf 16387165 17085681)) (.spT (.lf 15475741 15475741) (.lf 16371185 17069701)))) (.spT (.spC (.spT (.lf 10421005 10421005) (.lf 12940557 12940557)) (.spT (.lf 10406308 10406308) (.lf 12925430 12925430))) (.spC (.spT (.lf 15460109 15460109) (.lf 16355033 17053320)) (.spT (.lf 15444553 15444553) (.lf 16347059 17037372))))) (.spC (.spT (.lf 21784104 21784104) (.lf 23770417 24802900)) (.spT (.lf 21750663 21750663) (.lf 23724171 24756654))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10391675 10391675) (.lf 12910373 12910373)) (.spT (.lf 10377105 10377105) (.lf 12895385 12895385))) (.spC (.spT (.lf 15429071 15429071) (.lf 16328181 17017491)) (.spT (.lf 15413664 15413664) (.lf 16312244 17001554)))) (.spT (.spC (.spT (.lf 10362598 10362598) (.lf 12880465 12880465)) (.spT (.lf 10348154 10348154) (.lf 12865613 12865613))) (.spC (.spT (.lf 15398331 15398331) (.lf 16301068 16983457)) (.spT (.lf 15383072 15383072) (.lf 16285180 16967569))))) (.spC (.spT (.lf 21717579 21717579) (.lf 23697394 24721185)) (.spT (.lf 21684847 21684847) (.lf 23674207 24697998)))) (.spT (.spC (.spT (.spC (.spT (.lf 10333772 10333772) (.lf 12850829 12850829)) (.spT (.lf 10319452 10319452) (.lf 12836111 12836111))) (.spC (.spT (.lf 15367885 15367885) (.lf 16272438 16957173)) (.spT (.lf 15352771 15352771) (.lf 16256563 16941297)))) (.spT (.spC (.spT (.lf 10305193 10305193) (.lf 12821461 12821461)) (.spT (.lf 10290995 10290995) (.lf 12806877 12806877))) (.spC (.spT (.lf 15337729 15337729) (.lf 16235816 16921476)) (.spT (.lf 15322759 15322759) (.lf 16227885 16905613))))) (.spC (.spT (.lf 21652462 21652462) (.lf 23628036 24656011)) (.spT (.lf 21620421 21620421) (.lf 23604917 24621332)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216486738882263778922690772992, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216409367629808442655509577728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216370682003580774521918980096, 0, true⟩) (by decide +kernel) c4_B0d_sub_93_p0 c4_B0d_sub_93_p1) c4_B0d_sub_93_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216448053256036110789100175360, 0, true⟩) (by decide +kernel) c4_B0d_sub_93_p3 c4_B0d_sub_93_p4) c4_B0d_sub_93_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216564110134719115189871968256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216525424508491447056281370624, 0, true⟩) (by decide +kernel) c4_B0d_sub_93_p6 c4_B0d_sub_93_p7) c4_B0d_sub_93_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423216602795760946783323462565888, 0, true⟩) (by decide +kernel) c4_B0d_sub_93_p9 c4_B0d_sub_93_p10) c4_B0d_sub_93_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11031097 11031097) (.lf 12029118 12553111)) (.spT (.lf 11013641 11013641) (.lf 12011532 12535524))) (.lf 16989155 17739670)) (.spT (.spC (.spT (.lf 10996266 10996266) (.lf 11993922 12511057)) (.spT (.lf 10978974 10978974) (.lf 11976370 12499356))) (.lf 16955973 17699188))) (.spC (.spT (.lf 22452605 22452605) (.lf 24412348 25523994)) (.spT (.lf 22411884 22411884) (.lf 24376658 25476406)))) (.spT (.spC (.spT (.spC (.spT (.lf 10961762 10961762) (.lf 11958827 12475857)) (.spT (.lf 10944630 10944630) (.lf 11941317 12464185))) (.spC (.lf 16914609 17663004) (.lf 16914609 17663004))) (.spT (.spC (.spT (.lf 10927579 10927579) (.lf 11929602 12445690)) (.spT (.lf 10910606 10910606) (.lf 11912135 12428223))) (.spC (.lf 16873273 17614338) (.lf 16873273 17614338)))) (.spC (.spT (.lf 22371615 22371615) (.lf 24333421 25434807)) (.spT (.lf 22331792 22331792) (.lf 24309635 25399127))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10893712 10893712) (.lf 11896274 12405162)) (.spT (.lf 10876897 10876897) (.lf 11878848 12387735))) (.spC (.lf 16834350 17573504) (.lf 16834350 17573504))) (.spT (.spC (.spT (.lf 10860159 10860159) (.lf 11861521 12369496)) (.spT (.lf 10843498 10843498) (.lf 11844137 12352113))) (.spC (.lf 16793371 17525258) (.lf 16793371 17525258)))) (.spC (.spT (.lf 22292410 22292410) (.lf 24262455 25353549)) (.spT (.lf 22253461 22253461) (.lf 24226897 25306138)))) (.spT (.spC (.spT (.spC (.spT (.lf 10826913 10826913) (.lf 11826796 12333515)) (.spT (.lf 10810405 10810405) (.lf 11815235 12321954))) (.spC (.lf 16752392 17482476) (.lf 16752392 17482476))) (.spT (.spC (.spT (.lf 10793972 10793972) (.lf 11797978 12304969)) (.spT (.lf 10777615 10777615) (.lf 11774913 12281904))) (.spC (.lf 16711572 17441384) (.lf 16711572 17441384)))) (.spC (.spT (.lf 22214940 22214940) (.lf 24179671 25260432)) (.spT (.lf 22176842 22176842) (.lf 24156058 25225013)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216022511367531761319603601408, 0, true⟩ ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10761332 10761332) (.lf 11765214 12263989)) (.spT (.lf 10745122 10745122) (.lf 11748031 12252533))) (.spC (.lf 16678929 17400089) (.lf 16678929 17400089))) (.spT (.spC (.spT (.lf 10728987 10728987) (.lf 11736519 12235564)) (.spT (.lf 10712925 10712925) (.lf 11719377 12218422))) (.spC (.lf 16677407 17398296) (.lf 16661105 17381993)))) (.spC (.spT (.lf 22139161 22139161) (.lf 24108891 25179639)) (.spT (.lf 22101891 22101891) (.lf 24073593 25144341)))) (.spT (.spC (.spT (.spC (.spT (.lf 10696935 10696935) (.lf 11696513 12196703)) (.spT (.lf 10681017 10681017) (.lf 11685112 12179603))) (.spC (.lf 16644890 17366383) (.lf 16628627 17341989))) (.spT (.spC (.spT (.lf 10665171 10665171) (.lf 11673668 12171621)) (.spT (.lf 10649396 10649396) (.lf 13176088 13176088))) (.spC (.lf 16565278 17327941) (.spT (.lf 15702780 15702780) (.lf 16597632 17311764))))) (.spC (.spT (.lf 22065027 22065027) (.lf 24038340 25108167)) (.spT (.lf 22028563 22028563) (.lf 24003179 25061286))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10633692 10633692) (.lf 13159866 13159866)) (.spT (.lf 10618058 10618058) (.lf 13143720 13143720))) (.spC (.spT (.lf 15686040 15686040) (.lf 16579961 17295972)) (.spT (.lf 15669383 15669383) (.lf 16563770 17271684)))) (.spT (.spC (.spT (.lf 10602493 10602493) (.lf 13127651 13127651)) (.spT (.lf 10586999 10586999) (.lf 13111656 13111656))) (.spC (.spT (.lf 15652808 15652808) (.lf 16547547 17255246)) (.spT (.lf 15636314 15636314) (.lf 16531387 17239086))))) (.spC (.spT (.lf 21992495 21992495) (.lf 23967955 25025225)) (.spT (.lf 21956817 21956817) (.lf 23932914 24990184)))) (.spT (.spC (.spT (.spC (.spT (.lf 10571573 10571573) (.lf 13095737 13095737)) (.spT (.lf 10556215 10556215) (.lf 13079892 13079892))) (.spC (.spT (.lf 15619901 15619901) (.lf 16515310 17219077)) (.spT (.lf 15603568 15603568) (.lf 16499190 17202956)))) (.spT (.spC (.spT (.lf 10540925 10540925) (.lf 13064121 13064121)) (.spT (.lf 10525703 10525703) (.lf 13048423 13048423))) (.spC (.spT (.lf 15587316 15587316) (.lf 16482991 17188910)) (.spT (.lf 15571143 15571143) (.lf 16466902 17172821))))) (.spC (.spT (.lf 21921524 21921524) (.lf 23909474 24951641)) (.spT (.lf 21886611 21886611) (.lf 23862912 24905079)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423216331996377353106388328382464, 0, true⟩ ⟨6277101735386680763835789423216641481387174451457053163520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10510549 10510549) (.lf 13032798 13032798)) (.spT (.lf 10495460 10495460) (.lf 13017246 13017246))) (.spC (.spT (.lf 15555048 15555048) (.lf 16451381 17155303)) (.spT (.lf 15539032 15539032) (.lf 16435331 17139253)))) (.spT (.spC (.spT (.lf 10480438 10480438) (.lf 13001766 13001766)) (.spT (.lf 10465482 10465482) (.lf 12986358 12986358))) (.spC (.spT (.lf 15523094 15523094) (.lf 16419155 17125191)) (.spT (.lf 15507233 15507233) (.lf 16403136 17101163))))) (.spC (.spT (.lf 21852073 21852073) (.lf 23828620 24861873)) (.spT (.lf 21817906 21817906) (.lf 23805418 24838671)))) (.spT (.spC (.spT (.spC (.spT (.lf 10450592 10450592) (.lf 12971020 12971020)) (.spT (.lf 10435766 10435766) (.lf 12955754 12955754))) (.spC (.spT (.lf 15491449 15491449) (.lf 16387165 17085681)) (.spT (.lf 15475741 15475741) (.lf 16371185 17069701)))) (.spT (.spC (.spT (.lf 10421005 10421005) (.lf 12940557 12940557)) (.spT (.lf 10406308 10406308) (.lf 12925430 12925430))) (.spC (.spT (.lf 15460109 15460109) (.lf 16355033 17053320)) (.spT (.lf 15444553 15444553) (.lf 16347059 17037372))))) (.spC (.spT (.lf 21784104 21784104) (.lf 23770417 24802900)) (.spT (.lf 21750663 21750663) (.lf 23724171 24756654))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10391675 10391675) (.lf 12910373 12910373)) (.spT (.lf 10377105 10377105) (.lf 12895385 12895385))) (.spC (.spT (.lf 15429071 15429071) (.lf 16328181 17017491)) (.spT (.lf 15413664 15413664) (.lf 16312244 17001554)))) (.spT (.spC (.spT (.lf 10362598 10362598) (.lf 12880465 12880465)) (.spT (.lf 10348154 10348154) (.lf 12865613 12865613))) (.spC (.spT (.lf 15398331 15398331) (.lf 16301068 16983457)) (.spT (.lf 15383072 15383072) (.lf 16285180 16967569))))) (.spC (.spT (.lf 21717579 21717579) (.lf 23697394 24721185)) (.spT (.lf 21684847 21684847) (.lf 23674207 24697998)))) (.spT (.spC (.spT (.spC (.spT (.lf 10333772 10333772) (.lf 12850829 12850829)) (.spT (.lf 10319452 10319452) (.lf 12836111 12836111))) (.spC (.spT (.lf 15367885 15367885) (.lf 16272438 16957173)) (.spT (.lf 15352771 15352771) (.lf 16256563 16941297)))) (.spT (.spC (.spT (.lf 10305193 10305193) (.lf 12821461 12821461)) (.spT (.lf 10290995 10290995) (.lf 12806877 12806877))) (.spC (.spT (.lf 15337729 15337729) (.lf 16235816 16921476)) (.spT (.lf 15322759 15322759) (.lf 16227885 16905613))))) (.spC (.spT (.lf 21652462 21652462) (.lf 23628036 24656011)) (.spT (.lf 21620421 21620421) (.lf 23604917 24621332)))))) = true) :=
  ⟨c4_B0d_sub_91, c4_B0d_sub_92, c4_B0d_sub_93⟩
