-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:41:03.279695+00:00
-- url     : https://prove2.me/submissions/ffbae727-4323-4033-a8a6-07c0a913899d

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

private theorem c4_B1a_sub_38_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10221204 10221204) (.lf 11055853 11793717)) (.spT (.lf 10203905 10203905) (.lf 11034323 11772187))) (.lf 16252082 16252082)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10186685 10186685) (.lf 11018143 11755176)) (.spT (.lf 10169542 10169542) (.lf 11002027 11739060))) (.lf 16221863 16221863)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21083712 21083712) (.lf 22710618 24284708)) (.spT (.lf 21056870 21056870) (.lf 22677416 24251506))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10152476 10152476) (.lf 10986901 11724799)) (.spT (.lf 10135487 10135487) (.lf 10970823 11703361))) (.lf 16191944 16191944)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10118574 10118574) (.lf 10954822 11687753)) (.spT (.lf 10101737 10101737) (.lf 10938783 11671714))) (.lf 16162322 16162322)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩ ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21030321 21030321) (.lf 22655226 24221972)) (.spT (.lf 21004063 21004063) (.lf 22633145 24199891))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10084975 10084975) (.lf 10928103 11655746)) (.spT (.lf 10068287 10068287) (.lf 10917431 11634402))) (.lf 16132993 16132993)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10051673 10051673) (.lf 10896152 11617738)) (.spT (.lf 10035133 10035133) (.lf 10880183 11601770))) (.lf 16103953 16103953)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩ ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20978091 20978091) (.lf 22603906 24171905)) (.spT (.lf 20952401 20952401) (.lf 22581821 24149820))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10018666 10018666) (.lf 10860379 11587438)) (.spT (.lf 10002272 10002272) (.lf 10849804 11571576))) (.lf 16075198 16075198)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9985950 9985950) (.lf 10833877 11550765)) (.spT (.lf 9969699 9969699) (.lf 10818054 11534941))) (.lf 16046724 16046724)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_38_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20926989 20926989) (.lf 22559833 24115798)) (.spT (.lf 20901851 20901851) (.lf 22537813 24093778))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_38 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10221204 10221204) (.lf 11055853 11793717)) (.spT (.lf 10203905 10203905) (.lf 11034323 11772187))) (.lf 16252082 16252082)) (.spT (.spC (.spT (.lf 10186685 10186685) (.lf 11018143 11755176)) (.spT (.lf 10169542 10169542) (.lf 11002027 11739060))) (.lf 16221863 16221863))) (.spC (.spT (.lf 21083712 21083712) (.lf 22710618 24284708)) (.spT (.lf 21056870 21056870) (.lf 22677416 24251506)))) (.spT (.spC (.spT (.spC (.spT (.lf 10152476 10152476) (.lf 10986901 11724799)) (.spT (.lf 10135487 10135487) (.lf 10970823 11703361))) (.lf 16191944 16191944)) (.spT (.spC (.spT (.lf 10118574 10118574) (.lf 10954822 11687753)) (.spT (.lf 10101737 10101737) (.lf 10938783 11671714))) (.lf 16162322 16162322))) (.spC (.spT (.lf 21030321 21030321) (.lf 22655226 24221972)) (.spT (.lf 21004063 21004063) (.lf 22633145 24199891))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10084975 10084975) (.lf 10928103 11655746)) (.spT (.lf 10068287 10068287) (.lf 10917431 11634402))) (.lf 16132993 16132993)) (.spT (.spC (.spT (.lf 10051673 10051673) (.lf 10896152 11617738)) (.spT (.lf 10035133 10035133) (.lf 10880183 11601770))) (.lf 16103953 16103953))) (.spC (.spT (.lf 20978091 20978091) (.lf 22603906 24171905)) (.spT (.lf 20952401 20952401) (.lf 22581821 24149820)))) (.spT (.spC (.spT (.spC (.spT (.lf 10018666 10018666) (.lf 10860379 11587438)) (.spT (.lf 10002272 10002272) (.lf 10849804 11571576))) (.lf 16075198 16075198)) (.spT (.spC (.spT (.lf 9985950 9985950) (.lf 10833877 11550765)) (.spT (.lf 9969699 9969699) (.lf 10818054 11534941))) (.lf 16046724 16046724))) (.spC (.spT (.lf 20926989 20926989) (.lf 22559833 24115798)) (.spT (.lf 20901851 20901851) (.lf 22537813 24093778)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209794125544877191811517382656, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209774782731763357744722083840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209765111325206440711324434432, 0, true⟩) (by decide +kernel) c4_B1a_sub_38_p0 c4_B1a_sub_38_p1) c4_B1a_sub_38_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209784454138320274778119733248, 0, true⟩) (by decide +kernel) c4_B1a_sub_38_p3 c4_B1a_sub_38_p4) c4_B1a_sub_38_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209813468357991025878312681472, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209803796951434108844915032064, 0, true⟩) (by decide +kernel) c4_B1a_sub_38_p6 c4_B1a_sub_38_p7) c4_B1a_sub_38_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209823139764547942911710330880, 0, true⟩) (by decide +kernel) c4_B1a_sub_38_p9 c4_B1a_sub_38_p10) c4_B1a_sub_38_p11)))

private theorem c4_B1a_sub_39_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9953520 9953520) (.lf 10803363 11517901)) (.spT (.lf 9937411 9937411) (.lf 10787569 11502107))) (.lf 16018527 16018527)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9921373 9921373) (.lf 10771733 11486593)) (.spT (.lf 9905404 9905404) (.lf 10761224 11470829))) (.lf 15990604 15990604)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20876984 20876984) (.lf 22518165 24067705)) (.spT (.lf 20852384 20852384) (.lf 22496206 24045747))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9889505 9889505) (.lf 10746161 11454718)) (.spT (.lf 9873674 9873674) (.lf 10730435 11438992))) (.lf 15962951 15962951)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9857912 9857912) (.lf 10714771 11423636)) (.spT (.lf 9842218 9842218) (.lf 10704307 11407940))) (.lf 15935565 15935565)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩ ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20828048 20828048) (.lf 22477846 24026367)) (.spT (.lf 20803972 20803972) (.lf 22455884 24004406))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9826592 9826592) (.lf 10683481 11388409)) (.spT (.lf 9811033 9811033) (.lf 10673038 11377965))) (.lf 15908442 15908442)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9795540 9795540) (.lf 10657450 11356421)) (.spT (.lf 9780114 9780114) (.lf 10636614 11346004))) (.lf 15881578 15881578)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩ ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20780152 20780152) (.lf 22434147 23970707)) (.spT (.lf 20756585 20756585) (.lf 22412249 23948809))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9764753 9764753) (.lf 10622204 11324022)) (.spT (.lf 9749458 9749458) (.lf 10611861 11313679))) (.lf 15854970 15854970)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9734228 9734228) (.lf 10601437 11293250)) (.spT (.lf 9719062 9719062) (.lf 10585953 11282927))) (.lf 15828615 15828615)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_39_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20733268 20733268) (.lf 22390373 23930849)) (.spT (.lf 20710198 20710198) (.lf 22379445 23908994))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_39 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9953520 9953520) (.lf 10803363 11517901)) (.spT (.lf 9937411 9937411) (.lf 10787569 11502107))) (.lf 16018527 16018527)) (.spT (.spC (.spT (.lf 9921373 9921373) (.lf 10771733 11486593)) (.spT (.lf 9905404 9905404) (.lf 10761224 11470829))) (.lf 15990604 15990604))) (.spC (.spT (.lf 20876984 20876984) (.lf 22518165 24067705)) (.spT (.lf 20852384 20852384) (.lf 22496206 24045747)))) (.spT (.spC (.spT (.spC (.spT (.lf 9889505 9889505) (.lf 10746161 11454718)) (.spT (.lf 9873674 9873674) (.lf 10730435 11438992))) (.lf 15962951 15962951)) (.spT (.spC (.spT (.lf 9857912 9857912) (.lf 10714771 11423636)) (.spT (.lf 9842218 9842218) (.lf 10704307 11407940))) (.lf 15935565 15935565))) (.spC (.spT (.lf 20828048 20828048) (.lf 22477846 24026367)) (.spT (.lf 20803972 20803972) (.lf 22455884 24004406))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9826592 9826592) (.lf 10683481 11388409)) (.spT (.lf 9811033 9811033) (.lf 10673038 11377965))) (.lf 15908442 15908442)) (.spT (.spC (.spT (.lf 9795540 9795540) (.lf 10657450 11356421)) (.spT (.lf 9780114 9780114) (.lf 10636614 11346004))) (.lf 15881578 15881578))) (.spC (.spT (.lf 20780152 20780152) (.lf 22434147 23970707)) (.spT (.lf 20756585 20756585) (.lf 22412249 23948809)))) (.spT (.spC (.spT (.spC (.spT (.lf 9764753 9764753) (.lf 10622204 11324022)) (.spT (.lf 9749458 9749458) (.lf 10611861 11313679))) (.lf 15854970 15854970)) (.spT (.spC (.spT (.lf 9734228 9734228) (.lf 10601437 11293250)) (.spT (.lf 9719062 9719062) (.lf 10585953 11282927))) (.lf 15828615 15828615))) (.spC (.spT (.lf 20733268 20733268) (.lf 22390373 23930849)) (.spT (.lf 20710198 20710198) (.lf 22379445 23908994)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209871496797332528078698577920, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209852153984218694011903279104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209842482577661776978505629696, 0, true⟩) (by decide +kernel) c4_B1a_sub_39_p0 c4_B1a_sub_39_p1) c4_B1a_sub_39_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209861825390775611045300928512, 0, true⟩) (by decide +kernel) c4_B1a_sub_39_p3 c4_B1a_sub_39_p4) c4_B1a_sub_39_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209890839610446362145493876736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209881168203889445112096227328, 0, true⟩) (by decide +kernel) c4_B1a_sub_39_p6 c4_B1a_sub_39_p7) c4_B1a_sub_39_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209900511017003279178891526144, 0, true⟩) (by decide +kernel) c4_B1a_sub_39_p9 c4_B1a_sub_39_p10) c4_B1a_sub_39_p11)))

private theorem c4_B1a_sub_40_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9703961 9703961) (.lf 10570347 11265851)) (.spT (.lf 9688923 9688923) (.lf 10554894 11250397))) (.lf 15802510 15802510)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9673949 9673949) (.lf 10544521 11237541)) (.spT (.lf 9659038 9659038) (.lf 10529097 11222117))) (.lf 15776651 15776651)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20687371 20687371) (.lf 22357290 23885925)) (.spT (.lf 20664784 20664784) (.lf 22335499 23864135))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9644189 9644189) (.lf 10513714 11204303)) (.spT (.lf 9629402 9629402) (.lf 10503447 11188902))) (.lf 15751035 15751035)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9614677 9614677) (.lf 10487995 11176534)) (.spT (.lf 9600014 9600014) (.lf 10477748 11161163))) (.lf 15725660 15725660)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩ ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20642434 20642434) (.lf 22324498 23847182)) (.spT (.lf 20620317 20620317) (.lf 22302760 23825444))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9585411 9585411) (.lf 10462859 11144205)) (.spT (.lf 9570870 9570870) (.lf 10452642 11133987))) (.lf 15700522 15700522)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9556388 9556388) (.lf 10433165 11112490)) (.spT (.lf 9541966 9541966) (.lf 10423006 11102332))) (.lf 15675617 15675617)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩ ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20598432 20598432) (.lf 22287553 23802716)) (.spT (.lf 20576775 20576775) (.lf 22265745 23770004))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9527604 9527604) (.lf 10407730 11088266)) (.spT (.lf 9513301 9513301) (.lf 10397596 11073065))) (.lf 15650944 15650944)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9499057 9499057) (.lf 10382055 11058258)) (.spT (.lf 9484871 9484871) (.lf 10371917 11043050))) (.lf 15626499 15626499)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_40_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 20555343 20555343) (.lf 22233220 23747555)) (.spT (.lf 20534133 20534133) (.lf 22211465 23725801))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_40 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9703961 9703961) (.lf 10570347 11265851)) (.spT (.lf 9688923 9688923) (.lf 10554894 11250397))) (.lf 15802510 15802510)) (.spT (.spC (.spT (.lf 9673949 9673949) (.lf 10544521 11237541)) (.spT (.lf 9659038 9659038) (.lf 10529097 11222117))) (.lf 15776651 15776651))) (.spC (.spT (.lf 20687371 20687371) (.lf 22357290 23885925)) (.spT (.lf 20664784 20664784) (.lf 22335499 23864135)))) (.spT (.spC (.spT (.spC (.spT (.lf 9644189 9644189) (.lf 10513714 11204303)) (.spT (.lf 9629402 9629402) (.lf 10503447 11188902))) (.lf 15751035 15751035)) (.spT (.spC (.spT (.lf 9614677 9614677) (.lf 10487995 11176534)) (.spT (.lf 9600014 9600014) (.lf 10477748 11161163))) (.lf 15725660 15725660))) (.spC (.spT (.lf 20642434 20642434) (.lf 22324498 23847182)) (.spT (.lf 20620317 20620317) (.lf 22302760 23825444))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9585411 9585411) (.lf 10462859 11144205)) (.spT (.lf 9570870 9570870) (.lf 10452642 11133987))) (.lf 15700522 15700522)) (.spT (.spC (.spT (.lf 9556388 9556388) (.lf 10433165 11112490)) (.spT (.lf 9541966 9541966) (.lf 10423006 11102332))) (.lf 15675617 15675617))) (.spC (.spT (.lf 20598432 20598432) (.lf 22287553 23802716)) (.spT (.lf 20576775 20576775) (.lf 22265745 23770004)))) (.spT (.spC (.spT (.spC (.spT (.lf 9527604 9527604) (.lf 10407730 11088266)) (.spT (.lf 9513301 9513301) (.lf 10397596 11073065))) (.lf 15650944 15650944)) (.spT (.spC (.spT (.lf 9499057 9499057) (.lf 10382055 11058258)) (.spT (.lf 9484871 9484871) (.lf 10371917 11043050))) (.lf 15626499 15626499))) (.spC (.spT (.lf 20555343 20555343) (.lf 22233220 23747555)) (.spT (.lf 20534133 20534133) (.lf 22211465 23725801)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209948868049787864345879773184, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209929525236674030279084474368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209919853830117113245686824960, 0, true⟩) (by decide +kernel) c4_B1a_sub_40_p0 c4_B1a_sub_40_p1) c4_B1a_sub_40_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209939196643230947312482123776, 0, true⟩) (by decide +kernel) c4_B1a_sub_40_p3 c4_B1a_sub_40_p4) c4_B1a_sub_40_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209968210862901698412675072000, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209958539456344781379277422592, 0, true⟩) (by decide +kernel) c4_B1a_sub_40_p6 c4_B1a_sub_40_p7) c4_B1a_sub_40_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209977882269458615446072721408, 0, true⟩) (by decide +kernel) c4_B1a_sub_40_p9 c4_B1a_sub_40_p10) c4_B1a_sub_40_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10221204 10221204) (.lf 11055853 11793717)) (.spT (.lf 10203905 10203905) (.lf 11034323 11772187))) (.lf 16252082 16252082)) (.spT (.spC (.spT (.lf 10186685 10186685) (.lf 11018143 11755176)) (.spT (.lf 10169542 10169542) (.lf 11002027 11739060))) (.lf 16221863 16221863))) (.spC (.spT (.lf 21083712 21083712) (.lf 22710618 24284708)) (.spT (.lf 21056870 21056870) (.lf 22677416 24251506)))) (.spT (.spC (.spT (.spC (.spT (.lf 10152476 10152476) (.lf 10986901 11724799)) (.spT (.lf 10135487 10135487) (.lf 10970823 11703361))) (.lf 16191944 16191944)) (.spT (.spC (.spT (.lf 10118574 10118574) (.lf 10954822 11687753)) (.spT (.lf 10101737 10101737) (.lf 10938783 11671714))) (.lf 16162322 16162322))) (.spC (.spT (.lf 21030321 21030321) (.lf 22655226 24221972)) (.spT (.lf 21004063 21004063) (.lf 22633145 24199891))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10084975 10084975) (.lf 10928103 11655746)) (.spT (.lf 10068287 10068287) (.lf 10917431 11634402))) (.lf 16132993 16132993)) (.spT (.spC (.spT (.lf 10051673 10051673) (.lf 10896152 11617738)) (.spT (.lf 10035133 10035133) (.lf 10880183 11601770))) (.lf 16103953 16103953))) (.spC (.spT (.lf 20978091 20978091) (.lf 22603906 24171905)) (.spT (.lf 20952401 20952401) (.lf 22581821 24149820)))) (.spT (.spC (.spT (.spC (.spT (.lf 10018666 10018666) (.lf 10860379 11587438)) (.spT (.lf 10002272 10002272) (.lf 10849804 11571576))) (.lf 16075198 16075198)) (.spT (.spC (.spT (.lf 9985950 9985950) (.lf 10833877 11550765)) (.spT (.lf 9969699 9969699) (.lf 10818054 11534941))) (.lf 16046724 16046724))) (.spC (.spT (.lf 20926989 20926989) (.lf 22559833 24115798)) (.spT (.lf 20901851 20901851) (.lf 22537813 24093778)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209832811171104859945107980288, 0, true⟩ ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9953520 9953520) (.lf 10803363 11517901)) (.spT (.lf 9937411 9937411) (.lf 10787569 11502107))) (.lf 16018527 16018527)) (.spT (.spC (.spT (.lf 9921373 9921373) (.lf 10771733 11486593)) (.spT (.lf 9905404 9905404) (.lf 10761224 11470829))) (.lf 15990604 15990604))) (.spC (.spT (.lf 20876984 20876984) (.lf 22518165 24067705)) (.spT (.lf 20852384 20852384) (.lf 22496206 24045747)))) (.spT (.spC (.spT (.spC (.spT (.lf 9889505 9889505) (.lf 10746161 11454718)) (.spT (.lf 9873674 9873674) (.lf 10730435 11438992))) (.lf 15962951 15962951)) (.spT (.spC (.spT (.lf 9857912 9857912) (.lf 10714771 11423636)) (.spT (.lf 9842218 9842218) (.lf 10704307 11407940))) (.lf 15935565 15935565))) (.spC (.spT (.lf 20828048 20828048) (.lf 22477846 24026367)) (.spT (.lf 20803972 20803972) (.lf 22455884 24004406))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9826592 9826592) (.lf 10683481 11388409)) (.spT (.lf 9811033 9811033) (.lf 10673038 11377965))) (.lf 15908442 15908442)) (.spT (.spC (.spT (.lf 9795540 9795540) (.lf 10657450 11356421)) (.spT (.lf 9780114 9780114) (.lf 10636614 11346004))) (.lf 15881578 15881578))) (.spC (.spT (.lf 20780152 20780152) (.lf 22434147 23970707)) (.spT (.lf 20756585 20756585) (.lf 22412249 23948809)))) (.spT (.spC (.spT (.spC (.spT (.lf 9764753 9764753) (.lf 10622204 11324022)) (.spT (.lf 9749458 9749458) (.lf 10611861 11313679))) (.lf 15854970 15854970)) (.spT (.spC (.spT (.lf 9734228 9734228) (.lf 10601437 11293250)) (.spT (.lf 9719062 9719062) (.lf 10585953 11282927))) (.lf 15828615 15828615))) (.spC (.spT (.lf 20733268 20733268) (.lf 22390373 23930849)) (.spT (.lf 20710198 20710198) (.lf 22379445 23908994)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209910182423560196212289175552, 0, true⟩ ⟨6277101735386680763835789423209987553676015532479470370816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9703961 9703961) (.lf 10570347 11265851)) (.spT (.lf 9688923 9688923) (.lf 10554894 11250397))) (.lf 15802510 15802510)) (.spT (.spC (.spT (.lf 9673949 9673949) (.lf 10544521 11237541)) (.spT (.lf 9659038 9659038) (.lf 10529097 11222117))) (.lf 15776651 15776651))) (.spC (.spT (.lf 20687371 20687371) (.lf 22357290 23885925)) (.spT (.lf 20664784 20664784) (.lf 22335499 23864135)))) (.spT (.spC (.spT (.spC (.spT (.lf 9644189 9644189) (.lf 10513714 11204303)) (.spT (.lf 9629402 9629402) (.lf 10503447 11188902))) (.lf 15751035 15751035)) (.spT (.spC (.spT (.lf 9614677 9614677) (.lf 10487995 11176534)) (.spT (.lf 9600014 9600014) (.lf 10477748 11161163))) (.lf 15725660 15725660))) (.spC (.spT (.lf 20642434 20642434) (.lf 22324498 23847182)) (.spT (.lf 20620317 20620317) (.lf 22302760 23825444))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9585411 9585411) (.lf 10462859 11144205)) (.spT (.lf 9570870 9570870) (.lf 10452642 11133987))) (.lf 15700522 15700522)) (.spT (.spC (.spT (.lf 9556388 9556388) (.lf 10433165 11112490)) (.spT (.lf 9541966 9541966) (.lf 10423006 11102332))) (.lf 15675617 15675617))) (.spC (.spT (.lf 20598432 20598432) (.lf 22287553 23802716)) (.spT (.lf 20576775 20576775) (.lf 22265745 23770004)))) (.spT (.spC (.spT (.spC (.spT (.lf 9527604 9527604) (.lf 10407730 11088266)) (.spT (.lf 9513301 9513301) (.lf 10397596 11073065))) (.lf 15650944 15650944)) (.spT (.spC (.spT (.lf 9499057 9499057) (.lf 10382055 11058258)) (.spT (.lf 9484871 9484871) (.lf 10371917 11043050))) (.lf 15626499 15626499))) (.spC (.spT (.lf 20555343 20555343) (.lf 22233220 23747555)) (.spT (.lf 20534133 20534133) (.lf 22211465 23725801)))))) = true) :=
  ⟨c4_B1a_sub_38, c4_B1a_sub_39, c4_B1a_sub_40⟩
