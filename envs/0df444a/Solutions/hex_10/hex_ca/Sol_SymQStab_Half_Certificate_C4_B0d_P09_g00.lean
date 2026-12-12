-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P09_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:19:31.550648+00:00
-- url     : https://prove2.me/submissions/d532a6f3-e374-4474-83d0-40825839db83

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

private theorem c4_B0d_sub_154_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14708826 14708826) (.lf 15933098 16249761)) (.spT (.lf 14698533 14698533) (.lf 15925326 16234216))) (.lf 21690799 21690799)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14688288 14688288) (.lf 15909724 16226471)) (.spT (.lf 14678091 14678091) (.lf 15901964 16218710))) (.lf 21678563 21678563)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27280499 27280499) (.lf 29730116 30351319)) (.spT (.lf 27274867 27274867) (.lf 29730116 30336823))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14667941 14667941) (.lf 15894199 16203273)) (.spT (.lf 14657839 14657839) (.lf 15886442 16195516))) (.lf 21666549 21666549)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14647783 14647783) (.lf 15878662 16186386)) (.spT (.lf 14637774 14637774) (.lf 15870909 16178632))) (.lf 21654754 21654754)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩ ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27269481 27269481) (.lf 29730088 30336738)) (.spT (.lf 27264339 27264339) (.lf 29730088 30322250))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14627812 14627812) (.lf 15863140 16168306)) (.spT (.lf 14617896 14617896) (.lf 15855395 16160560))) (.lf 21643177 21643177)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14608027 14608027) (.lf 15839850 16145072)) (.spT (.lf 14598203 14598203) (.lf 15832112 16137334))) (.lf 21631815 21631815)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩ ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27259439 27259439) (.lf 29730066 30324853)) (.spT (.lf 27254780 27254780) (.lf 29744548 30324853))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14588426 14588426) (.lf 15824385 16129692)) (.spT (.lf 14578694 14578694) (.lf 15816651 16121957))) (.lf 21620669 21620669)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14569007 14569007) (.lf 15808856 16106492)) (.spT (.lf 14559366 14559366) (.lf 15801129 16098765))) (.lf 21609734 21609734)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_154_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27250360 27250360) (.lf 29730031 30339236)) (.spT (.lf 27246177 27246177) (.lf 29730031 30310287))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_154 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14708826 14708826) (.lf 15933098 16249761)) (.spT (.lf 14698533 14698533) (.lf 15925326 16234216))) (.lf 21690799 21690799)) (.spT (.spC (.spT (.lf 14688288 14688288) (.lf 15909724 16226471)) (.spT (.lf 14678091 14678091) (.lf 15901964 16218710))) (.lf 21678563 21678563))) (.spC (.spT (.lf 27280499 27280499) (.lf 29730116 30351319)) (.spT (.lf 27274867 27274867) (.lf 29730116 30336823)))) (.spT (.spC (.spT (.spC (.spT (.lf 14667941 14667941) (.lf 15894199 16203273)) (.spT (.lf 14657839 14657839) (.lf 15886442 16195516))) (.lf 21666549 21666549)) (.spT (.spC (.spT (.lf 14647783 14647783) (.lf 15878662 16186386)) (.spT (.lf 14637774 14637774) (.lf 15870909 16178632))) (.lf 21654754 21654754))) (.spC (.spT (.lf 27269481 27269481) (.lf 29730088 30336738)) (.spT (.lf 27264339 27264339) (.lf 29730088 30322250))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14627812 14627812) (.lf 15863140 16168306)) (.spT (.lf 14617896 14617896) (.lf 15855395 16160560))) (.lf 21643177 21643177)) (.spT (.spC (.spT (.lf 14608027 14608027) (.lf 15839850 16145072)) (.spT (.lf 14598203 14598203) (.lf 15832112 16137334))) (.lf 21631815 21631815))) (.spC (.spT (.lf 27259439 27259439) (.lf 29730066 30324853)) (.spT (.lf 27254780 27254780) (.lf 29744548 30324853)))) (.spT (.spC (.spT (.spC (.spT (.lf 14588426 14588426) (.lf 15824385 16129692)) (.spT (.lf 14578694 14578694) (.lf 15816651 16121957))) (.lf 21620669 21620669)) (.spT (.spC (.spT (.lf 14569007 14569007) (.lf 15808856 16106492)) (.spT (.lf 14559366 14559366) (.lf 15801129 16098765))) (.lf 21609734 21609734))) (.spC (.spT (.lf 27250360 27250360) (.lf 29730031 30339236)) (.spT (.lf 27246177 27246177) (.lf 29730031 30310287)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230258821819313634480943529984, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230104079314402961946581139456, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230026708061947625679399944192, 0, true⟩) (by decide +kernel) c4_B0d_sub_154_p0 c4_B0d_sub_154_p1) c4_B0d_sub_154_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230181450566858298213762334720, 0, true⟩) (by decide +kernel) c4_B0d_sub_154_p3 c4_B0d_sub_154_p4) c4_B0d_sub_154_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230413564324224307015305920512, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230336193071768970748124725248, 0, true⟩) (by decide +kernel) c4_B0d_sub_154_p6 c4_B0d_sub_154_p7) c4_B0d_sub_154_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230490935576679643282487115776, 0, true⟩) (by decide +kernel) c4_B0d_sub_154_p9 c4_B0d_sub_154_p10) c4_B0d_sub_154_p11)))

private theorem c4_B0d_sub_155_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14549769 14549769) (.lf 15790839 16087721)) (.spT (.lf 14540218 14540218) (.lf 15783114 16079995))) (.lf 21599011 21599011)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14530711 14530711) (.lf 15777741 16074615)) (.spT (.lf 14521249 14521249) (.lf 15770037 16066911))) (.lf 21588498 21588498)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27242230 27242230) (.lf 29744484 30312919)) (.spT (.lf 27238517 27238517) (.lf 29744484 30312919))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14511831 14511831) (.lf 15760002 16057050)) (.spT (.lf 14502457 14502457) (.lf 15744581 16041629))) (.lf 21578193 21578193)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14493127 14493127) (.lf 15741433 16036253)) (.spT (.lf 14483840 14483840) (.lf 15733758 16028578))) (.lf 21568095 21568095)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩ ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27235037 27235037) (.lf 29737612 30327457)) (.spT (.lf 27231788 27231788) (.lf 29737612 30327457))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14474598 14474598) (.lf 15732204 16023040)) (.spT (.lf 14465399 14465399) (.lf 15716863 16007699))) (.lf 21558202 21558202)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14456242 14456242) (.lf 15709192 16000054)) (.spT (.lf 14447129 14447129) (.lf 15701525 15992387))) (.lf 21548512 21548512)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩ ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27228769 27228769) (.lf 29744725 30322813)) (.spT (.lf 27225977 27225977) (.lf 29730180 30308268))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14438059 14438059) (.lf 15699816 15983176)) (.spT (.lf 14429032 14429032) (.lf 15692158 15975518))) (.lf 21539025 21539025)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14420047 14420047) (.lf 15684510 15965148)) (.spT (.lf 14411104 14411104) (.lf 15676856 15957493))) (.lf 21529739 21529739)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_155_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27223413 27223413) (.lf 29744739 30308229)) (.spT (.lf 27221073 27221073) (.lf 29744739 30308229))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_155 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14549769 14549769) (.lf 15790839 16087721)) (.spT (.lf 14540218 14540218) (.lf 15783114 16079995))) (.lf 21599011 21599011)) (.spT (.spC (.spT (.lf 14530711 14530711) (.lf 15777741 16074615)) (.spT (.lf 14521249 14521249) (.lf 15770037 16066911))) (.lf 21588498 21588498))) (.spC (.spT (.lf 27242230 27242230) (.lf 29744484 30312919)) (.spT (.lf 27238517 27238517) (.lf 29744484 30312919)))) (.spT (.spC (.spT (.spC (.spT (.lf 14511831 14511831) (.lf 15760002 16057050)) (.spT (.lf 14502457 14502457) (.lf 15744581 16041629))) (.lf 21578193 21578193)) (.spT (.spC (.spT (.lf 14493127 14493127) (.lf 15741433 16036253)) (.spT (.lf 14483840 14483840) (.lf 15733758 16028578))) (.lf 21568095 21568095))) (.spC (.spT (.lf 27235037 27235037) (.lf 29737612 30327457)) (.spT (.lf 27231788 27231788) (.lf 29737612 30327457))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14474598 14474598) (.lf 15732204 16023040)) (.spT (.lf 14465399 14465399) (.lf 15716863 16007699))) (.lf 21558202 21558202)) (.spT (.spC (.spT (.lf 14456242 14456242) (.lf 15709192 16000054)) (.spT (.lf 14447129 14447129) (.lf 15701525 15992387))) (.lf 21548512 21548512))) (.spC (.spT (.lf 27228769 27228769) (.lf 29744725 30322813)) (.spT (.lf 27225977 27225977) (.lf 29730180 30308268)))) (.spT (.spC (.spT (.spC (.spT (.lf 14438059 14438059) (.lf 15699816 15983176)) (.spT (.lf 14429032 14429032) (.lf 15692158 15975518))) (.lf 21539025 21539025)) (.spT (.spC (.spT (.lf 14420047 14420047) (.lf 15684510 15965148)) (.spT (.lf 14411104 14411104) (.lf 15676856 15957493))) (.lf 21529739 21529739))) (.spC (.spT (.lf 27223413 27223413) (.lf 29744739 30308229)) (.spT (.lf 27221073 27221073) (.lf 29744739 30308229)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230877791838956324618393092096, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230723049334045652084030701568, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230645678081590315816849506304, 0, true⟩) (by decide +kernel) c4_B0d_sub_155_p0 c4_B0d_sub_155_p1) c4_B0d_sub_155_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230800420586500988351211896832, 0, true⟩) (by decide +kernel) c4_B0d_sub_155_p3 c4_B0d_sub_155_p4) c4_B0d_sub_155_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231032534343866997152755482624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423230955163091411660885574287360, 0, true⟩) (by decide +kernel) c4_B0d_sub_155_p6 c4_B0d_sub_155_p7) c4_B0d_sub_155_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231109905596322333419936677888, 0, true⟩) (by decide +kernel) c4_B0d_sub_155_p9 c4_B0d_sub_155_p10) c4_B0d_sub_155_p11)))

private theorem c4_B0d_sub_156_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14402204 14402204) (.lf 15669216 15954812)) (.spT (.lf 14393345 14393345) (.lf 15661569 15947165))) (.lf 21520652 21520652)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14384529 14384529) (.lf 15653925 15931904)) (.spT (.lf 14375754 14375754) (.lf 15646281 15924261))) (.lf 21511763 21511763)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27218958 27218958) (.lf 29744739 30311001)) (.spT (.lf 27217065 27217065) (.lf 29759277 30311001))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14367020 14367020) (.lf 15635891 15920208)) (.spT (.lf 14358328 14358328) (.lf 15628260 15912577))) (.lf 21503071 21503071)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14349677 14349677) (.lf 15625467 15904960)) (.spT (.lf 14341067 14341067) (.lf 15617849 15897341))) (.lf 21494574 21494574)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩ ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27215393 27215393) (.lf 29759285 30310955)) (.spT (.lf 27213940 27213940) (.lf 29759285 30310955))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14332498 14332498) (.lf 15610226 15882184)) (.spT (.lf 14323969 14323969) (.lf 15602612 15874570))) (.lf 21486272 21486272)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14315481 14315481) (.lf 15587378 15869033)) (.spT (.lf 14307034 14307034) (.lf 15587378 15861422))) (.lf 21478162 21478162)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩ ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27212707 27212707) (.lf 29759285 30310901)) (.spT (.lf 27211690 27211690) (.lf 29773808 30325425))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14298626 14298626) (.lf 15579745 15855230)) (.spT (.lf 14290259 14290259) (.lf 15572142 15847627))) (.lf 21470244 21470244)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14281932 14281932) (.lf 15561755 15837249)) (.spT (.lf 14273644 14273644) (.lf 15561755 15829654))) (.lf 21462516 21462516)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_156_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27210889 27210889) (.lf 29773808 30328183)) (.spT (.lf 27210303 27210303) (.lf 29773808 30328183))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_156 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14402204 14402204) (.lf 15669216 15954812)) (.spT (.lf 14393345 14393345) (.lf 15661569 15947165))) (.lf 21520652 21520652)) (.spT (.spC (.spT (.lf 14384529 14384529) (.lf 15653925 15931904)) (.spT (.lf 14375754 14375754) (.lf 15646281 15924261))) (.lf 21511763 21511763))) (.spC (.spT (.lf 27218958 27218958) (.lf 29744739 30311001)) (.spT (.lf 27217065 27217065) (.lf 29759277 30311001)))) (.spT (.spC (.spT (.spC (.spT (.lf 14367020 14367020) (.lf 15635891 15920208)) (.spT (.lf 14358328 14358328) (.lf 15628260 15912577))) (.lf 21503071 21503071)) (.spT (.spC (.spT (.lf 14349677 14349677) (.lf 15625467 15904960)) (.spT (.lf 14341067 14341067) (.lf 15617849 15897341))) (.lf 21494574 21494574))) (.spC (.spT (.lf 27215393 27215393) (.lf 29759285 30310955)) (.spT (.lf 27213940 27213940) (.lf 29759285 30310955))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14332498 14332498) (.lf 15610226 15882184)) (.spT (.lf 14323969 14323969) (.lf 15602612 15874570))) (.lf 21486272 21486272)) (.spT (.spC (.spT (.lf 14315481 14315481) (.lf 15587378 15869033)) (.spT (.lf 14307034 14307034) (.lf 15587378 15861422))) (.lf 21478162 21478162))) (.spC (.spT (.lf 27212707 27212707) (.lf 29759285 30310901)) (.spT (.lf 27211690 27211690) (.lf 29773808 30325425)))) (.spT (.spC (.spT (.spC (.spT (.lf 14298626 14298626) (.lf 15579745 15855230)) (.spT (.lf 14290259 14290259) (.lf 15572142 15847627))) (.lf 21470244 21470244)) (.spT (.spC (.spT (.lf 14281932 14281932) (.lf 15561755 15837249)) (.spT (.lf 14273644 14273644) (.lf 15561755 15829654))) (.lf 21462516 21462516))) (.spC (.spT (.lf 27210889 27210889) (.lf 29773808 30328183)) (.spT (.lf 27210303 27210303) (.lf 29773808 30328183)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231496761858599014755842654208, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231342019353688342221480263680, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231264648101233005954299068416, 0, true⟩) (by decide +kernel) c4_B0d_sub_156_p0 c4_B0d_sub_156_p1) c4_B0d_sub_156_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231419390606143678488661458944, 0, true⟩) (by decide +kernel) c4_B0d_sub_156_p3 c4_B0d_sub_156_p4) c4_B0d_sub_156_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231651504363509687290205044736, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231574133111054351023023849472, 0, true⟩) (by decide +kernel) c4_B0d_sub_156_p6 c4_B0d_sub_156_p7) c4_B0d_sub_156_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231728875615965023557386240000, 0, true⟩) (by decide +kernel) c4_B0d_sub_156_p9 c4_B0d_sub_156_p10) c4_B0d_sub_156_p11)))

private theorem c4_B0d_sub_157_p0 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14265396 14265396) (.lf 15545690 15823400)) (.spT (.lf 14257187 14257187) (.lf 15545690 15815802))) (.lf 21454978 21454978)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p1 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14249018 14249018) (.lf 15538144 15808304)) (.spT (.lf 14240888 14240888) (.lf 15530553 15800713))) (.lf 21447627 21447627)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p2 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27209930 27209930) (.lf 29795195 30320470)) (.spT (.lf 27209770 27209770) (.lf 29795195 30320470))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p3 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14232796 14232796) (.lf 15524982 15790349)) (.spT (.lf 14224744 14224744) (.lf 15517412 15782779))) (.lf 21440462 21440462)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p4 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14216730 14216730) (.lf 15509847 15775238)) (.spT (.lf 14208755 14208755) (.lf 15502281 15767673))) (.lf 21433483 21433483)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p5 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩ ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27209820 27209820) (.lf 29795195 30323272)) (.spT (.lf 27210080 27210080) (.lf 29795195 30323272))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p6 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14200818 14200818) (.lf 15494711 15760178)) (.spT (.lf 14192919 14192919) (.lf 15487149 15752616))) (.lf 21426689 21426689)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p7 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14185059 14185059) (.lf 15479595 15747046)) (.spT (.lf 14177236 14177236) (.lf 15479595 15739488))) (.lf 21420077 21420077)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p8 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩ ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27210549 27210549) (.lf 29809757 30337782)) (.spT (.lf 27211225 27211225) (.lf 29809757 30337782))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p9 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14169452 14169452) (.lf 15472040 15728603)) (.spT (.lf 14161705 14161705) (.lf 15472040 15728603))) (.lf 21413648 21413648)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p10 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14153995 14153995) (.lf 15456934 15715480)) (.spT (.lf 14146323 14146323) (.lf 15456934 15707929))) (.lf 21407399 21407399)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_157_p11 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 27212107 27212107) (.lf 29809757 30337782)) (.spT (.lf 27213195 27213195) (.lf 29824313 30337782))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_157 :
    evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14265396 14265396) (.lf 15545690 15823400)) (.spT (.lf 14257187 14257187) (.lf 15545690 15815802))) (.lf 21454978 21454978)) (.spT (.spC (.spT (.lf 14249018 14249018) (.lf 15538144 15808304)) (.spT (.lf 14240888 14240888) (.lf 15530553 15800713))) (.lf 21447627 21447627))) (.spC (.spT (.lf 27209930 27209930) (.lf 29795195 30320470)) (.spT (.lf 27209770 27209770) (.lf 29795195 30320470)))) (.spT (.spC (.spT (.spC (.spT (.lf 14232796 14232796) (.lf 15524982 15790349)) (.spT (.lf 14224744 14224744) (.lf 15517412 15782779))) (.lf 21440462 21440462)) (.spT (.spC (.spT (.lf 14216730 14216730) (.lf 15509847 15775238)) (.spT (.lf 14208755 14208755) (.lf 15502281 15767673))) (.lf 21433483 21433483))) (.spC (.spT (.lf 27209820 27209820) (.lf 29795195 30323272)) (.spT (.lf 27210080 27210080) (.lf 29795195 30323272))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14200818 14200818) (.lf 15494711 15760178)) (.spT (.lf 14192919 14192919) (.lf 15487149 15752616))) (.lf 21426689 21426689)) (.spT (.spC (.spT (.lf 14185059 14185059) (.lf 15479595 15747046)) (.spT (.lf 14177236 14177236) (.lf 15479595 15739488))) (.lf 21420077 21420077))) (.spC (.spT (.lf 27210549 27210549) (.lf 29809757 30337782)) (.spT (.lf 27211225 27211225) (.lf 29809757 30337782)))) (.spT (.spC (.spT (.spC (.spT (.lf 14169452 14169452) (.lf 15472040 15728603)) (.spT (.lf 14161705 14161705) (.lf 15472040 15728603))) (.lf 21413648 21413648)) (.spT (.spC (.spT (.lf 14153995 14153995) (.lf 15456934 15715480)) (.spT (.lf 14146323 14146323) (.lf 15456934 15707929))) (.lf 21407399 21407399))) (.spC (.spT (.lf 27212107 27212107) (.lf 29809757 30337782)) (.spT (.lf 27213195 27213195) (.lf 29824313 30337782)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232115731878241704893292216320, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231960989373331032358929825792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423231883618120875696091748630528, 0, true⟩) (by decide +kernel) c4_B0d_sub_157_p0 c4_B0d_sub_157_p1) c4_B0d_sub_157_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232038360625786368626111021056, 0, true⟩) (by decide +kernel) c4_B0d_sub_157_p3 c4_B0d_sub_157_p4) c4_B0d_sub_157_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232270474383152377427654606848, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232193103130697041160473411584, 0, true⟩) (by decide +kernel) c4_B0d_sub_157_p6 c4_B0d_sub_157_p7) c4_B0d_sub_157_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423232347845635607713694835802112, 0, true⟩) (by decide +kernel) c4_B0d_sub_157_p9 c4_B0d_sub_157_p10) c4_B0d_sub_157_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423229949336809492289412218748928, 0, true⟩ ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14708826 14708826) (.lf 15933098 16249761)) (.spT (.lf 14698533 14698533) (.lf 15925326 16234216))) (.lf 21690799 21690799)) (.spT (.spC (.spT (.lf 14688288 14688288) (.lf 15909724 16226471)) (.spT (.lf 14678091 14678091) (.lf 15901964 16218710))) (.lf 21678563 21678563))) (.spC (.spT (.lf 27280499 27280499) (.lf 29730116 30351319)) (.spT (.lf 27274867 27274867) (.lf 29730116 30336823)))) (.spT (.spC (.spT (.spC (.spT (.lf 14667941 14667941) (.lf 15894199 16203273)) (.spT (.lf 14657839 14657839) (.lf 15886442 16195516))) (.lf 21666549 21666549)) (.spT (.spC (.spT (.lf 14647783 14647783) (.lf 15878662 16186386)) (.spT (.lf 14637774 14637774) (.lf 15870909 16178632))) (.lf 21654754 21654754))) (.spC (.spT (.lf 27269481 27269481) (.lf 29730088 30336738)) (.spT (.lf 27264339 27264339) (.lf 29730088 30322250))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14627812 14627812) (.lf 15863140 16168306)) (.spT (.lf 14617896 14617896) (.lf 15855395 16160560))) (.lf 21643177 21643177)) (.spT (.spC (.spT (.lf 14608027 14608027) (.lf 15839850 16145072)) (.spT (.lf 14598203 14598203) (.lf 15832112 16137334))) (.lf 21631815 21631815))) (.spC (.spT (.lf 27259439 27259439) (.lf 29730066 30324853)) (.spT (.lf 27254780 27254780) (.lf 29744548 30324853)))) (.spT (.spC (.spT (.spC (.spT (.lf 14588426 14588426) (.lf 15824385 16129692)) (.spT (.lf 14578694 14578694) (.lf 15816651 16121957))) (.lf 21620669 21620669)) (.spT (.spC (.spT (.lf 14569007 14569007) (.lf 15808856 16106492)) (.spT (.lf 14559366 14559366) (.lf 15801129 16098765))) (.lf 21609734 21609734))) (.spC (.spT (.lf 27250360 27250360) (.lf 29730031 30339236)) (.spT (.lf 27246177 27246177) (.lf 29730031 30310287)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423230568306829134979549668311040, 0, true⟩ ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14549769 14549769) (.lf 15790839 16087721)) (.spT (.lf 14540218 14540218) (.lf 15783114 16079995))) (.lf 21599011 21599011)) (.spT (.spC (.spT (.lf 14530711 14530711) (.lf 15777741 16074615)) (.spT (.lf 14521249 14521249) (.lf 15770037 16066911))) (.lf 21588498 21588498))) (.spC (.spT (.lf 27242230 27242230) (.lf 29744484 30312919)) (.spT (.lf 27238517 27238517) (.lf 29744484 30312919)))) (.spT (.spC (.spT (.spC (.spT (.lf 14511831 14511831) (.lf 15760002 16057050)) (.spT (.lf 14502457 14502457) (.lf 15744581 16041629))) (.lf 21578193 21578193)) (.spT (.spC (.spT (.lf 14493127 14493127) (.lf 15741433 16036253)) (.spT (.lf 14483840 14483840) (.lf 15733758 16028578))) (.lf 21568095 21568095))) (.spC (.spT (.lf 27235037 27235037) (.lf 29737612 30327457)) (.spT (.lf 27231788 27231788) (.lf 29737612 30327457))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14474598 14474598) (.lf 15732204 16023040)) (.spT (.lf 14465399 14465399) (.lf 15716863 16007699))) (.lf 21558202 21558202)) (.spT (.spC (.spT (.lf 14456242 14456242) (.lf 15709192 16000054)) (.spT (.lf 14447129 14447129) (.lf 15701525 15992387))) (.lf 21548512 21548512))) (.spC (.spT (.lf 27228769 27228769) (.lf 29744725 30322813)) (.spT (.lf 27225977 27225977) (.lf 29730180 30308268)))) (.spT (.spC (.spT (.spC (.spT (.lf 14438059 14438059) (.lf 15699816 15983176)) (.spT (.lf 14429032 14429032) (.lf 15692158 15975518))) (.lf 21539025 21539025)) (.spT (.spC (.spT (.lf 14420047 14420047) (.lf 15684510 15965148)) (.spT (.lf 14411104 14411104) (.lf 15676856 15957493))) (.lf 21529739 21529739))) (.spC (.spT (.lf 27223413 27223413) (.lf 29744739 30308229)) (.spT (.lf 27221073 27221073) (.lf 29744739 30308229)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231187276848777669687117873152, 0, true⟩ ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14402204 14402204) (.lf 15669216 15954812)) (.spT (.lf 14393345 14393345) (.lf 15661569 15947165))) (.lf 21520652 21520652)) (.spT (.spC (.spT (.lf 14384529 14384529) (.lf 15653925 15931904)) (.spT (.lf 14375754 14375754) (.lf 15646281 15924261))) (.lf 21511763 21511763))) (.spC (.spT (.lf 27218958 27218958) (.lf 29744739 30311001)) (.spT (.lf 27217065 27217065) (.lf 29759277 30311001)))) (.spT (.spC (.spT (.spC (.spT (.lf 14367020 14367020) (.lf 15635891 15920208)) (.spT (.lf 14358328 14358328) (.lf 15628260 15912577))) (.lf 21503071 21503071)) (.spT (.spC (.spT (.lf 14349677 14349677) (.lf 15625467 15904960)) (.spT (.lf 14341067 14341067) (.lf 15617849 15897341))) (.lf 21494574 21494574))) (.spC (.spT (.lf 27215393 27215393) (.lf 29759285 30310955)) (.spT (.lf 27213940 27213940) (.lf 29759285 30310955))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14332498 14332498) (.lf 15610226 15882184)) (.spT (.lf 14323969 14323969) (.lf 15602612 15874570))) (.lf 21486272 21486272)) (.spT (.spC (.spT (.lf 14315481 14315481) (.lf 15587378 15869033)) (.spT (.lf 14307034 14307034) (.lf 15587378 15861422))) (.lf 21478162 21478162))) (.spC (.spT (.lf 27212707 27212707) (.lf 29759285 30310901)) (.spT (.lf 27211690 27211690) (.lf 29773808 30325425)))) (.spT (.spC (.spT (.spC (.spT (.lf 14298626 14298626) (.lf 15579745 15855230)) (.spT (.lf 14290259 14290259) (.lf 15572142 15847627))) (.lf 21470244 21470244)) (.spT (.spC (.spT (.lf 14281932 14281932) (.lf 15561755 15837249)) (.spT (.lf 14273644 14273644) (.lf 15561755 15829654))) (.lf 21462516 21462516))) (.spC (.spT (.lf 27210889 27210889) (.lf 29773808 30328183)) (.spT (.lf 27210303 27210303) (.lf 29773808 30328183)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_3 ⟨6277101735386680763835789423231806246868420359824567435264, 0, true⟩ ⟨6277101735386680763835789423232425216888063049962016997376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14265396 14265396) (.lf 15545690 15823400)) (.spT (.lf 14257187 14257187) (.lf 15545690 15815802))) (.lf 21454978 21454978)) (.spT (.spC (.spT (.lf 14249018 14249018) (.lf 15538144 15808304)) (.spT (.lf 14240888 14240888) (.lf 15530553 15800713))) (.lf 21447627 21447627))) (.spC (.spT (.lf 27209930 27209930) (.lf 29795195 30320470)) (.spT (.lf 27209770 27209770) (.lf 29795195 30320470)))) (.spT (.spC (.spT (.spC (.spT (.lf 14232796 14232796) (.lf 15524982 15790349)) (.spT (.lf 14224744 14224744) (.lf 15517412 15782779))) (.lf 21440462 21440462)) (.spT (.spC (.spT (.lf 14216730 14216730) (.lf 15509847 15775238)) (.spT (.lf 14208755 14208755) (.lf 15502281 15767673))) (.lf 21433483 21433483))) (.spC (.spT (.lf 27209820 27209820) (.lf 29795195 30323272)) (.spT (.lf 27210080 27210080) (.lf 29795195 30323272))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14200818 14200818) (.lf 15494711 15760178)) (.spT (.lf 14192919 14192919) (.lf 15487149 15752616))) (.lf 21426689 21426689)) (.spT (.spC (.spT (.lf 14185059 14185059) (.lf 15479595 15747046)) (.spT (.lf 14177236 14177236) (.lf 15479595 15739488))) (.lf 21420077 21420077))) (.spC (.spT (.lf 27210549 27210549) (.lf 29809757 30337782)) (.spT (.lf 27211225 27211225) (.lf 29809757 30337782)))) (.spT (.spC (.spT (.spC (.spT (.lf 14169452 14169452) (.lf 15472040 15728603)) (.spT (.lf 14161705 14161705) (.lf 15472040 15728603))) (.lf 21413648 21413648)) (.spT (.spC (.spT (.lf 14153995 14153995) (.lf 15456934 15715480)) (.spT (.lf 14146323 14146323) (.lf 15456934 15707929))) (.lf 21407399 21407399))) (.spC (.spT (.lf 27212107 27212107) (.lf 29809757 30337782)) (.spT (.lf 27213195 27213195) (.lf 29824313 30337782)))))) = true) :=
  ⟨c4_B0d_sub_154, c4_B0d_sub_155, c4_B0d_sub_156, c4_B0d_sub_157⟩
