-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0d_P05_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:36:37.179305+00:00
-- url     : https://prove2.me/submissions/20bc0a92-e2c0-4810-b8d3-026aedc8b823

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

private theorem c4_B0d_sub_88_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11977972 11977972) (.lf 12972303 13541542)) (.spT (.lf 11955795 11955795) (.lf 12953337 13522577))) (.lf 18420829 18420829)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11933736 11933736) (.lf 12928050 13502755)) (.spT (.lf 11911792 11911792) (.lf 12902849 13471254))) (.lf 18371339 18371339)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23583996 23583996) (.lf 25574417 26737663)) (.spT (.lf 23530211 23530211) (.lf 25524515 26687762))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11889963 11889963) (.lf 12883939 13453966)) (.spT (.lf 11868248 11868248) (.lf 12858812 13428839))) (.lf 18322413 18322413)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11846646 11846646) (.lf 12839967 13410327)) (.spT (.lf 11825157 11825157) (.lf 12814913 13385274))) (.lf 18274040 18274040)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩ ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23477070 23477070) (.lf 25462206 26624165)) (.spT (.lf 23424562 23424562) (.lf 25400163 26562122))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11803778 11803778) (.lf 12796085 13365359)) (.spT (.lf 11782511 11782511) (.lf 12771105 13340379))) (.lf 18226213 18226213)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11761353 11761353) (.lf 12752352 13321958)) (.spT (.lf 11740304 11740304) (.lf 12727445 13297051))) (.lf 18178923 18178923)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩ ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23372679 23372679) (.lf 25350364 26513684)) (.spT (.lf 23321409 23321409) (.lf 25300948 26464268))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11719363 11719363) (.lf 12713204 13278052)) (.spT (.lf 11698529 11698529) (.lf 12688374 13253222))) (.lf 18132161 18132161)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11677802 11677802) (.lf 12669805 13235001)) (.spT (.lf 11657180 11657180) (.lf 12645048 13210243))) (.lf 18085921 18085921)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_88_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23270744 23270744) (.lf 25251533 26401340)) (.spT (.lf 23220675 23220675) (.lf 25190063 26352165))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_88 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11977972 11977972) (.lf 12972303 13541542)) (.spT (.lf 11955795 11955795) (.lf 12953337 13522577))) (.lf 18420829 18420829)) (.spT (.spC (.spT (.lf 11933736 11933736) (.lf 12928050 13502755)) (.spT (.lf 11911792 11911792) (.lf 12902849 13471254))) (.lf 18371339 18371339))) (.spC (.spT (.lf 23583996 23583996) (.lf 25574417 26737663)) (.spT (.lf 23530211 23530211) (.lf 25524515 26687762)))) (.spT (.spC (.spT (.spC (.spT (.lf 11889963 11889963) (.lf 12883939 13453966)) (.spT (.lf 11868248 11868248) (.lf 12858812 13428839))) (.lf 18322413 18322413)) (.spT (.spC (.spT (.lf 11846646 11846646) (.lf 12839967 13410327)) (.spT (.lf 11825157 11825157) (.lf 12814913 13385274))) (.lf 18274040 18274040))) (.spC (.spT (.lf 23477070 23477070) (.lf 25462206 26624165)) (.spT (.lf 23424562 23424562) (.lf 25400163 26562122))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11803778 11803778) (.lf 12796085 13365359)) (.spT (.lf 11782511 11782511) (.lf 12771105 13340379))) (.lf 18226213 18226213)) (.spT (.spC (.spT (.lf 11761353 11761353) (.lf 12752352 13321958)) (.spT (.lf 11740304 11740304) (.lf 12727445 13297051))) (.lf 18178923 18178923))) (.spC (.spT (.lf 23372679 23372679) (.lf 25350364 26513684)) (.spT (.lf 23321409 23321409) (.lf 25300948 26464268)))) (.spT (.spC (.spT (.spC (.spT (.lf 11719363 11719363) (.lf 12713204 13278052)) (.spT (.lf 11698529 11698529) (.lf 12688374 13253222))) (.lf 18132161 18132161)) (.spT (.spC (.spT (.lf 11677802 11677802) (.lf 12669805 13235001)) (.spT (.lf 11657180 11657180) (.lf 12645048 13210243))) (.lf 18085921 18085921))) (.spC (.spT (.lf 23270744 23270744) (.lf 25251533 26401340)) (.spT (.lf 23220675 23220675) (.lf 25190063 26352165)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214939313833157053579066867712, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214861942580701717311885672448, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214823256954474049178295074816, 0, true⟩) (by decide +kernel) c4_B0d_sub_88_p0 c4_B0d_sub_88_p1) c4_B0d_sub_88_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214900628206929385445476270080, 0, true⟩) (by decide +kernel) c4_B0d_sub_88_p3 c4_B0d_sub_88_p4) c4_B0d_sub_88_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215016685085612389846248062976, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423214977999459384721712657465344, 0, true⟩) (by decide +kernel) c4_B0d_sub_88_p6 c4_B0d_sub_88_p7) c4_B0d_sub_88_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215055370711840057979838660608, 0, true⟩) (by decide +kernel) c4_B0d_sub_88_p9 c4_B0d_sub_88_p10) c4_B0d_sub_88_p11)))

private theorem c4_B0d_sub_89_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11636663 11636663) (.lf 12625974 13192577)) (.spT (.lf 11616250 11616250) (.lf 12601290 13167892))) (.lf 18040193 18040193)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11595941 11595941) (.lf 12582831 13149780)) (.spT (.lf 11575733 11575733) (.lf 12564372 13131321))) (.lf 17994971 17994971)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23171193 23171193) (.lf 25132439 26288390)) (.spT (.lf 23122289 23122289) (.lf 25083353 26239304))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11555628 11555628) (.lf 12544011 13109943)) (.spT (.lf 11535623 11535623) (.lf 12525600 13085395))) (.lf 17950247 17950247)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11515719 11515719) (.lf 12507333 13061370)) (.spT (.lf 11495914 11495914) (.lf 12482856 13043013))) (.lf 17906013 17906013)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩ ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23073954 23073954) (.lf 25034385 26191602)) (.spT (.lf 23026180 23026180) (.lf 24985538 26142754))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11476208 11476208) (.lf 12464630 13024778)) (.spT (.lf 11456600 11456600) (.lf 12440213 13000361))) (.lf 17862262 17862262)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11437089 11437089) (.lf 12428124 12980049)) (.spT (.lf 11417675 11417675) (.lf 12409857 12967871))) (.lf 17818988 17818988)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩ ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22978959 22978959) (.lf 24936784 26093039)) (.spT (.lf 22932282 22932282) (.lf 24888127 26044382))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11398356 11398356) (.lf 12385757 12941500)) (.spT (.lf 11379133 11379133) (.lf 12361472 12923286))) (.lf 17776182 17776182)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11360004 11360004) (.lf 12348032 12902721)) (.spT (.lf 11340969 11340969) (.lf 12330032 12878721))) (.lf 17733839 17733839)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_89_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22886142 22886142) (.lf 24851741 26009327)) (.spT (.lf 22840530 22840530) (.lf 24803297 25948772))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_89 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11636663 11636663) (.lf 12625974 13192577)) (.spT (.lf 11616250 11616250) (.lf 12601290 13167892))) (.lf 18040193 18040193)) (.spT (.spC (.spT (.lf 11595941 11595941) (.lf 12582831 13149780)) (.spT (.lf 11575733 11575733) (.lf 12564372 13131321))) (.lf 17994971 17994971))) (.spC (.spT (.lf 23171193 23171193) (.lf 25132439 26288390)) (.spT (.lf 23122289 23122289) (.lf 25083353 26239304)))) (.spT (.spC (.spT (.spC (.spT (.lf 11555628 11555628) (.lf 12544011 13109943)) (.spT (.lf 11535623 11535623) (.lf 12525600 13085395))) (.lf 17950247 17950247)) (.spT (.spC (.spT (.lf 11515719 11515719) (.lf 12507333 13061370)) (.spT (.lf 11495914 11495914) (.lf 12482856 13043013))) (.lf 17906013 17906013))) (.spC (.spT (.lf 23073954 23073954) (.lf 25034385 26191602)) (.spT (.lf 23026180 23026180) (.lf 24985538 26142754))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11476208 11476208) (.lf 12464630 13024778)) (.spT (.lf 11456600 11456600) (.lf 12440213 13000361))) (.lf 17862262 17862262)) (.spT (.spC (.spT (.lf 11437089 11437089) (.lf 12428124 12980049)) (.spT (.lf 11417675 11417675) (.lf 12409857 12967871))) (.lf 17818988 17818988))) (.spC (.spT (.lf 22978959 22978959) (.lf 24936784 26093039)) (.spT (.lf 22932282 22932282) (.lf 24888127 26044382)))) (.spT (.spC (.spT (.spC (.spT (.lf 11398356 11398356) (.lf 12385757 12941500)) (.spT (.lf 11379133 11379133) (.lf 12361472 12923286))) (.lf 17776182 17776182)) (.spT (.spC (.spT (.lf 11360004 11360004) (.lf 12348032 12902721)) (.spT (.lf 11340969 11340969) (.lf 12330032 12878721))) (.lf 17733839 17733839))) (.spC (.spT (.lf 22886142 22886142) (.lf 24851741 26009327)) (.spT (.lf 22840530 22840530) (.lf 24803297 25948772)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215248798842978398647791648768, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215171427590523062380610453504, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215132741964295394247019855872, 0, true⟩) (by decide +kernel) c4_B0d_sub_89_p0 c4_B0d_sub_89_p1) c4_B0d_sub_89_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215210113216750730514201051136, 0, true⟩) (by decide +kernel) c4_B0d_sub_89_p3 c4_B0d_sub_89_p4) c4_B0d_sub_89_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215326170095433734914972844032, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215287484469206066781382246400, 0, true⟩) (by decide +kernel) c4_B0d_sub_89_p6 c4_B0d_sub_89_p7) c4_B0d_sub_89_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215364855721661403048563441664, 0, true⟩) (by decide +kernel) c4_B0d_sub_89_p9 c4_B0d_sub_89_p10) c4_B0d_sub_89_p11)))

private theorem c4_B0d_sub_90_p0 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11322028 11322028) (.lf 12322212 12873564)) (.spT (.lf 11303178 11303178) (.lf 12298285 12843656))) (.lf 17277732 18060224)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p1 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11284421 11284421) (.lf 12274289 12818650)) (.spT (.lf 11265754 11265754) (.lf 12262349 12806710))) (.lf 17244019 18019070)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p2 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22795440 22795440) (.lf 24748195 25895128)) (.spT (.lf 22750863 22750863) (.lf 24699811 25846744))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p3 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11247179 11247179) (.lf 12236205 12781940)) (.spT (.lf 11228692 11228692) (.lf 12224302 12758134))) (.lf 17190516 17966224)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p4 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11210296 11210296) (.lf 12206418 12745267)) (.spT (.lf 11191987 11191987) (.lf 12188608 12721520))) (.lf 17148669 17916932)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p5 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩ ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22706792 22706792) (.lf 24663736 25797505)) (.spT (.lf 22663221 22663221) (.lf 24627607 25749333))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p6 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11173767 11173767) (.lf 12170733 12707082)) (.spT (.lf 11155634 11155634) (.lf 12152965 12683392))) (.lf 17106855 17866136)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p7 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11137588 11137588) (.lf 12135169 12665875)) (.spT (.lf 11119627 11119627) (.lf 12117445 12648150))) (.lf 17093709 17852711)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p8 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩ ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22620141 22620141) (.lf 24579623 25702819)) (.spT (.lf 22577546 22577546) (.lf 24543635 25666831))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p9 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11101753 11101753) (.lf 12099657 12629122)) (.spT (.lf 11083963 11083963) (.lf 12081976 12611441))) (.lf 17051988 17809193)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p10 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11066257 11066257) (.lf 12064266 12592778)) (.spT (.lf 11048635 11048635) (.lf 12046628 12569261))) (.lf 17010398 17760215)) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0d_sub_90_p11 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22535430 22535430) (.lf 24495698 25620348)) (.spT (.lf 22493785 22493785) (.lf 24459851 25572552))) = true :=
  (evalC4Tree_of_params p_fn4_B0d_s1_0 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0d_sub_90 :
    evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11322028 11322028) (.lf 12322212 12873564)) (.spT (.lf 11303178 11303178) (.lf 12298285 12843656))) (.lf 17277732 18060224)) (.spT (.spC (.spT (.lf 11284421 11284421) (.lf 12274289 12818650)) (.spT (.lf 11265754 11265754) (.lf 12262349 12806710))) (.lf 17244019 18019070))) (.spC (.spT (.lf 22795440 22795440) (.lf 24748195 25895128)) (.spT (.lf 22750863 22750863) (.lf 24699811 25846744)))) (.spT (.spC (.spT (.spC (.spT (.lf 11247179 11247179) (.lf 12236205 12781940)) (.spT (.lf 11228692 11228692) (.lf 12224302 12758134))) (.lf 17190516 17966224)) (.spT (.spC (.spT (.lf 11210296 11210296) (.lf 12206418 12745267)) (.spT (.lf 11191987 11191987) (.lf 12188608 12721520))) (.lf 17148669 17916932))) (.spC (.spT (.lf 22706792 22706792) (.lf 24663736 25797505)) (.spT (.lf 22663221 22663221) (.lf 24627607 25749333))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11173767 11173767) (.lf 12170733 12707082)) (.spT (.lf 11155634 11155634) (.lf 12152965 12683392))) (.lf 17106855 17866136)) (.spT (.spC (.spT (.lf 11137588 11137588) (.lf 12135169 12665875)) (.spT (.lf 11119627 11119627) (.lf 12117445 12648150))) (.lf 17093709 17852711))) (.spC (.spT (.lf 22620141 22620141) (.lf 24579623 25702819)) (.spT (.lf 22577546 22577546) (.lf 24543635 25666831)))) (.spT (.spC (.spT (.spC (.spT (.lf 11101753 11101753) (.lf 12099657 12629122)) (.spT (.lf 11083963 11083963) (.lf 12081976 12611441))) (.lf 17051988 17809193)) (.spT (.spC (.spT (.lf 11066257 11066257) (.lf 12064266 12592778)) (.spT (.lf 11048635 11048635) (.lf 12046628 12569261))) (.lf 17010398 17760215))) (.spC (.spT (.lf 22535430 22535430) (.lf 24495698 25620348)) (.spT (.lf 22493785 22493785) (.lf 24459851 25572552)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215558283852799743716516429824, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215480912600344407449335234560, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215442226974116739315744636928, 0, true⟩) (by decide +kernel) c4_B0d_sub_90_p0 c4_B0d_sub_90_p1) c4_B0d_sub_90_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215519598226572075582925832192, 0, true⟩) (by decide +kernel) c4_B0d_sub_90_p3 c4_B0d_sub_90_p4) c4_B0d_sub_90_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215635655105255079983697625088, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215596969479027411850107027456, 0, true⟩) (by decide +kernel) c4_B0d_sub_90_p6 c4_B0d_sub_90_p7) c4_B0d_sub_90_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423215674340731482748117288222720, 0, true⟩) (by decide +kernel) c4_B0d_sub_90_p9 c4_B0d_sub_90_p10) c4_B0d_sub_90_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423214784571328246381044704477184, 0, true⟩ ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11977972 11977972) (.lf 12972303 13541542)) (.spT (.lf 11955795 11955795) (.lf 12953337 13522577))) (.lf 18420829 18420829)) (.spT (.spC (.spT (.lf 11933736 11933736) (.lf 12928050 13502755)) (.spT (.lf 11911792 11911792) (.lf 12902849 13471254))) (.lf 18371339 18371339))) (.spC (.spT (.lf 23583996 23583996) (.lf 25574417 26737663)) (.spT (.lf 23530211 23530211) (.lf 25524515 26687762)))) (.spT (.spC (.spT (.spC (.spT (.lf 11889963 11889963) (.lf 12883939 13453966)) (.spT (.lf 11868248 11868248) (.lf 12858812 13428839))) (.lf 18322413 18322413)) (.spT (.spC (.spT (.lf 11846646 11846646) (.lf 12839967 13410327)) (.spT (.lf 11825157 11825157) (.lf 12814913 13385274))) (.lf 18274040 18274040))) (.spC (.spT (.lf 23477070 23477070) (.lf 25462206 26624165)) (.spT (.lf 23424562 23424562) (.lf 25400163 26562122))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11803778 11803778) (.lf 12796085 13365359)) (.spT (.lf 11782511 11782511) (.lf 12771105 13340379))) (.lf 18226213 18226213)) (.spT (.spC (.spT (.lf 11761353 11761353) (.lf 12752352 13321958)) (.spT (.lf 11740304 11740304) (.lf 12727445 13297051))) (.lf 18178923 18178923))) (.spC (.spT (.lf 23372679 23372679) (.lf 25350364 26513684)) (.spT (.lf 23321409 23321409) (.lf 25300948 26464268)))) (.spT (.spC (.spT (.spC (.spT (.lf 11719363 11719363) (.lf 12713204 13278052)) (.spT (.lf 11698529 11698529) (.lf 12688374 13253222))) (.lf 18132161 18132161)) (.spT (.spC (.spT (.lf 11677802 11677802) (.lf 12669805 13235001)) (.spT (.lf 11657180 11657180) (.lf 12645048 13210243))) (.lf 18085921 18085921))) (.spC (.spT (.lf 23270744 23270744) (.lf 25251533 26401340)) (.spT (.lf 23220675 23220675) (.lf 25190063 26352165)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215094056338067726113429258240, 0, true⟩ ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11636663 11636663) (.lf 12625974 13192577)) (.spT (.lf 11616250 11616250) (.lf 12601290 13167892))) (.lf 18040193 18040193)) (.spT (.spC (.spT (.lf 11595941 11595941) (.lf 12582831 13149780)) (.spT (.lf 11575733 11575733) (.lf 12564372 13131321))) (.lf 17994971 17994971))) (.spC (.spT (.lf 23171193 23171193) (.lf 25132439 26288390)) (.spT (.lf 23122289 23122289) (.lf 25083353 26239304)))) (.spT (.spC (.spT (.spC (.spT (.lf 11555628 11555628) (.lf 12544011 13109943)) (.spT (.lf 11535623 11535623) (.lf 12525600 13085395))) (.lf 17950247 17950247)) (.spT (.spC (.spT (.lf 11515719 11515719) (.lf 12507333 13061370)) (.spT (.lf 11495914 11495914) (.lf 12482856 13043013))) (.lf 17906013 17906013))) (.spC (.spT (.lf 23073954 23073954) (.lf 25034385 26191602)) (.spT (.lf 23026180 23026180) (.lf 24985538 26142754))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11476208 11476208) (.lf 12464630 13024778)) (.spT (.lf 11456600 11456600) (.lf 12440213 13000361))) (.lf 17862262 17862262)) (.spT (.spC (.spT (.lf 11437089 11437089) (.lf 12428124 12980049)) (.spT (.lf 11417675 11417675) (.lf 12409857 12967871))) (.lf 17818988 17818988))) (.spC (.spT (.lf 22978959 22978959) (.lf 24936784 26093039)) (.spT (.lf 22932282 22932282) (.lf 24888127 26044382)))) (.spT (.spC (.spT (.spC (.spT (.lf 11398356 11398356) (.lf 12385757 12941500)) (.spT (.lf 11379133 11379133) (.lf 12361472 12923286))) (.lf 17776182 17776182)) (.spT (.spC (.spT (.lf 11360004 11360004) (.lf 12348032 12902721)) (.spT (.lf 11340969 11340969) (.lf 12330032 12878721))) (.lf 17733839 17733839))) (.spC (.spT (.lf 22886142 22886142) (.lf 24851741 26009327)) (.spT (.lf 22840530 22840530) (.lf 24803297 25948772)))))) = true) ∧
    (evalC4Tree fn4_B0d_s1_0 ⟨6277101735386680763835789423215403541347889071182154039296, 0, true⟩ ⟨6277101735386680763835789423215713026357710416250878820352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11322028 11322028) (.lf 12322212 12873564)) (.spT (.lf 11303178 11303178) (.lf 12298285 12843656))) (.lf 17277732 18060224)) (.spT (.spC (.spT (.lf 11284421 11284421) (.lf 12274289 12818650)) (.spT (.lf 11265754 11265754) (.lf 12262349 12806710))) (.lf 17244019 18019070))) (.spC (.spT (.lf 22795440 22795440) (.lf 24748195 25895128)) (.spT (.lf 22750863 22750863) (.lf 24699811 25846744)))) (.spT (.spC (.spT (.spC (.spT (.lf 11247179 11247179) (.lf 12236205 12781940)) (.spT (.lf 11228692 11228692) (.lf 12224302 12758134))) (.lf 17190516 17966224)) (.spT (.spC (.spT (.lf 11210296 11210296) (.lf 12206418 12745267)) (.spT (.lf 11191987 11191987) (.lf 12188608 12721520))) (.lf 17148669 17916932))) (.spC (.spT (.lf 22706792 22706792) (.lf 24663736 25797505)) (.spT (.lf 22663221 22663221) (.lf 24627607 25749333))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11173767 11173767) (.lf 12170733 12707082)) (.spT (.lf 11155634 11155634) (.lf 12152965 12683392))) (.lf 17106855 17866136)) (.spT (.spC (.spT (.lf 11137588 11137588) (.lf 12135169 12665875)) (.spT (.lf 11119627 11119627) (.lf 12117445 12648150))) (.lf 17093709 17852711))) (.spC (.spT (.lf 22620141 22620141) (.lf 24579623 25702819)) (.spT (.lf 22577546 22577546) (.lf 24543635 25666831)))) (.spT (.spC (.spT (.spC (.spT (.lf 11101753 11101753) (.lf 12099657 12629122)) (.spT (.lf 11083963 11083963) (.lf 12081976 12611441))) (.lf 17051988 17809193)) (.spT (.spC (.spT (.lf 11066257 11066257) (.lf 12064266 12592778)) (.spT (.lf 11048635 11048635) (.lf 12046628 12569261))) (.lf 17010398 17760215))) (.spC (.spT (.lf 22535430 22535430) (.lf 24495698 25620348)) (.spT (.lf 22493785 22493785) (.lf 24459851 25572552)))))) = true) :=
  ⟨c4_B0d_sub_88, c4_B0d_sub_89, c4_B0d_sub_90⟩
