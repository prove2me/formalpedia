-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P02_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:46:55.418594+00:00
-- url     : https://prove2.me/submissions/feb8b17d-fb17-468e-8b08-47dec374a0a3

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

private theorem c4_B0a_sub_39_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14750430 14750430) (.lf 19223813 19223813)) (.spT (.lf 14676923 14676923) (.lf 19154261 19154261))) (.spC (.spT (.lf 23697195 23697195) (.lf 25850360 26011240)) (.spT (.lf 23631599 23631599) (.lf 25799821 25960702)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩ ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14604415 14604415) (.lf 19085696 19085696)) (.spT (.lf 14532884 14532884) (.lf 19018097 19018097))) (.spC (.spT (.lf 23566977 23566977) (.lf 25724493 25882898)) (.spT (.lf 23503310 23503310) (.lf 25661720 25820124)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩ ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 14462311 14462311) (.lf 18951444 18951444)) (.spT (.lf 14392677 14392677) (.lf 18885719 18885719))) (.spC (.spT (.lf 23440578 23440578) (.lf 25611646 25769205)) (.spT (.lf 23378761 23378761) (.lf 25549239 25706799)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 14323963 14323963) (.lf 18820903 18820903)) (.spT (.spC (.lf 14217392 14285275) (.lf 14217392 14285275)) (.lf 18756977 18756977))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩ ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23317842 23317842) (.lf 25486832 25644056)) (.spT (.lf 23257803 23257803) (.lf 25437199 25582014))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14155032 14214333) (.lf 14155032 14214333)) (.lf 18693925 18693925)) (.spT (.spC (.lf 14099793 14159157) (.lf 14099793 14159157)) (.lf 18631729 18631729))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩ ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23198626 23198626) (.lf 25370141 25526951)) (.spT (.lf 23140294 23140294) (.lf 25320639 25465073))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 14019234 14094653) (.lf 14041782 14041782)) (.lf 18570372 18570372)) (.spT (.spC (.lf 13971410 14023057) (.spT (.lf 12848308 12848308) (.lf 13950945 14002591))) (.lf 18509839 18509839))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩ ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23082790 23082790) (.lf 25271136 25427614)) (.spT (.lf 23026099 23026099) (.lf 25209619 25353794))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209184826931791418707465469952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12816050 12816050) (.lf 13920813 13973747)) (.spT (.lf 12783995 12783995) (.lf 13886877 13939810))) (.lf 18450113 18450113)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209184826931791418707465469952, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12752141 12752141) (.lf 13859780 13911689)) (.spT (.lf 12720485 12720485) (.lf 13825976 13877885))) (.lf 18391179 18391179)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩ ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22970205 22970205) (.lf 25148172 25304376)) (.spT (.lf 22915092 22915092) (.lf 25099198 25243159))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p12 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209204169744905252774260768768, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12689025 12689025) (.lf 13794875 13850334)) (.spT (.lf 12657760 12657760) (.lf 13761245 13816704))) (.lf 18333022 18333022)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p13 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209204169744905252774260768768, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12626689 12626689) (.lf 13730087 13784518)) (.spT (.lf 12595808 12595808) (.lf 13703323 13757754))) (.lf 18275628 18275628)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_39_p14 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22860745 22860745) (.lf 25048451 25200824)) (.spT (.lf 22807150 22807150) (.lf 24999528 25139670))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_39 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14750430 14750430) (.lf 19223813 19223813)) (.spT (.lf 14676923 14676923) (.lf 19154261 19154261))) (.spC (.spT (.lf 23697195 23697195) (.lf 25850360 26011240)) (.spT (.lf 23631599 23631599) (.lf 25799821 25960702)))) (.spT (.spC (.spT (.lf 14604415 14604415) (.lf 19085696 19085696)) (.spT (.lf 14532884 14532884) (.lf 19018097 19018097))) (.spC (.spT (.lf 23566977 23566977) (.lf 25724493 25882898)) (.spT (.lf 23503310 23503310) (.lf 25661720 25820124))))) (.spC (.spT (.spC (.spT (.lf 14462311 14462311) (.lf 18951444 18951444)) (.spT (.lf 14392677 14392677) (.lf 18885719 18885719))) (.spC (.spT (.lf 23440578 23440578) (.lf 25611646 25769205)) (.spT (.lf 23378761 23378761) (.lf 25549239 25706799)))) (.spT (.spC (.spT (.lf 14323963 14323963) (.lf 18820903 18820903)) (.spT (.spC (.lf 14217392 14285275) (.lf 14217392 14285275)) (.lf 18756977 18756977))) (.spC (.spT (.lf 23317842 23317842) (.lf 25486832 25644056)) (.spT (.lf 23257803 23257803) (.lf 25437199 25582014)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14155032 14214333) (.lf 14155032 14214333)) (.lf 18693925 18693925)) (.spT (.spC (.lf 14099793 14159157) (.lf 14099793 14159157)) (.lf 18631729 18631729))) (.spC (.spT (.lf 23198626 23198626) (.lf 25370141 25526951)) (.spT (.lf 23140294 23140294) (.lf 25320639 25465073)))) (.spT (.spC (.spT (.spC (.lf 14019234 14094653) (.lf 14041782 14041782)) (.lf 18570372 18570372)) (.spT (.spC (.lf 13971410 14023057) (.spT (.lf 12848308 12848308) (.lf 13950945 14002591))) (.lf 18509839 18509839))) (.spC (.spT (.lf 23082790 23082790) (.lf 25271136 25427614)) (.spT (.lf 23026099 23026099) (.lf 25209619 25353794))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12816050 12816050) (.lf 13920813 13973747)) (.spT (.lf 12783995 12783995) (.lf 13886877 13939810))) (.lf 18450113 18450113)) (.spT (.spC (.spT (.lf 12752141 12752141) (.lf 13859780 13911689)) (.spT (.lf 12720485 12720485) (.lf 13825976 13877885))) (.lf 18391179 18391179))) (.spC (.spT (.lf 22970205 22970205) (.lf 25148172 25304376)) (.spT (.lf 22915092 22915092) (.lf 25099198 25243159)))) (.spT (.spC (.spT (.spC (.spT (.lf 12689025 12689025) (.lf 13794875 13850334)) (.spT (.lf 12657760 12657760) (.lf 13761245 13816704))) (.lf 18333022 18333022)) (.spT (.spC (.spT (.lf 12626689 12626689) (.lf 13730087 13784518)) (.spT (.lf 12595808 12595808) (.lf 13703323 13757754))) (.lf 18275628 18275628))) (.spC (.spT (.lf 22860745 22860745) (.lf 25048451 25200824)) (.spT (.lf 22807150 22807150) (.lf 24999528 25139670))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209136469899006833540477222912, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209097784272779165406886625280, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209078441459665331340091326464, 0, true⟩) (by decide +kernel) c4_B0a_sub_39_p0 c4_B0a_sub_39_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209117127085892999473681924096, 0, true⟩) (by decide +kernel) c4_B0a_sub_39_p2 (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0a_sub_39_p3 c4_B0a_sub_39_p4))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209175155525234501674067820544, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209155812712120667607272521728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0a_sub_39_p5 c4_B0a_sub_39_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B0a_sub_39_p7 c4_B0a_sub_39_p8)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209194498338348335740863119360, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209184826931791418707465469952, 0, true⟩) (by decide +kernel) c4_B0a_sub_39_p9 c4_B0a_sub_39_p10) c4_B0a_sub_39_p11) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209204169744905252774260768768, 0, true⟩) (by decide +kernel) c4_B0a_sub_39_p12 c4_B0a_sub_39_p13) c4_B0a_sub_39_p14))))

private theorem c4_B0a_sub_40_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209223512558019086841056067584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12565117 12565117) (.lf 13671589 13727043)) (.spT (.lf 12534614 12534614) (.lf 13638277 13693730))) (.lf 18218981 18218981)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209223512558019086841056067584, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12504296 12504296) (.lf 13613835 13668241)) (.spT (.lf 12474163 12474163) (.lf 13580711 13635117))) (.lf 18163069 18163069)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22754293 22754293) (.lf 24950460 25105671)) (.spT (.lf 22702160 22702160) (.lf 24901871 25044935))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209242855371132920907851366400, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12444212 12444212) (.lf 13554205 13607703)) (.spT (.lf 12414442 12414442) (.lf 13521195 13574692))) (.lf 18107878 18107878)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209242855371132920907851366400, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12384851 12384851) (.lf 13494735 13549417)) (.spT (.lf 12355438 12355438) (.lf 13461853 13516535))) (.lf 18053393 18053393)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩ ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22650737 22650737) (.lf 24847933 24992859)) (.spT (.lf 22600011 22600011) (.lf 24811553 24956479))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209262198184246754974646665216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12326200 12326200) (.lf 13434738 13488611)) (.spT (.lf 12297137 12297137) (.lf 13408524 13462397))) (.lf 17999604 17999604)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209262198184246754974646665216, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12268247 12268247) (.lf 13382355 13435154)) (.spT (.lf 12239528 12239528) (.lf 13349699 13402498))) (.lf 17946496 17946496)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩ ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22549969 22549969) (.lf 24751224 24895952)) (.spT (.lf 22500599 22500599) (.lf 24702976 24847704))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209281540997360589041441964032, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12210979 12210979) (.lf 13322568 13371374)) (.spT (.lf 12182598 12182598) (.lf 13303043 13351849))) (.lf 17894057 17894057)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209281540997360589041441964032, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12154384 12154384) (.lf 13272715 13322714)) (.spT (.lf 12126335 12126335) (.lf 13240359 13290357))) (.lf 17842276 17842276)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_40_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22451889 22451889) (.lf 24673189 24803316)) (.spT (.lf 22403826 22403826) (.lf 24625046 24755173))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_40 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12565117 12565117) (.lf 13671589 13727043)) (.spT (.lf 12534614 12534614) (.lf 13638277 13693730))) (.lf 18218981 18218981)) (.spT (.spC (.spT (.lf 12504296 12504296) (.lf 13613835 13668241)) (.spT (.lf 12474163 12474163) (.lf 13580711 13635117))) (.lf 18163069 18163069))) (.spC (.spT (.lf 22754293 22754293) (.lf 24950460 25105671)) (.spT (.lf 22702160 22702160) (.lf 24901871 25044935)))) (.spT (.spC (.spT (.spC (.spT (.lf 12444212 12444212) (.lf 13554205 13607703)) (.spT (.lf 12414442 12414442) (.lf 13521195 13574692))) (.lf 18107878 18107878)) (.spT (.spC (.spT (.lf 12384851 12384851) (.lf 13494735 13549417)) (.spT (.lf 12355438 12355438) (.lf 13461853 13516535))) (.lf 18053393 18053393))) (.spC (.spT (.lf 22650737 22650737) (.lf 24847933 24992859)) (.spT (.lf 22600011 22600011) (.lf 24811553 24956479))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12326200 12326200) (.lf 13434738 13488611)) (.spT (.lf 12297137 12297137) (.lf 13408524 13462397))) (.lf 17999604 17999604)) (.spT (.spC (.spT (.lf 12268247 12268247) (.lf 13382355 13435154)) (.spT (.lf 12239528 12239528) (.lf 13349699 13402498))) (.lf 17946496 17946496))) (.spC (.spT (.lf 22549969 22549969) (.lf 24751224 24895952)) (.spT (.lf 22500599 22500599) (.lf 24702976 24847704)))) (.spT (.spC (.spT (.spC (.spT (.lf 12210979 12210979) (.lf 13322568 13371374)) (.spT (.lf 12182598 12182598) (.lf 13303043 13351849))) (.lf 17894057 17894057)) (.spT (.spC (.spT (.lf 12154384 12154384) (.lf 13272715 13322714)) (.spT (.lf 12126335 12126335) (.lf 13240359 13290357))) (.lf 17842276 17842276))) (.spC (.spT (.lf 22451889 22451889) (.lf 24673189 24803316)) (.spT (.lf 22403826 22403826) (.lf 24625046 24755173)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209252526777689837941249015808, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209233183964576003874453716992, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209223512558019086841056067584, 0, true⟩) (by decide +kernel) c4_B0a_sub_40_p0 c4_B0a_sub_40_p1) c4_B0a_sub_40_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209242855371132920907851366400, 0, true⟩) (by decide +kernel) c4_B0a_sub_40_p3 c4_B0a_sub_40_p4) c4_B0a_sub_40_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209271869590803672008044314624, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209262198184246754974646665216, 0, true⟩) (by decide +kernel) c4_B0a_sub_40_p6 c4_B0a_sub_40_p7) c4_B0a_sub_40_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209281540997360589041441964032, 0, true⟩) (by decide +kernel) c4_B0a_sub_40_p9 c4_B0a_sub_40_p10) c4_B0a_sub_40_p11)))

private theorem c4_B0a_sub_41_p0 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12098450 12098450) (.lf 13214609 13268150)) (.spT (.lf 12070727 12070727) (.lf 13182362 13235904))) (.lf 17791141 17791141)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p1 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12043165 12043165) (.lf 13152159 13212150)) (.spT (.lf 12015763 12015763) (.lf 13132912 13186487))) (.lf 17740640 17740640)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p2 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22356399 22356399) (.lf 24565137 24703285)) (.spT (.lf 22309597 22309597) (.lf 24517206 24655353))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p3 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11988518 11988518) (.lf 13104856 13154643)) (.spT (.lf 11961431 11961431) (.lf 13079286 13129073))) (.lf 17690763 17690763)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p4 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11934499 11934499) (.lf 13053867 13107848)) (.spT (.lf 11907720 11907720) (.lf 13028384 13075994))) (.lf 17641497 17641497)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p5 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩ ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22263408 22263408) (.lf 24481192 24628829)) (.spT (.lf 22217823 22217823) (.lf 24433517 24581153))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p6 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11881095 11881095) (.lf 12998489 13050465)) (.spT (.lf 11854621 11854621) (.lf 12973139 13025114))) (.lf 17592833 17592833)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p7 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11828297 11828297) (.lf 12947810 13000940)) (.spT (.lf 11802122 11802122) (.lf 12922546 12975676))) (.lf 17544761 17544761)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p8 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩ ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22172829 22172829) (.lf 24385748 24526298)) (.spT (.lf 22128417 22128417) (.lf 24362003 24490681))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p9 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11776094 11776094) (.lf 12896078 12948263)) (.spT (.lf 11750213 11750213) (.lf 12870903 12923087))) (.lf 17497269 17497269)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p10 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11724476 11724476) (.lf 12847594 12899811)) (.spT (.lf 11698884 11698884) (.lf 12822550 12874767))) (.lf 17450348 17450348)) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_41_p11 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22084576 22084576) (.lf 24314283 24442726)) (.spT (.lf 22041297 22041297) (.lf 24267024 24407283))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_41 :
    evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12098450 12098450) (.lf 13214609 13268150)) (.spT (.lf 12070727 12070727) (.lf 13182362 13235904))) (.lf 17791141 17791141)) (.spT (.spC (.spT (.lf 12043165 12043165) (.lf 13152159 13212150)) (.spT (.lf 12015763 12015763) (.lf 13132912 13186487))) (.lf 17740640 17740640))) (.spC (.spT (.lf 22356399 22356399) (.lf 24565137 24703285)) (.spT (.lf 22309597 22309597) (.lf 24517206 24655353)))) (.spT (.spC (.spT (.spC (.spT (.lf 11988518 11988518) (.lf 13104856 13154643)) (.spT (.lf 11961431 11961431) (.lf 13079286 13129073))) (.lf 17690763 17690763)) (.spT (.spC (.spT (.lf 11934499 11934499) (.lf 13053867 13107848)) (.spT (.lf 11907720 11907720) (.lf 13028384 13075994))) (.lf 17641497 17641497))) (.spC (.spT (.lf 22263408 22263408) (.lf 24481192 24628829)) (.spT (.lf 22217823 22217823) (.lf 24433517 24581153))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11881095 11881095) (.lf 12998489 13050465)) (.spT (.lf 11854621 11854621) (.lf 12973139 13025114))) (.lf 17592833 17592833)) (.spT (.spC (.spT (.lf 11828297 11828297) (.lf 12947810 13000940)) (.spT (.lf 11802122 11802122) (.lf 12922546 12975676))) (.lf 17544761 17544761))) (.spC (.spT (.lf 22172829 22172829) (.lf 24385748 24526298)) (.spT (.lf 22128417 22128417) (.lf 24362003 24490681)))) (.spT (.spC (.spT (.spC (.spT (.lf 11776094 11776094) (.lf 12896078 12948263)) (.spT (.lf 11750213 11750213) (.lf 12870903 12923087))) (.lf 17497269 17497269)) (.spT (.spC (.spT (.lf 11724476 11724476) (.lf 12847594 12899811)) (.spT (.lf 11698884 11698884) (.lf 12822550 12874767))) (.lf 17450348 17450348))) (.spC (.spT (.lf 22084576 22084576) (.lf 24314283 24442726)) (.spT (.lf 22041297 22041297) (.lf 24267024 24407283)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209329898030145174208430211072, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209310555217031340141634912256, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209300883810474423108237262848, 0, true⟩) (by decide +kernel) c4_B0a_sub_41_p0 c4_B0a_sub_41_p1) c4_B0a_sub_41_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209320226623588257175032561664, 0, true⟩) (by decide +kernel) c4_B0a_sub_41_p3 c4_B0a_sub_41_p4) c4_B0a_sub_41_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209349240843259008275225509888, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209339569436702091241827860480, 0, true⟩) (by decide +kernel) c4_B0a_sub_41_p6 c4_B0a_sub_41_p7) c4_B0a_sub_41_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209358912249815925308623159296, 0, true⟩) (by decide +kernel) c4_B0a_sub_41_p9 c4_B0a_sub_41_p10) c4_B0a_sub_41_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209059098646551497273296027648, 0, true⟩ ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 14750430 14750430) (.lf 19223813 19223813)) (.spT (.lf 14676923 14676923) (.lf 19154261 19154261))) (.spC (.spT (.lf 23697195 23697195) (.lf 25850360 26011240)) (.spT (.lf 23631599 23631599) (.lf 25799821 25960702)))) (.spT (.spC (.spT (.lf 14604415 14604415) (.lf 19085696 19085696)) (.spT (.lf 14532884 14532884) (.lf 19018097 19018097))) (.spC (.spT (.lf 23566977 23566977) (.lf 25724493 25882898)) (.spT (.lf 23503310 23503310) (.lf 25661720 25820124))))) (.spC (.spT (.spC (.spT (.lf 14462311 14462311) (.lf 18951444 18951444)) (.spT (.lf 14392677 14392677) (.lf 18885719 18885719))) (.spC (.spT (.lf 23440578 23440578) (.lf 25611646 25769205)) (.spT (.lf 23378761 23378761) (.lf 25549239 25706799)))) (.spT (.spC (.spT (.lf 14323963 14323963) (.lf 18820903 18820903)) (.spT (.spC (.lf 14217392 14285275) (.lf 14217392 14285275)) (.lf 18756977 18756977))) (.spC (.spT (.lf 23317842 23317842) (.lf 25486832 25644056)) (.spT (.lf 23257803 23257803) (.lf 25437199 25582014)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 14155032 14214333) (.lf 14155032 14214333)) (.lf 18693925 18693925)) (.spT (.spC (.lf 14099793 14159157) (.lf 14099793 14159157)) (.lf 18631729 18631729))) (.spC (.spT (.lf 23198626 23198626) (.lf 25370141 25526951)) (.spT (.lf 23140294 23140294) (.lf 25320639 25465073)))) (.spT (.spC (.spT (.spC (.lf 14019234 14094653) (.lf 14041782 14041782)) (.lf 18570372 18570372)) (.spT (.spC (.lf 13971410 14023057) (.spT (.lf 12848308 12848308) (.lf 13950945 14002591))) (.lf 18509839 18509839))) (.spC (.spT (.lf 23082790 23082790) (.lf 25271136 25427614)) (.spT (.lf 23026099 23026099) (.lf 25209619 25353794))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12816050 12816050) (.lf 13920813 13973747)) (.spT (.lf 12783995 12783995) (.lf 13886877 13939810))) (.lf 18450113 18450113)) (.spT (.spC (.spT (.lf 12752141 12752141) (.lf 13859780 13911689)) (.spT (.lf 12720485 12720485) (.lf 13825976 13877885))) (.lf 18391179 18391179))) (.spC (.spT (.lf 22970205 22970205) (.lf 25148172 25304376)) (.spT (.lf 22915092 22915092) (.lf 25099198 25243159)))) (.spT (.spC (.spT (.spC (.spT (.lf 12689025 12689025) (.lf 13794875 13850334)) (.spT (.lf 12657760 12657760) (.lf 13761245 13816704))) (.lf 18333022 18333022)) (.spT (.spC (.spT (.lf 12626689 12626689) (.lf 13730087 13784518)) (.spT (.lf 12595808 12595808) (.lf 13703323 13757754))) (.lf 18275628 18275628))) (.spC (.spT (.lf 22860745 22860745) (.lf 25048451 25200824)) (.spT (.lf 22807150 22807150) (.lf 24999528 25139670))))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209213841151462169807658418176, 0, true⟩ ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12565117 12565117) (.lf 13671589 13727043)) (.spT (.lf 12534614 12534614) (.lf 13638277 13693730))) (.lf 18218981 18218981)) (.spT (.spC (.spT (.lf 12504296 12504296) (.lf 13613835 13668241)) (.spT (.lf 12474163 12474163) (.lf 13580711 13635117))) (.lf 18163069 18163069))) (.spC (.spT (.lf 22754293 22754293) (.lf 24950460 25105671)) (.spT (.lf 22702160 22702160) (.lf 24901871 25044935)))) (.spT (.spC (.spT (.spC (.spT (.lf 12444212 12444212) (.lf 13554205 13607703)) (.spT (.lf 12414442 12414442) (.lf 13521195 13574692))) (.lf 18107878 18107878)) (.spT (.spC (.spT (.lf 12384851 12384851) (.lf 13494735 13549417)) (.spT (.lf 12355438 12355438) (.lf 13461853 13516535))) (.lf 18053393 18053393))) (.spC (.spT (.lf 22650737 22650737) (.lf 24847933 24992859)) (.spT (.lf 22600011 22600011) (.lf 24811553 24956479))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12326200 12326200) (.lf 13434738 13488611)) (.spT (.lf 12297137 12297137) (.lf 13408524 13462397))) (.lf 17999604 17999604)) (.spT (.spC (.spT (.lf 12268247 12268247) (.lf 13382355 13435154)) (.spT (.lf 12239528 12239528) (.lf 13349699 13402498))) (.lf 17946496 17946496))) (.spC (.spT (.lf 22549969 22549969) (.lf 24751224 24895952)) (.spT (.lf 22500599 22500599) (.lf 24702976 24847704)))) (.spT (.spC (.spT (.spC (.spT (.lf 12210979 12210979) (.lf 13322568 13371374)) (.spT (.lf 12182598 12182598) (.lf 13303043 13351849))) (.lf 17894057 17894057)) (.spT (.spC (.spT (.lf 12154384 12154384) (.lf 13272715 13322714)) (.spT (.lf 12126335 12126335) (.lf 13240359 13290357))) (.lf 17842276 17842276))) (.spC (.spT (.lf 22451889 22451889) (.lf 24673189 24803316)) (.spT (.lf 22403826 22403826) (.lf 24625046 24755173)))))) = true) ∧
    (evalC4Tree fn4_B0a_s0_3 ⟨6277101735386680763835789423209291212403917506074839613440, 0, true⟩ ⟨6277101735386680763835789423209368583656372842342020808704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12098450 12098450) (.lf 13214609 13268150)) (.spT (.lf 12070727 12070727) (.lf 13182362 13235904))) (.lf 17791141 17791141)) (.spT (.spC (.spT (.lf 12043165 12043165) (.lf 13152159 13212150)) (.spT (.lf 12015763 12015763) (.lf 13132912 13186487))) (.lf 17740640 17740640))) (.spC (.spT (.lf 22356399 22356399) (.lf 24565137 24703285)) (.spT (.lf 22309597 22309597) (.lf 24517206 24655353)))) (.spT (.spC (.spT (.spC (.spT (.lf 11988518 11988518) (.lf 13104856 13154643)) (.spT (.lf 11961431 11961431) (.lf 13079286 13129073))) (.lf 17690763 17690763)) (.spT (.spC (.spT (.lf 11934499 11934499) (.lf 13053867 13107848)) (.spT (.lf 11907720 11907720) (.lf 13028384 13075994))) (.lf 17641497 17641497))) (.spC (.spT (.lf 22263408 22263408) (.lf 24481192 24628829)) (.spT (.lf 22217823 22217823) (.lf 24433517 24581153))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11881095 11881095) (.lf 12998489 13050465)) (.spT (.lf 11854621 11854621) (.lf 12973139 13025114))) (.lf 17592833 17592833)) (.spT (.spC (.spT (.lf 11828297 11828297) (.lf 12947810 13000940)) (.spT (.lf 11802122 11802122) (.lf 12922546 12975676))) (.lf 17544761 17544761))) (.spC (.spT (.lf 22172829 22172829) (.lf 24385748 24526298)) (.spT (.lf 22128417 22128417) (.lf 24362003 24490681)))) (.spT (.spC (.spT (.spC (.spT (.lf 11776094 11776094) (.lf 12896078 12948263)) (.spT (.lf 11750213 11750213) (.lf 12870903 12923087))) (.lf 17497269 17497269)) (.spT (.spC (.spT (.lf 11724476 11724476) (.lf 12847594 12899811)) (.spT (.lf 11698884 11698884) (.lf 12822550 12874767))) (.lf 17450348 17450348))) (.spC (.spT (.lf 22084576 22084576) (.lf 24314283 24442726)) (.spT (.lf 22041297 22041297) (.lf 24267024 24407283)))))) = true) :=
  ⟨c4_B0a_sub_39, c4_B0a_sub_40, c4_B0a_sub_41⟩
