-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0a_P09_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:40:48.58561+00:00
-- url     : https://prove2.me/submissions/7d2c8a84-1c94-46d3-b4d3-4928dd74fdff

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

private theorem c4_B0a_sub_146_p0 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12027497 12027497) (.lf 14530434 14530434)) (.spT (.lf 12018775 12018775) (.lf 14522128 14522128))) (.spC (.spT (.lf 17033371 17033371) (.lf 18219371 18349689)) (.spT (.lf 17025481 17025481) (.lf 18210466 18340784)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p1 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 12010078 12010078) (.lf 14513848 14513848)) (.spT (.lf 12001405 12001405) (.lf 14505594 14505594))) (.spC (.spT (.lf 17017619 17017619) (.lf 18201614 18331905)) (.spT (.lf 17009784 17009784) (.lf 18192718 18323009)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p2 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23287285 23287285) (.lf 28293575 28293575)) (.spT (.lf 23273647 23273647) (.lf 28281607 28281607))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p3 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11992756 11992756) (.lf 14497366 14497366)) (.spT (.lf 11984132 11984132) (.lf 14489164 14489164))) (.spC (.spT (.lf 17001976 17001976) (.lf 18192731 18319696)) (.spT (.lf 16994195 16994195) (.lf 18183843 18310808)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p4 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11975532 11975532) (.lf 14480987 14480987)) (.spT (.lf 11966957 11966957) (.lf 14472836 14472836))) (.spC (.spT (.lf 16986442 16986442) (.lf 18174990 18301938)) (.spT (.lf 16978715 16978715) (.lf 18166111 18293059)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p5 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩ ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23260133 23260133) (.lf 28269774 28269774)) (.spT (.lf 23246742 23246742) (.lf 28258075 28258075))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p6 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11958405 11958405) (.lf 14464710 14464710)) (.spT (.lf 11949878 11949878) (.lf 14456610 14456610))) (.spC (.spT (.lf 16971016 16971016) (.lf 18157233 18284232)) (.spT (.lf 16963343 16963343) (.lf 18148362 18275362)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p7 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11941374 11941374) (.lf 14448536 14448536)) (.spT (.lf 11932894 11932894) (.lf 14440486 14440486))) (.spC (.spT (.lf 16955697 16955697) (.lf 18148380 18275362)) (.spT (.lf 16948078 16948078) (.lf 18139518 18266500)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p8 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩ ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23233473 23233473) (.lf 28246510 28246510)) (.spT (.lf 23220325 23220325) (.lf 28235077 28235077))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p9 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11924438 11924438) (.lf 14432461 14432461)) (.spT (.lf 11916006 11916006) (.lf 14424462 14424462))) (.spC (.spT (.lf 16940485 16940485) (.lf 18130657 18257680)) (.spT (.lf 16932918 16932918) (.lf 18121804 18248827)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p10 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 11907597 11907597) (.lf 14416488 14416488)) (.spT (.lf 11899212 11899212) (.lf 14408538 14408538))) (.spC (.spT (.lf 16925378 16925378) (.lf 18112960 18239966)) (.spT (.lf 16917864 16917864) (.lf 18104115 18231122)))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0a_sub_146_p11 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23207297 23207297) (.lf 28223776 28223776)) (.spT (.lf 23194389 23194389) (.lf 28212605 28212605))) = true :=
  (evalC4Tree_of_params p_fn4_B0a_s1_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0a_sub_146 :
    evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12027497 12027497) (.lf 14530434 14530434)) (.spT (.lf 12018775 12018775) (.lf 14522128 14522128))) (.spC (.spT (.lf 17033371 17033371) (.lf 18219371 18349689)) (.spT (.lf 17025481 17025481) (.lf 18210466 18340784)))) (.spT (.spC (.spT (.lf 12010078 12010078) (.lf 14513848 14513848)) (.spT (.lf 12001405 12001405) (.lf 14505594 14505594))) (.spC (.spT (.lf 17017619 17017619) (.lf 18201614 18331905)) (.spT (.lf 17009784 17009784) (.lf 18192718 18323009))))) (.spC (.spT (.lf 23287285 23287285) (.lf 28293575 28293575)) (.spT (.lf 23273647 23273647) (.lf 28281607 28281607)))) (.spT (.spC (.spT (.spC (.spT (.lf 11992756 11992756) (.lf 14497366 14497366)) (.spT (.lf 11984132 11984132) (.lf 14489164 14489164))) (.spC (.spT (.lf 17001976 17001976) (.lf 18192731 18319696)) (.spT (.lf 16994195 16994195) (.lf 18183843 18310808)))) (.spT (.spC (.spT (.lf 11975532 11975532) (.lf 14480987 14480987)) (.spT (.lf 11966957 11966957) (.lf 14472836 14472836))) (.spC (.spT (.lf 16986442 16986442) (.lf 18174990 18301938)) (.spT (.lf 16978715 16978715) (.lf 18166111 18293059))))) (.spC (.spT (.lf 23260133 23260133) (.lf 28269774 28269774)) (.spT (.lf 23246742 23246742) (.lf 28258075 28258075))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11958405 11958405) (.lf 14464710 14464710)) (.spT (.lf 11949878 11949878) (.lf 14456610 14456610))) (.spC (.spT (.lf 16971016 16971016) (.lf 18157233 18284232)) (.spT (.lf 16963343 16963343) (.lf 18148362 18275362)))) (.spT (.spC (.spT (.lf 11941374 11941374) (.lf 14448536 14448536)) (.spT (.lf 11932894 11932894) (.lf 14440486 14440486))) (.spC (.spT (.lf 16955697 16955697) (.lf 18148380 18275362)) (.spT (.lf 16948078 16948078) (.lf 18139518 18266500))))) (.spC (.spT (.lf 23233473 23233473) (.lf 28246510 28246510)) (.spT (.lf 23220325 23220325) (.lf 28235077 28235077)))) (.spT (.spC (.spT (.spC (.spT (.lf 11924438 11924438) (.lf 14432461 14432461)) (.spT (.lf 11916006 11916006) (.lf 14424462 14424462))) (.spC (.spT (.lf 16940485 16940485) (.lf 18130657 18257680)) (.spT (.lf 16932918 16932918) (.lf 18121804 18248827)))) (.spT (.spC (.spT (.lf 11907597 11907597) (.lf 14416488 14416488)) (.spT (.lf 11899212 11899212) (.lf 14408538 14408538))) (.spC (.spT (.lf 16925378 16925378) (.lf 18112960 18239966)) (.spT (.lf 16917864 16917864) (.lf 18104115 18231122))))) (.spC (.spT (.lf 23207297 23207297) (.lf 28223776 28223776)) (.spT (.lf 23194389 23194389) (.lf 28212605 28212605)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222366954068869335228461613056, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222289582816413998961280417792, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222250897190186330827689820160, 0, true⟩) (by decide +kernel) c4_B0a_sub_146_p0 c4_B0a_sub_146_p1) c4_B0a_sub_146_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222328268442641667094871015424, 0, true⟩) (by decide +kernel) c4_B0a_sub_146_p3 c4_B0a_sub_146_p4) c4_B0a_sub_146_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222444325321324671495642808320, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222405639695097003362052210688, 0, true⟩) (by decide +kernel) c4_B0a_sub_146_p6 c4_B0a_sub_146_p7) c4_B0a_sub_146_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423222483010947552339629233405952, 0, true⟩) (by decide +kernel) c4_B0a_sub_146_p9 c4_B0a_sub_146_p10) c4_B0a_sub_146_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0a_s1_1 ⟨6277101735386680763835789423222212211563958662694099222528, 0, true⟩ ⟨6277101735386680763835789423222521696573780007762824003584, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 12027497 12027497) (.lf 14530434 14530434)) (.spT (.lf 12018775 12018775) (.lf 14522128 14522128))) (.spC (.spT (.lf 17033371 17033371) (.lf 18219371 18349689)) (.spT (.lf 17025481 17025481) (.lf 18210466 18340784)))) (.spT (.spC (.spT (.lf 12010078 12010078) (.lf 14513848 14513848)) (.spT (.lf 12001405 12001405) (.lf 14505594 14505594))) (.spC (.spT (.lf 17017619 17017619) (.lf 18201614 18331905)) (.spT (.lf 17009784 17009784) (.lf 18192718 18323009))))) (.spC (.spT (.lf 23287285 23287285) (.lf 28293575 28293575)) (.spT (.lf 23273647 23273647) (.lf 28281607 28281607)))) (.spT (.spC (.spT (.spC (.spT (.lf 11992756 11992756) (.lf 14497366 14497366)) (.spT (.lf 11984132 11984132) (.lf 14489164 14489164))) (.spC (.spT (.lf 17001976 17001976) (.lf 18192731 18319696)) (.spT (.lf 16994195 16994195) (.lf 18183843 18310808)))) (.spT (.spC (.spT (.lf 11975532 11975532) (.lf 14480987 14480987)) (.spT (.lf 11966957 11966957) (.lf 14472836 14472836))) (.spC (.spT (.lf 16986442 16986442) (.lf 18174990 18301938)) (.spT (.lf 16978715 16978715) (.lf 18166111 18293059))))) (.spC (.spT (.lf 23260133 23260133) (.lf 28269774 28269774)) (.spT (.lf 23246742 23246742) (.lf 28258075 28258075))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 11958405 11958405) (.lf 14464710 14464710)) (.spT (.lf 11949878 11949878) (.lf 14456610 14456610))) (.spC (.spT (.lf 16971016 16971016) (.lf 18157233 18284232)) (.spT (.lf 16963343 16963343) (.lf 18148362 18275362)))) (.spT (.spC (.spT (.lf 11941374 11941374) (.lf 14448536 14448536)) (.spT (.lf 11932894 11932894) (.lf 14440486 14440486))) (.spC (.spT (.lf 16955697 16955697) (.lf 18148380 18275362)) (.spT (.lf 16948078 16948078) (.lf 18139518 18266500))))) (.spC (.spT (.lf 23233473 23233473) (.lf 28246510 28246510)) (.spT (.lf 23220325 23220325) (.lf 28235077 28235077)))) (.spT (.spC (.spT (.spC (.spT (.lf 11924438 11924438) (.lf 14432461 14432461)) (.spT (.lf 11916006 11916006) (.lf 14424462 14424462))) (.spC (.spT (.lf 16940485 16940485) (.lf 18130657 18257680)) (.spT (.lf 16932918 16932918) (.lf 18121804 18248827)))) (.spT (.spC (.spT (.lf 11907597 11907597) (.lf 14416488 14416488)) (.spT (.lf 11899212 11899212) (.lf 14408538 14408538))) (.spC (.spT (.lf 16925378 16925378) (.lf 18112960 18239966)) (.spT (.lf 16917864 16917864) (.lf 18104115 18231122))))) (.spC (.spT (.lf 23207297 23207297) (.lf 28223776 28223776)) (.spT (.lf 23194389 23194389) (.lf 28212605 28212605)))))) = true) :=
  c4_B0a_sub_146
