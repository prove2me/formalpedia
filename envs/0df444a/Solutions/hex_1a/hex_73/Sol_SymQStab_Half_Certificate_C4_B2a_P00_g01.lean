-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P00_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:10:07.124684+00:00
-- url     : https://prove2.me/submissions/44504301-dbce-4df9-9be3-a331079d663e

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
import Definitions.hex_5b.hex_2f.Def_YuHalf_Cert_Data_C4_B2a_Base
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

private theorem c4_B2a_sub_5_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11890701 11890701) (.lf 12862946 15163357)) (.spT (.lf 11843007 11843007) (.lf 12812895 15113307))) (.lf 16735210 19751904)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩ ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11795823 11795823) (.lf 12769193 15054001)) (.spT (.lf 11749141 11749141) (.lf 12738064 15010420))) (.lf 16653734 19654132)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩ ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11702955 11702955) (.lf 12688256 14954100)) (.spT (.lf 11657256 11657256) (.lf 12651084 14910732))) (.lf 16572417 19556551)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩ ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11612035 11612035) (.lf 12611133 14856299)) (.spT (.lf 11567287 11567287) (.lf 12568196 14807229))) (.lf 16491733 19451663)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩ ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11523002 11523002) (.lf 12525349 14759804)) (.spT (.lf 11479175 11479175) (.lf 12488725 14710972))) (.lf 16411481 19363325)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p5 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩ ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11435798 11435798) (.lf 12452160 14661968)) (.spT (.lf 11392865 11392865) (.lf 12415715 14613374))) (.lf 16331503 19267351)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p6 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩ ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11350367 11350367) (.lf 12376205 14572454)) (.spT (.lf 11308300 11308300) (.lf 12340088 14524298))) (.lf 16267940 19171891)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p7 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11266656 11266656) (.lf 12297951 14474775)) (.spT (.lf 11225428 11225428) (.lf 12261992 14438817))) (.lf 16196590 19084684)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p8 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11184612 11184612) (.lf 12233017 14397653)) (.spT (.lf 11144200 11144200) (.lf 12197213 14349914))) (.lf 16126789 18999630)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p9 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩ ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11104186 11104186) (.lf 12161549 14305369)) (.spT (.lf 11064565 11064565) (.lf 12125884 14257816))) (.lf 16063917 18913180)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p10 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩ ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 11025332 11025332) (.lf 12090371 14213490)) (.spT (.lf 10986479 10986479) (.lf 12054845 14177965))) (.lf 16001182 18826990)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p11 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10948002 10948002) (.lf 12019724 14134481)) (.spT (.lf 10909896 10909896) (.lf 11984372 14087345))) (.lf 15923279 18749088)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p12 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10872155 10872155) (.lf 11942513 14048097)) (.spT (.lf 10834773 10834773) (.lf 11919278 14013246))) (.lf 15861392 18671755)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p13 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩ ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10797746 10797746) (.lf 11884381 13969525)) (.spT (.lf 10761069 10761069) (.lf 11855452 13934809))) (.lf 15799554 18586728)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p14 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩ ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10724736 10724736) (.lf 11820758 13891303)) (.spT (.lf 10688744 10688744) (.lf 11791941 13850959))) (.lf 15737957 18517401)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_5_p15 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10653086 10653086) (.lf 11757450 13815420)) (.spT (.lf 10617759 10617759) (.lf 11723005 13775233))) (.lf 21360376 21360376)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_5 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11890701 11890701) (.lf 12862946 15163357)) (.spT (.lf 11843007 11843007) (.lf 12812895 15113307))) (.lf 16735210 19751904)) (.spT (.spC (.spT (.lf 11795823 11795823) (.lf 12769193 15054001)) (.spT (.lf 11749141 11749141) (.lf 12738064 15010420))) (.lf 16653734 19654132))) (.spC (.spT (.spC (.spT (.lf 11702955 11702955) (.lf 12688256 14954100)) (.spT (.lf 11657256 11657256) (.lf 12651084 14910732))) (.lf 16572417 19556551)) (.spT (.spC (.spT (.lf 11612035 11612035) (.lf 12611133 14856299)) (.spT (.lf 11567287 11567287) (.lf 12568196 14807229))) (.lf 16491733 19451663)))) (.spC (.spC (.spT (.spC (.spT (.lf 11523002 11523002) (.lf 12525349 14759804)) (.spT (.lf 11479175 11479175) (.lf 12488725 14710972))) (.lf 16411481 19363325)) (.spT (.spC (.spT (.lf 11435798 11435798) (.lf 12452160 14661968)) (.spT (.lf 11392865 11392865) (.lf 12415715 14613374))) (.lf 16331503 19267351))) (.spC (.spT (.spC (.spT (.lf 11350367 11350367) (.lf 12376205 14572454)) (.spT (.lf 11308300 11308300) (.lf 12340088 14524298))) (.lf 16267940 19171891)) (.spT (.spC (.spT (.lf 11266656 11266656) (.lf 12297951 14474775)) (.spT (.lf 11225428 11225428) (.lf 12261992 14438817))) (.lf 16196590 19084684))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11184612 11184612) (.lf 12233017 14397653)) (.spT (.lf 11144200 11144200) (.lf 12197213 14349914))) (.lf 16126789 18999630)) (.spT (.spC (.spT (.lf 11104186 11104186) (.lf 12161549 14305369)) (.spT (.lf 11064565 11064565) (.lf 12125884 14257816))) (.lf 16063917 18913180))) (.spC (.spT (.spC (.spT (.lf 11025332 11025332) (.lf 12090371 14213490)) (.spT (.lf 10986479 10986479) (.lf 12054845 14177965))) (.lf 16001182 18826990)) (.spT (.spC (.spT (.lf 10948002 10948002) (.lf 12019724 14134481)) (.spT (.lf 10909896 10909896) (.lf 11984372 14087345))) (.lf 15923279 18749088)))) (.spC (.spC (.spT (.spC (.spT (.lf 10872155 10872155) (.lf 11942513 14048097)) (.spT (.lf 10834773 10834773) (.lf 11919278 14013246))) (.lf 15861392 18671755)) (.spT (.spC (.spT (.lf 10797746 10797746) (.lf 11884381 13969525)) (.spT (.lf 10761069 10761069) (.lf 11855452 13934809))) (.lf 15799554 18586728))) (.spC (.spT (.spC (.spT (.lf 10724736 10724736) (.lf 11820758 13891303)) (.spT (.lf 10688744 10688744) (.lf 11791941 13850959))) (.lf 15737957 18517401)) (.spT (.spC (.spT (.lf 10653086 10653086) (.lf 11757450 13815420)) (.spT (.lf 10617759 10617759) (.lf 11723005 13775233))) (.lf 21360376 21360376)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208149986430201296133916983296, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208140315023644379100519333888, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208135479320365920583820509184, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p0 c4_B2a_sub_5_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208145150726922837617218158592, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p2 c4_B2a_sub_5_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208159657836758213167314632704, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208154822133479754650615808000, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p4 c4_B2a_sub_5_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208164493540036671684013457408, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p6 c4_B2a_sub_5_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208179000649872047234109931520, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208174164946593588717411106816, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p8 c4_B2a_sub_5_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208183836353150505750808756224, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p10 c4_B2a_sub_5_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208198343462985881300905230336, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208193507759707422784206405632, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p12 c4_B2a_sub_5_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208203179166264339817604055040, 0, true⟩) (by decide +kernel) c4_B2a_sub_5_p14 c4_B2a_sub_5_p15))))

private theorem c4_B2a_sub_6_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10582758 10582758) (.lf 11701014 13740893)) (.spT (.lf 10548078 10548078) (.lf 11666701 13700860))) (.lf 21296218 21296218)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩ ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10513716 10513716) (.lf 11640027 13663815)) (.spT (.lf 10479666 10479666) (.lf 11606025 13624146))) (.lf 21233356 21233356)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩ ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10445924 10445924) (.lf 11577706 13592290)) (.spT (.lf 10412487 10412487) (.lf 11543820 13552756))) (.lf 21171753 21171753)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10379349 10379349) (.lf 11511415 13517539)) (.spT (.lf 10346508 10346508) (.lf 11489019 13483946))) (.lf 21111376 21111376)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10313960 10313960) (.lf 11461123 13449449)) (.spT (.lf 10281699 10281699) (.lf 11427660 13410409))) (.lf 21052190 21052190)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p5 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩ ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10249723 10249723) (.lf 11405332 13376712)) (.spT (.lf 10218028 10218028) (.lf 11371983 13343363))) (.lf 20994164 20994164)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p6 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩ ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10186610 10186610) (.lf 11344238 13310534)) (.spT (.lf 10155465 10155465) (.lf 11322082 13271760))) (.lf 20937266 20937266)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p7 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10124590 10124590) (.lf 11288979 13242764)) (.spT (.lf 10093982 10093982) (.lf 11266898 13209642))) (.lf 20881468 20881468)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p8 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10063637 10063637) (.lf 11240587 13173049)) (.spT (.lf 10033551 10033551) (.lf 11213224 13145686))) (.lf 20826740 20826740)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p9 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩ ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 10003722 10003722) (.lf 11185894 13116553)) (.spT (.lf 9974145 9974145) (.lf 11158611 13078357))) (.lf 20773054 20773054)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p10 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩ ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9944819 9944819) (.lf 11131379 13049646)) (.spT (.lf 9915739 9915739) (.lf 11104189 13011581))) (.lf 20720383 20720383)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p11 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9886903 9886903) (.lf 11082565 12986236)) (.spT (.lf 9858307 9858307) (.lf 11055455 12953704))) (.lf 20668703 20668703)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p12 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9829950 9829950) (.lf 11029379 12922623)) (.spT (.lf 9801826 9801826) (.lf 11007880 12895748))) (.lf 20617986 20617986)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p13 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩ ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9773935 9773935) (.lf 10981052 12861709)) (.spT (.lf 9746272 9746272) (.lf 10959615 12834913))) (.lf 20568210 20568210)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p14 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩ ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 9718836 9718836) (.lf 10932902 12805572)) (.spT (.lf 8908257 10429264) (.lf 10911549 12773542))) (.lf 20519351 20519351)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_6_p15 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 8929351 10406512) (.lf 10885304 12745152)) (.spT (.lf 8907625 10385717) (.lf 10858819 12718667))) (.lf 20471386 20471386)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_6 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10582758 10582758) (.lf 11701014 13740893)) (.spT (.lf 10548078 10548078) (.lf 11666701 13700860))) (.lf 21296218 21296218)) (.spT (.spC (.spT (.lf 10513716 10513716) (.lf 11640027 13663815)) (.spT (.lf 10479666 10479666) (.lf 11606025 13624146))) (.lf 21233356 21233356))) (.spC (.spT (.spC (.spT (.lf 10445924 10445924) (.lf 11577706 13592290)) (.spT (.lf 10412487 10412487) (.lf 11543820 13552756))) (.lf 21171753 21171753)) (.spT (.spC (.spT (.lf 10379349 10379349) (.lf 11511415 13517539)) (.spT (.lf 10346508 10346508) (.lf 11489019 13483946))) (.lf 21111376 21111376)))) (.spC (.spC (.spT (.spC (.spT (.lf 10313960 10313960) (.lf 11461123 13449449)) (.spT (.lf 10281699 10281699) (.lf 11427660 13410409))) (.lf 21052190 21052190)) (.spT (.spC (.spT (.lf 10249723 10249723) (.lf 11405332 13376712)) (.spT (.lf 10218028 10218028) (.lf 11371983 13343363))) (.lf 20994164 20994164))) (.spC (.spT (.spC (.spT (.lf 10186610 10186610) (.lf 11344238 13310534)) (.spT (.lf 10155465 10155465) (.lf 11322082 13271760))) (.lf 20937266 20937266)) (.spT (.spC (.spT (.lf 10124590 10124590) (.lf 11288979 13242764)) (.spT (.lf 10093982 10093982) (.lf 11266898 13209642))) (.lf 20881468 20881468))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10063637 10063637) (.lf 11240587 13173049)) (.spT (.lf 10033551 10033551) (.lf 11213224 13145686))) (.lf 20826740 20826740)) (.spT (.spC (.spT (.lf 10003722 10003722) (.lf 11185894 13116553)) (.spT (.lf 9974145 9974145) (.lf 11158611 13078357))) (.lf 20773054 20773054))) (.spC (.spT (.spC (.spT (.lf 9944819 9944819) (.lf 11131379 13049646)) (.spT (.lf 9915739 9915739) (.lf 11104189 13011581))) (.lf 20720383 20720383)) (.spT (.spC (.spT (.lf 9886903 9886903) (.lf 11082565 12986236)) (.spT (.lf 9858307 9858307) (.lf 11055455 12953704))) (.lf 20668703 20668703)))) (.spC (.spC (.spT (.spC (.spT (.lf 9829950 9829950) (.lf 11029379 12922623)) (.spT (.lf 9801826 9801826) (.lf 11007880 12895748))) (.lf 20617986 20617986)) (.spT (.spC (.spT (.lf 9773935 9773935) (.lf 10981052 12861709)) (.spT (.lf 9746272 9746272) (.lf 10959615 12834913))) (.lf 20568210 20568210))) (.spC (.spT (.spC (.spT (.lf 9718836 9718836) (.lf 10932902 12805572)) (.spT (.lf 8908257 10429264) (.lf 10911549 12773542))) (.lf 20519351 20519351)) (.spT (.spC (.spT (.lf 8929351 10406512) (.lf 10885304 12745152)) (.spT (.lf 8907625 10385717) (.lf 10858819 12718667))) (.lf 20471386 20471386)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208217686276099715367700529152, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208212850572821256851001704448, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p0 c4_B2a_sub_6_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208222521979378173884399353856, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p2 c4_B2a_sub_6_p3)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208237029089213549434495827968, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208232193385935090917797003264, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p4 c4_B2a_sub_6_p5) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208241864792492007951194652672, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p6 c4_B2a_sub_6_p7))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208256371902327383501291126784, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208251536199048924984592302080, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p8 c4_B2a_sub_6_p9) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208261207605605842017989951488, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p10 c4_B2a_sub_6_p11)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208275714715441217568086425600, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208270879012162759051387600896, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p12 c4_B2a_sub_6_p13) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208280550418719676084785250304, 0, true⟩) (by decide +kernel) c4_B2a_sub_6_p14 c4_B2a_sub_6_p15))))

private theorem c4_B2a_sub_7_p0 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spT (.lf 32302085 38627856) (.lf 36110628 43282741)) (.lf 36040237 43177155)) (.lf 35830293 42897231)) (.spC (.lf 35137251 41996275) (.lf 35137251 41996275))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p1 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩ ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 34590399 41247497) (.lf 34590399 41247497)) (.spC (.lf 33989408 40579729) (.lf 33989408 40579729))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p2 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩ ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.lf 33537116 39962452) (.lf 33537116 39962452)) (.spC (.lf 33146392 39408927) (.lf 33146392 39408927))) (.spC (.spC (.lf 32793069 38958866) (.lf 32793069 38958866)) (.spC (.lf 32442511 38512701) (.lf 32442511 38512701)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p3 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 32158465 38107213) (.lf 32158465 38107213)) (.spC (.lf 31908204 37763105) (.spC (.lf 31845884 37685204) (.lf 31845884 37685204)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p4 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩ ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31721720 37545458) (.lf 31721720 37545458)) (.spC (.lf 31613507 37375410) (.lf 31613507 37375410))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p5 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.lf 31505716 37236941) (.lf 31474949 37206174)) (.spC (.lf 31382887 37083405) (.spT (.lf 29940371 29940371) (.lf 31367563 37052757)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p6 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29880890 29880890) (.lf 31321287 36990754)) (.spT (.lf 29822720 29822720) (.lf 31275451 36929639))) (.spC (.spT (.lf 29765822 29765822) (.lf 31229615 36868554)) (.spT (.lf 29710163 29710163) (.lf 31183913 36807618)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p7 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩ ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29655707 29655707) (.lf 31138300 36746712)) (.spT (.lf 29602422 29602422) (.lf 31092732 36685954))) (.spC (.spT (.lf 29550277 29550277) (.lf 31047201 36625241)) (.spT (.lf 29499240 29499240) (.lf 31001744 36564631)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p8 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩ ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29449282 29449282) (.lf 30971880 36519695)) (.spT (.lf 29400375 29400375) (.lf 30926533 36459233))) (.spC (.spT (.lf 29352492 29352492) (.lf 30896339 36413916)) (.spT (.lf 29305605 29305605) (.lf 30851102 36353601)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_7_p9 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spT (.lf 29259688 29259688) (.lf 30820886 36293271)) (.spT (.lf 29214718 29214718) (.lf 30775782 36248167))) (.spC (.spT (.lf 29170670 29170670) (.lf 30745742 36203092)) (.spT (.lf 29127522 29127522) (.lf 30715732 36158077)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s0_1 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_7 :
    evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32302085 38627856) (.lf 36110628 43282741)) (.lf 36040237 43177155)) (.lf 35830293 42897231)) (.spC (.lf 35137251 41996275) (.lf 35137251 41996275))) (.spC (.spC (.lf 34590399 41247497) (.lf 34590399 41247497)) (.spC (.lf 33989408 40579729) (.lf 33989408 40579729)))) (.spC (.spC (.spC (.lf 33537116 39962452) (.lf 33537116 39962452)) (.spC (.lf 33146392 39408927) (.lf 33146392 39408927))) (.spC (.spC (.lf 32793069 38958866) (.lf 32793069 38958866)) (.spC (.lf 32442511 38512701) (.lf 32442511 38512701))))) (.spC (.spC (.spC (.spC (.lf 32158465 38107213) (.lf 32158465 38107213)) (.spC (.lf 31908204 37763105) (.spC (.lf 31845884 37685204) (.lf 31845884 37685204)))) (.spC (.spC (.spC (.lf 31721720 37545458) (.lf 31721720 37545458)) (.spC (.lf 31613507 37375410) (.lf 31613507 37375410))) (.spC (.spC (.lf 31505716 37236941) (.lf 31474949 37206174)) (.spC (.lf 31382887 37083405) (.spT (.lf 29940371 29940371) (.lf 31367563 37052757)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29880890 29880890) (.lf 31321287 36990754)) (.spT (.lf 29822720 29822720) (.lf 31275451 36929639))) (.spC (.spT (.lf 29765822 29765822) (.lf 31229615 36868554)) (.spT (.lf 29710163 29710163) (.lf 31183913 36807618)))) (.spC (.spC (.spT (.lf 29655707 29655707) (.lf 31138300 36746712)) (.spT (.lf 29602422 29602422) (.lf 31092732 36685954))) (.spC (.spT (.lf 29550277 29550277) (.lf 31047201 36625241)) (.spT (.lf 29499240 29499240) (.lf 31001744 36564631))))) (.spC (.spC (.spC (.spT (.lf 29449282 29449282) (.lf 30971880 36519695)) (.spT (.lf 29400375 29400375) (.lf 30926533 36459233))) (.spC (.spT (.lf 29352492 29352492) (.lf 30896339 36413916)) (.spT (.lf 29305605 29305605) (.lf 30851102 36353601)))) (.spC (.spC (.spT (.lf 29259688 29259688) (.lf 30820886 36293271)) (.spT (.lf 29214718 29214718) (.lf 30775782 36248167))) (.spC (.spT (.lf 29170670 29170670) (.lf 30745742 36203092)) (.spT (.lf 29127522 29127522) (.lf 30715732 36158077)))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208053272364632125799940489216, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208014586738404457666349891584, 0, true⟩) (by decide +kernel) c4_B2a_sub_7_p0 c4_B2a_sub_7_p1) c4_B2a_sub_7_p2) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208169329243315130200712282112, 0, true⟩) (by decide +kernel) c4_B2a_sub_7_p3 (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208188672056428964267507580928, 0, true⟩) (by decide +kernel) c4_B2a_sub_7_p4 c4_B2a_sub_7_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208246700495770466467893477376, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208227357682656632401098178560, 0, true⟩) (by decide +kernel) c4_B2a_sub_7_p6 c4_B2a_sub_7_p7) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423208266043308884300534688776192, 0, true⟩) (by decide +kernel) c4_B2a_sub_7_p8 c4_B2a_sub_7_p9))))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208130643617087462067121684480, 0, true⟩ ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11890701 11890701) (.lf 12862946 15163357)) (.spT (.lf 11843007 11843007) (.lf 12812895 15113307))) (.lf 16735210 19751904)) (.spT (.spC (.spT (.lf 11795823 11795823) (.lf 12769193 15054001)) (.spT (.lf 11749141 11749141) (.lf 12738064 15010420))) (.lf 16653734 19654132))) (.spC (.spT (.spC (.spT (.lf 11702955 11702955) (.lf 12688256 14954100)) (.spT (.lf 11657256 11657256) (.lf 12651084 14910732))) (.lf 16572417 19556551)) (.spT (.spC (.spT (.lf 11612035 11612035) (.lf 12611133 14856299)) (.spT (.lf 11567287 11567287) (.lf 12568196 14807229))) (.lf 16491733 19451663)))) (.spC (.spC (.spT (.spC (.spT (.lf 11523002 11523002) (.lf 12525349 14759804)) (.spT (.lf 11479175 11479175) (.lf 12488725 14710972))) (.lf 16411481 19363325)) (.spT (.spC (.spT (.lf 11435798 11435798) (.lf 12452160 14661968)) (.spT (.lf 11392865 11392865) (.lf 12415715 14613374))) (.lf 16331503 19267351))) (.spC (.spT (.spC (.spT (.lf 11350367 11350367) (.lf 12376205 14572454)) (.spT (.lf 11308300 11308300) (.lf 12340088 14524298))) (.lf 16267940 19171891)) (.spT (.spC (.spT (.lf 11266656 11266656) (.lf 12297951 14474775)) (.spT (.lf 11225428 11225428) (.lf 12261992 14438817))) (.lf 16196590 19084684))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 11184612 11184612) (.lf 12233017 14397653)) (.spT (.lf 11144200 11144200) (.lf 12197213 14349914))) (.lf 16126789 18999630)) (.spT (.spC (.spT (.lf 11104186 11104186) (.lf 12161549 14305369)) (.spT (.lf 11064565 11064565) (.lf 12125884 14257816))) (.lf 16063917 18913180))) (.spC (.spT (.spC (.spT (.lf 11025332 11025332) (.lf 12090371 14213490)) (.spT (.lf 10986479 10986479) (.lf 12054845 14177965))) (.lf 16001182 18826990)) (.spT (.spC (.spT (.lf 10948002 10948002) (.lf 12019724 14134481)) (.spT (.lf 10909896 10909896) (.lf 11984372 14087345))) (.lf 15923279 18749088)))) (.spC (.spC (.spT (.spC (.spT (.lf 10872155 10872155) (.lf 11942513 14048097)) (.spT (.lf 10834773 10834773) (.lf 11919278 14013246))) (.lf 15861392 18671755)) (.spT (.spC (.spT (.lf 10797746 10797746) (.lf 11884381 13969525)) (.spT (.lf 10761069 10761069) (.lf 11855452 13934809))) (.lf 15799554 18586728))) (.spC (.spT (.spC (.spT (.lf 10724736 10724736) (.lf 11820758 13891303)) (.spT (.lf 10688744 10688744) (.lf 11791941 13850959))) (.lf 15737957 18517401)) (.spT (.spC (.spT (.lf 10653086 10653086) (.lf 11757450 13815420)) (.spT (.lf 10617759 10617759) (.lf 11723005 13775233))) (.lf 21360376 21360376)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423208208014869542798334302879744, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10582758 10582758) (.lf 11701014 13740893)) (.spT (.lf 10548078 10548078) (.lf 11666701 13700860))) (.lf 21296218 21296218)) (.spT (.spC (.spT (.lf 10513716 10513716) (.lf 11640027 13663815)) (.spT (.lf 10479666 10479666) (.lf 11606025 13624146))) (.lf 21233356 21233356))) (.spC (.spT (.spC (.spT (.lf 10445924 10445924) (.lf 11577706 13592290)) (.spT (.lf 10412487 10412487) (.lf 11543820 13552756))) (.lf 21171753 21171753)) (.spT (.spC (.spT (.lf 10379349 10379349) (.lf 11511415 13517539)) (.spT (.lf 10346508 10346508) (.lf 11489019 13483946))) (.lf 21111376 21111376)))) (.spC (.spC (.spT (.spC (.spT (.lf 10313960 10313960) (.lf 11461123 13449449)) (.spT (.lf 10281699 10281699) (.lf 11427660 13410409))) (.lf 21052190 21052190)) (.spT (.spC (.spT (.lf 10249723 10249723) (.lf 11405332 13376712)) (.spT (.lf 10218028 10218028) (.lf 11371983 13343363))) (.lf 20994164 20994164))) (.spC (.spT (.spC (.spT (.lf 10186610 10186610) (.lf 11344238 13310534)) (.spT (.lf 10155465 10155465) (.lf 11322082 13271760))) (.lf 20937266 20937266)) (.spT (.spC (.spT (.lf 10124590 10124590) (.lf 11288979 13242764)) (.spT (.lf 10093982 10093982) (.lf 11266898 13209642))) (.lf 20881468 20881468))))) (.spC (.spC (.spC (.spT (.spC (.spT (.lf 10063637 10063637) (.lf 11240587 13173049)) (.spT (.lf 10033551 10033551) (.lf 11213224 13145686))) (.lf 20826740 20826740)) (.spT (.spC (.spT (.lf 10003722 10003722) (.lf 11185894 13116553)) (.spT (.lf 9974145 9974145) (.lf 11158611 13078357))) (.lf 20773054 20773054))) (.spC (.spT (.spC (.spT (.lf 9944819 9944819) (.lf 11131379 13049646)) (.spT (.lf 9915739 9915739) (.lf 11104189 13011581))) (.lf 20720383 20720383)) (.spT (.spC (.spT (.lf 9886903 9886903) (.lf 11082565 12986236)) (.spT (.lf 9858307 9858307) (.lf 11055455 12953704))) (.lf 20668703 20668703)))) (.spC (.spC (.spT (.spC (.spT (.lf 9829950 9829950) (.lf 11029379 12922623)) (.spT (.lf 9801826 9801826) (.lf 11007880 12895748))) (.lf 20617986 20617986)) (.spT (.spC (.spT (.lf 9773935 9773935) (.lf 10981052 12861709)) (.spT (.lf 9746272 9746272) (.lf 10959615 12834913))) (.lf 20568210 20568210))) (.spC (.spT (.spC (.spT (.lf 9718836 9718836) (.lf 10932902 12805572)) (.spT (.lf 8908257 10429264) (.lf 10911549 12773542))) (.lf 20519351 20519351)) (.spT (.spC (.spT (.lf 8929351 10406512) (.lf 10885304 12745152)) (.spT (.lf 8907625 10385717) (.lf 10858819 12718667))) (.lf 20471386 20471386)))))) = true) ∧
    (evalC4Tree fn4_B2a_s0_1 ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩ ⟨6277101735386680763835789423208904356141640824738933637120, 0, true⟩
      (.spC (.spC (.spC (.spC (.spC (.spC (.spT (.lf 32302085 38627856) (.lf 36110628 43282741)) (.lf 36040237 43177155)) (.lf 35830293 42897231)) (.spC (.lf 35137251 41996275) (.lf 35137251 41996275))) (.spC (.spC (.lf 34590399 41247497) (.lf 34590399 41247497)) (.spC (.lf 33989408 40579729) (.lf 33989408 40579729)))) (.spC (.spC (.spC (.lf 33537116 39962452) (.lf 33537116 39962452)) (.spC (.lf 33146392 39408927) (.lf 33146392 39408927))) (.spC (.spC (.lf 32793069 38958866) (.lf 32793069 38958866)) (.spC (.lf 32442511 38512701) (.lf 32442511 38512701))))) (.spC (.spC (.spC (.spC (.lf 32158465 38107213) (.lf 32158465 38107213)) (.spC (.lf 31908204 37763105) (.spC (.lf 31845884 37685204) (.lf 31845884 37685204)))) (.spC (.spC (.spC (.lf 31721720 37545458) (.lf 31721720 37545458)) (.spC (.lf 31613507 37375410) (.lf 31613507 37375410))) (.spC (.spC (.lf 31505716 37236941) (.lf 31474949 37206174)) (.spC (.lf 31382887 37083405) (.spT (.lf 29940371 29940371) (.lf 31367563 37052757)))))) (.spC (.spC (.spC (.spC (.spT (.lf 29880890 29880890) (.lf 31321287 36990754)) (.spT (.lf 29822720 29822720) (.lf 31275451 36929639))) (.spC (.spT (.lf 29765822 29765822) (.lf 31229615 36868554)) (.spT (.lf 29710163 29710163) (.lf 31183913 36807618)))) (.spC (.spC (.spT (.lf 29655707 29655707) (.lf 31138300 36746712)) (.spT (.lf 29602422 29602422) (.lf 31092732 36685954))) (.spC (.spT (.lf 29550277 29550277) (.lf 31047201 36625241)) (.spT (.lf 29499240 29499240) (.lf 31001744 36564631))))) (.spC (.spC (.spC (.spT (.lf 29449282 29449282) (.lf 30971880 36519695)) (.spT (.lf 29400375 29400375) (.lf 30926533 36459233))) (.spC (.spT (.lf 29352492 29352492) (.lf 30896339 36413916)) (.spT (.lf 29305605 29305605) (.lf 30851102 36353601)))) (.spC (.spC (.spT (.lf 29259688 29259688) (.lf 30820886 36293271)) (.spT (.lf 29214718 29214718) (.lf 30775782 36248167))) (.spC (.spT (.lf 29170670 29170670) (.lf 30745742 36203092)) (.spT (.lf 29127522 29127522) (.lf 30715732 36158077)))))))) = true) :=
  ⟨c4_B2a_sub_5, c4_B2a_sub_6, c4_B2a_sub_7⟩
