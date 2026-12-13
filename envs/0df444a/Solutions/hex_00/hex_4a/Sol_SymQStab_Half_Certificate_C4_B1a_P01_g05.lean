-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B1a_P01_g05
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:43:09.392214+00:00
-- url     : https://prove2.me/submissions/9ddf1ed2-96d4-424f-9429-4b8d933fd41d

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

private theorem c4_B1a_sub_36_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10819506 10819506) (.lf 11610622 12404534)) (.spT (.lf 10799393 10799393) (.lf 11587923 12381835))) (.lf 16780201 16780201)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10779377 10779377) (.lf 11571010 12365312)) (.spT (.lf 10759459 10759459) (.lf 11559688 12342668))) (.lf 16744538 16744538)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21556812 21556812) (.lf 23115072 24753774)) (.spT (.lf 21524644 21524644) (.lf 23092488 24719898))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10739637 10739637) (.lf 11537138 12323876)) (.spT (.lf 10719912 10719912) (.lf 11514538 12301277))) (.lf 16709254 16709254)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10700282 10700282) (.lf 11503370 12279310)) (.spT (.lf 10680746 10680746) (.lf 11480837 12256776))) (.lf 16674343 16674343)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩ ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21492847 21492847) (.lf 23058727 24687219)) (.spT (.lf 21461415 21461415) (.lf 23024966 24664711))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10661305 10661305) (.lf 11457155 12243759)) (.spT (.lf 10641956 10641956) (.lf 11446021 12221491))) (.lf 16639799 16639799)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10622700 10622700) (.lf 11429156 12205025)) (.spT (.lf 10603536 10603536) (.lf 11406942 12182811))) (.lf 16605617 16605617)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩ ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21430343 21430343) (.lf 22995589 24620875)) (.spT (.lf 21399626 21399626) (.lf 22973088 24598374))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10584463 10584463) (.lf 11391933 12161366)) (.spT (.lf 10565481 10565481) (.lf 11369770 12144743))) (.lf 16571793 16571793)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10546589 10546589) (.lf 11358656 12129694)) (.spT (.lf 10527786 10527786) (.lf 11336557 12107595))) (.lf 16538319 16538319)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_36_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21369258 21369258) (.lf 22950780 24567905)) (.spT (.lf 21339234 21339234) (.lf 22917144 24523057))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_36 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10819506 10819506) (.lf 11610622 12404534)) (.spT (.lf 10799393 10799393) (.lf 11587923 12381835))) (.lf 16780201 16780201)) (.spT (.spC (.spT (.lf 10779377 10779377) (.lf 11571010 12365312)) (.spT (.lf 10759459 10759459) (.lf 11559688 12342668))) (.lf 16744538 16744538))) (.spC (.spT (.lf 21556812 21556812) (.lf 23115072 24753774)) (.spT (.lf 21524644 21524644) (.lf 23092488 24719898)))) (.spT (.spC (.spT (.spC (.spT (.lf 10739637 10739637) (.lf 11537138 12323876)) (.spT (.lf 10719912 10719912) (.lf 11514538 12301277))) (.lf 16709254 16709254)) (.spT (.spC (.spT (.lf 10700282 10700282) (.lf 11503370 12279310)) (.spT (.lf 10680746 10680746) (.lf 11480837 12256776))) (.lf 16674343 16674343))) (.spC (.spT (.lf 21492847 21492847) (.lf 23058727 24687219)) (.spT (.lf 21461415 21461415) (.lf 23024966 24664711))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10661305 10661305) (.lf 11457155 12243759)) (.spT (.lf 10641956 10641956) (.lf 11446021 12221491))) (.lf 16639799 16639799)) (.spT (.spC (.spT (.lf 10622700 10622700) (.lf 11429156 12205025)) (.spT (.lf 10603536 10603536) (.lf 11406942 12182811))) (.lf 16605617 16605617))) (.spC (.spT (.lf 21430343 21430343) (.lf 22995589 24620875)) (.spT (.lf 21399626 21399626) (.lf 22973088 24598374)))) (.spT (.spC (.spT (.spC (.spT (.lf 10584463 10584463) (.lf 11391933 12161366)) (.spT (.lf 10565481 10565481) (.lf 11369770 12144743))) (.lf 16571793 16571793)) (.spT (.spC (.spT (.lf 10546589 10546589) (.lf 11358656 12129694)) (.spT (.lf 10527786 10527786) (.lf 11336557 12107595))) (.lf 16538319 16538319))) (.spC (.spT (.lf 21369258 21369258) (.lf 22950780 24567905)) (.spT (.lf 21339234 21339234) (.lf 22917144 24523057)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209639383039966519277154992128, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209620040226852685210359693312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209610368820295768176962043904, 0, true⟩) (by decide +kernel) c4_B1a_sub_36_p0 c4_B1a_sub_36_p1) c4_B1a_sub_36_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209629711633409602243757342720, 0, true⟩) (by decide +kernel) c4_B1a_sub_36_p3 c4_B1a_sub_36_p4) c4_B1a_sub_36_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209658725853080353343950290944, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209649054446523436310552641536, 0, true⟩) (by decide +kernel) c4_B1a_sub_36_p6 c4_B1a_sub_36_p7) c4_B1a_sub_36_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209668397259637270377347940352, 0, true⟩) (by decide +kernel) c4_B1a_sub_36_p9 c4_B1a_sub_36_p10) c4_B1a_sub_36_p11)))

private theorem c4_B1a_sub_37_p0 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10509072 10509072) (.lf 11327052 12091718)) (.spT (.lf 10490445 10490445) (.lf 11305015 12069681))) (.lf 16505193 16505193)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p1 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10471906 10471906) (.lf 11281041 12047805)) (.spT (.lf 10453454 10453454) (.lf 11269992 12031231))) (.lf 16472408 16472408)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p2 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21309549 21309549) (.lf 22888569 24503057)) (.spT (.lf 21280199 21280199) (.lf 22866151 24480639))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p3 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10435088 10435088) (.lf 11250024 12012551)) (.spT (.lf 10416808 10416808) (.lf 11233561 11990600))) (.lf 16439960 16439960)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p4 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10398613 10398613) (.lf 11217225 11975851)) (.spT (.lf 10380502 10380502) (.lf 11200810 11953964))) (.lf 16407844 16407844)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p5 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩ ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21251178 21251178) (.lf 22843963 24448521)) (.spT (.lf 21222482 21222482) (.lf 22821611 24426169))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p6 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10362474 10362474) (.lf 11184370 11938262)) (.spT (.lf 10344530 10344530) (.lf 11167995 11916428))) (.lf 16376055 16376055)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p7 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10326669 10326669) (.lf 11151694 11900446)) (.spT (.lf 10308890 10308890) (.lf 11135350 11878654))) (.lf 16344589 16344589)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p8 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩ ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21194105 21194105) (.lf 22788256 24391585)) (.spT (.lf 21166045 21166045) (.lf 22765980 24369309))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p9 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10291192 10291192) (.lf 11119044 11865708)) (.spT (.lf 10273575 10273575) (.lf 11102733 11843959))) (.lf 16313441 16313441)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p10 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10256038 10256038) (.lf 11082799 11829923)) (.spT (.lf 10238582 10238582) (.lf 11066612 11808340))) (.lf 16282607 16282607)) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B1a_sub_37_p11 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 21138295 21138295) (.lf 22743802 24330160)) (.spT (.lf 21110852 21110852) (.lf 22721591 24296844))) = true :=
  (evalC4Tree_of_params p_fn4_B1a_s0_3 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B1a_sub_37 :
    evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10509072 10509072) (.lf 11327052 12091718)) (.spT (.lf 10490445 10490445) (.lf 11305015 12069681))) (.lf 16505193 16505193)) (.spT (.spC (.spT (.lf 10471906 10471906) (.lf 11281041 12047805)) (.spT (.lf 10453454 10453454) (.lf 11269992 12031231))) (.lf 16472408 16472408))) (.spC (.spT (.lf 21309549 21309549) (.lf 22888569 24503057)) (.spT (.lf 21280199 21280199) (.lf 22866151 24480639)))) (.spT (.spC (.spT (.spC (.spT (.lf 10435088 10435088) (.lf 11250024 12012551)) (.spT (.lf 10416808 10416808) (.lf 11233561 11990600))) (.lf 16439960 16439960)) (.spT (.spC (.spT (.lf 10398613 10398613) (.lf 11217225 11975851)) (.spT (.lf 10380502 10380502) (.lf 11200810 11953964))) (.lf 16407844 16407844))) (.spC (.spT (.lf 21251178 21251178) (.lf 22843963 24448521)) (.spT (.lf 21222482 21222482) (.lf 22821611 24426169))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10362474 10362474) (.lf 11184370 11938262)) (.spT (.lf 10344530 10344530) (.lf 11167995 11916428))) (.lf 16376055 16376055)) (.spT (.spC (.spT (.lf 10326669 10326669) (.lf 11151694 11900446)) (.spT (.lf 10308890 10308890) (.lf 11135350 11878654))) (.lf 16344589 16344589))) (.spC (.spT (.lf 21194105 21194105) (.lf 22788256 24391585)) (.spT (.lf 21166045 21166045) (.lf 22765980 24369309)))) (.spT (.spC (.spT (.spC (.spT (.lf 10291192 10291192) (.lf 11119044 11865708)) (.spT (.lf 10273575 10273575) (.lf 11102733 11843959))) (.lf 16313441 16313441)) (.spT (.spC (.spT (.lf 10256038 10256038) (.lf 11082799 11829923)) (.spT (.lf 10238582 10238582) (.lf 11066612 11808340))) (.lf 16282607 16282607))) (.spC (.spT (.lf 21138295 21138295) (.lf 22743802 24330160)) (.spT (.lf 21110852 21110852) (.lf 22721591 24296844)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209716754292421855544336187392, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209697411479308021477540888576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209687740072751104444143239168, 0, true⟩) (by decide +kernel) c4_B1a_sub_37_p0 c4_B1a_sub_37_p1) c4_B1a_sub_37_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209707082885864938510938537984, 0, true⟩) (by decide +kernel) c4_B1a_sub_37_p3 c4_B1a_sub_37_p4) c4_B1a_sub_37_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209736097105535689611131486208, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209726425698978772577733836800, 0, true⟩) (by decide +kernel) c4_B1a_sub_37_p6 c4_B1a_sub_37_p7) c4_B1a_sub_37_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423209745768512092606644529135616, 0, true⟩) (by decide +kernel) c4_B1a_sub_37_p9 c4_B1a_sub_37_p10) c4_B1a_sub_37_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209600697413738851143564394496, 0, true⟩ ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10819506 10819506) (.lf 11610622 12404534)) (.spT (.lf 10799393 10799393) (.lf 11587923 12381835))) (.lf 16780201 16780201)) (.spT (.spC (.spT (.lf 10779377 10779377) (.lf 11571010 12365312)) (.spT (.lf 10759459 10759459) (.lf 11559688 12342668))) (.lf 16744538 16744538))) (.spC (.spT (.lf 21556812 21556812) (.lf 23115072 24753774)) (.spT (.lf 21524644 21524644) (.lf 23092488 24719898)))) (.spT (.spC (.spT (.spC (.spT (.lf 10739637 10739637) (.lf 11537138 12323876)) (.spT (.lf 10719912 10719912) (.lf 11514538 12301277))) (.lf 16709254 16709254)) (.spT (.spC (.spT (.lf 10700282 10700282) (.lf 11503370 12279310)) (.spT (.lf 10680746 10680746) (.lf 11480837 12256776))) (.lf 16674343 16674343))) (.spC (.spT (.lf 21492847 21492847) (.lf 23058727 24687219)) (.spT (.lf 21461415 21461415) (.lf 23024966 24664711))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10661305 10661305) (.lf 11457155 12243759)) (.spT (.lf 10641956 10641956) (.lf 11446021 12221491))) (.lf 16639799 16639799)) (.spT (.spC (.spT (.lf 10622700 10622700) (.lf 11429156 12205025)) (.spT (.lf 10603536 10603536) (.lf 11406942 12182811))) (.lf 16605617 16605617))) (.spC (.spT (.lf 21430343 21430343) (.lf 22995589 24620875)) (.spT (.lf 21399626 21399626) (.lf 22973088 24598374)))) (.spT (.spC (.spT (.spC (.spT (.lf 10584463 10584463) (.lf 11391933 12161366)) (.spT (.lf 10565481 10565481) (.lf 11369770 12144743))) (.lf 16571793 16571793)) (.spT (.spC (.spT (.lf 10546589 10546589) (.lf 11358656 12129694)) (.spT (.lf 10527786 10527786) (.lf 11336557 12107595))) (.lf 16538319 16538319))) (.spC (.spT (.lf 21369258 21369258) (.lf 22950780 24567905)) (.spT (.lf 21339234 21339234) (.lf 22917144 24523057)))))) = true) ∧
    (evalC4Tree fn4_B1a_s0_3 ⟨6277101735386680763835789423209678068666194187410745589760, 0, true⟩ ⟨6277101735386680763835789423209755439918649523677926785024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10509072 10509072) (.lf 11327052 12091718)) (.spT (.lf 10490445 10490445) (.lf 11305015 12069681))) (.lf 16505193 16505193)) (.spT (.spC (.spT (.lf 10471906 10471906) (.lf 11281041 12047805)) (.spT (.lf 10453454 10453454) (.lf 11269992 12031231))) (.lf 16472408 16472408))) (.spC (.spT (.lf 21309549 21309549) (.lf 22888569 24503057)) (.spT (.lf 21280199 21280199) (.lf 22866151 24480639)))) (.spT (.spC (.spT (.spC (.spT (.lf 10435088 10435088) (.lf 11250024 12012551)) (.spT (.lf 10416808 10416808) (.lf 11233561 11990600))) (.lf 16439960 16439960)) (.spT (.spC (.spT (.lf 10398613 10398613) (.lf 11217225 11975851)) (.spT (.lf 10380502 10380502) (.lf 11200810 11953964))) (.lf 16407844 16407844))) (.spC (.spT (.lf 21251178 21251178) (.lf 22843963 24448521)) (.spT (.lf 21222482 21222482) (.lf 22821611 24426169))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10362474 10362474) (.lf 11184370 11938262)) (.spT (.lf 10344530 10344530) (.lf 11167995 11916428))) (.lf 16376055 16376055)) (.spT (.spC (.spT (.lf 10326669 10326669) (.lf 11151694 11900446)) (.spT (.lf 10308890 10308890) (.lf 11135350 11878654))) (.lf 16344589 16344589))) (.spC (.spT (.lf 21194105 21194105) (.lf 22788256 24391585)) (.spT (.lf 21166045 21166045) (.lf 22765980 24369309)))) (.spT (.spC (.spT (.spC (.spT (.lf 10291192 10291192) (.lf 11119044 11865708)) (.spT (.lf 10273575 10273575) (.lf 11102733 11843959))) (.lf 16313441 16313441)) (.spT (.spC (.spT (.lf 10256038 10256038) (.lf 11082799 11829923)) (.spT (.lf 10238582 10238582) (.lf 11066612 11808340))) (.lf 16282607 16282607))) (.spC (.spT (.lf 21138295 21138295) (.lf 22743802 24330160)) (.spT (.lf 21110852 21110852) (.lf 22721591 24296844)))))) = true) :=
  ⟨c4_B1a_sub_36, c4_B1a_sub_37⟩
