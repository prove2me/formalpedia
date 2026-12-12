-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2a_P06_g00
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:25:32.605913+00:00
-- url     : https://prove2.me/submissions/f1392695-08ce-4935-b53d-5f66603e5c26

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

private theorem c4_B2a_sub_112_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15280829 16321371) (.lf 21310826 21310826)) (.spT (.lf 15265892 16297908) (.lf 21284476 21284476))) (.spC (.spT (.lf 26687596 26687596) (.lf 28157533 30162476)) (.spT (.lf 26666208 26666208) (.lf 28129982 30134925)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩ ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spT (.spC (.spT (.lf 15233708 16266987) (.lf 21258493 21258493)) (.spT (.lf 15211458 16236372) (.lf 21232872 21232872))) (.spC (.spT (.lf 26645221 26645221) (.lf 28130089 30120529)) (.spT (.lf 26624628 26624628) (.lf 28116341 30093031)))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15189230 16209939) (.lf 21207609 21207609)) (.spT (.spC (.lf 15174418 16186673) (.lf 15174418 16186673)) (.lf 21182700 21182700))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩ ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26604427 26604427) (.lf 28102712 30070221)) (.spT (.lf 26584613 26584613) (.lf 28088984 30042764))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p4 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15152201 16154311) (.lf 15152201 16154311)) (.lf 21158141 21158141)) (.spT (.spC (.lf 15068297 16131091) (.lf 15068297 16131091)) (.lf 21133928 21133928))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p5 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩ ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26565181 26565181) (.lf 28075282 30030883)) (.spT (.lf 26546128 26546128) (.lf 28061580 30003479))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p6 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15046171 16101941) (.lf 15046171 16101941)) (.lf 21110057 21110057)) (.spT (.spC (.lf 15024120 16080093) (.spT (.lf 14300785 14300785) (.lf 15038792 16050749))) (.lf 21086525 21086525))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p7 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩ ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26527450 26527450) (.lf 28061439 29983180)) (.spT (.lf 26509142 26509142) (.lf 28034062 29955803))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p8 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.spC (.lf 15024130 16025638) (.spT (.lf 14271091 14271091) (.lf 15009473 16010980))) (.lf 21063327 21063327)) (.spT (.spC (.lf 14987454 15964387) (.spT (.lf 14241687 14241687) (.lf 14987454 15986341))) (.lf 21040461 21040461))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p9 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩ ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26491200 26491200) (.lf 28020373 29944091)) (.spT (.lf 26473621 26473621) (.lf 28020373 29916754))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p10 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14227093 14227093) (.lf 14977461 15973265)) (.spT (.lf 14212570 14212570) (.lf 14955532 15951336))) (.lf 21017921 21017921)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p11 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14198119 14198119) (.lf 14948276 15935775)) (.spT (.lf 14183738 14183738) (.lf 14933678 15921177))) (.lf 20995706 20995706)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p12 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩ ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26456401 26456401) (.lf 28013713 29898444)) (.spT (.lf 26439536 26439536) (.lf 28013713 29898444))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p13 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14169427 14169427) (.lf 14926390 15910800)) (.spT (.lf 14155186 14155186) (.lf 14911813 15896224))) (.lf 20973811 20973811)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p14 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14141014 14141014) (.lf 14897265 15872035)) (.spT (.lf 14126912 14126912) (.lf 14889984 15864754))) (.lf 20952233 20952233)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_112_p15 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26423022 26423022) (.lf 27986369 29862007)) (.spT (.lf 26406856 26406856) (.lf 27986369 29848335))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_112 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15280829 16321371) (.lf 21310826 21310826)) (.spT (.lf 15265892 16297908) (.lf 21284476 21284476))) (.spC (.spT (.lf 26687596 26687596) (.lf 28157533 30162476)) (.spT (.lf 26666208 26666208) (.lf 28129982 30134925)))) (.spT (.spC (.spT (.lf 15233708 16266987) (.lf 21258493 21258493)) (.spT (.lf 15211458 16236372) (.lf 21232872 21232872))) (.spC (.spT (.lf 26645221 26645221) (.lf 28130089 30120529)) (.spT (.lf 26624628 26624628) (.lf 28116341 30093031))))) (.spC (.spT (.spC (.spT (.lf 15189230 16209939) (.lf 21207609 21207609)) (.spT (.spC (.lf 15174418 16186673) (.lf 15174418 16186673)) (.lf 21182700 21182700))) (.spC (.spT (.lf 26604427 26604427) (.lf 28102712 30070221)) (.spT (.lf 26584613 26584613) (.lf 28088984 30042764)))) (.spT (.spC (.spT (.spC (.lf 15152201 16154311) (.lf 15152201 16154311)) (.lf 21158141 21158141)) (.spT (.spC (.lf 15068297 16131091) (.lf 15068297 16131091)) (.lf 21133928 21133928))) (.spC (.spT (.lf 26565181 26565181) (.lf 28075282 30030883)) (.spT (.lf 26546128 26546128) (.lf 28061580 30003479)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15046171 16101941) (.lf 15046171 16101941)) (.lf 21110057 21110057)) (.spT (.spC (.lf 15024120 16080093) (.spT (.lf 14300785 14300785) (.lf 15038792 16050749))) (.lf 21086525 21086525))) (.spC (.spT (.lf 26527450 26527450) (.lf 28061439 29983180)) (.spT (.lf 26509142 26509142) (.lf 28034062 29955803)))) (.spT (.spC (.spT (.spC (.lf 15024130 16025638) (.spT (.lf 14271091 14271091) (.lf 15009473 16010980))) (.lf 21063327 21063327)) (.spT (.spC (.lf 14987454 15964387) (.spT (.lf 14241687 14241687) (.lf 14987454 15986341))) (.lf 21040461 21040461))) (.spC (.spT (.lf 26491200 26491200) (.lf 28020373 29944091)) (.spT (.lf 26473621 26473621) (.lf 28020373 29916754))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14227093 14227093) (.lf 14977461 15973265)) (.spT (.lf 14212570 14212570) (.lf 14955532 15951336))) (.lf 21017921 21017921)) (.spT (.spC (.spT (.lf 14198119 14198119) (.lf 14948276 15935775)) (.spT (.lf 14183738 14183738) (.lf 14933678 15921177))) (.lf 20995706 20995706))) (.spC (.spT (.lf 26456401 26456401) (.lf 28013713 29898444)) (.spT (.lf 26439536 26439536) (.lf 28013713 29898444)))) (.spT (.spC (.spT (.spC (.spT (.lf 14169427 14169427) (.lf 14926390 15910800)) (.spT (.lf 14155186 14155186) (.lf 14911813 15896224))) (.lf 20973811 20973811)) (.spT (.spC (.spT (.lf 14141014 14141014) (.lf 14897265 15872035)) (.spT (.lf 14126912 14126912) (.lf 14889984 15864754))) (.lf 20952233 20952233))) (.spC (.spT (.lf 26423022 26423022) (.lf 27986369 29862007)) (.spT (.lf 26406856 26406856) (.lf 27986369 29848335))))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225616546671993458450071814144, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225307061662172113381347033088, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225152319157261440846984642560, 0, true⟩) (by decide +kernel) c4_B2a_sub_112_p0 c4_B2a_sub_112_p1) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225461804167082785915709423616, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_112_p2 c4_B2a_sub_112_p3) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_112_p4 c4_B2a_sub_112_p5))) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225926031681814803518796595200, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423225771289176904130984434204672, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_112_p6 c4_B2a_sub_112_p7) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) c4_B2a_sub_112_p8 c4_B2a_sub_112_p9)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226080774186725476053158985728, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226003402934270139785977790464, 0, true⟩) (by decide +kernel) c4_B2a_sub_112_p10 c4_B2a_sub_112_p11) c4_B2a_sub_112_p12) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226158145439180812320340180992, 0, true⟩) (by decide +kernel) c4_B2a_sub_112_p13 c4_B2a_sub_112_p14) c4_B2a_sub_112_p15))))

private theorem c4_B2a_sub_113_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14112878 14112878) (.lf 14882854 15848371)) (.spT (.lf 14098912 14098912) (.lf 14868306 15833823))) (.lf 20930969 20930969)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14085014 14085014) (.lf 14853800 15818311)) (.spT (.lf 14071184 14071184) (.lf 14846537 15803784))) (.lf 20910015 20910015)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26391035 26391035) (.lf 27972955 29823199)) (.spT (.lf 26375554 26375554) (.lf 27959303 29809547))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14057420 14057420) (.lf 14836239 15785984)) (.spT (.lf 14043724 14043724) (.lf 14821793 15771538))) (.lf 20889368 20889368)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p4 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14030093 14030093) (.lf 14807305 15763128)) (.spT (.lf 14016529 14016529) (.lf 14792872 15748696))) (.lf 20869025 20869025)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p5 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩ ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26360411 26360411) (.lf 27959290 29798098)) (.spT (.lf 26345602 26345602) (.lf 27945651 29784459))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p6 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 14003030 14003030) (.lf 14778437 15729672)) (.spT (.lf 13989597 13989597) (.lf 14778437 15715254))) (.lf 20848982 20848982)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p7 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13976228 13976228) (.lf 14763977 15706851)) (.spT (.lf 13962924 13962924) (.lf 14749573 15692447))) (.lf 20829238 20829238)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p8 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩ ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26331124 26331124) (.lf 27932006 29748321)) (.spT (.lf 26316973 26316973) (.lf 27932006 29748321))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p9 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13949685 13949685) (.lf 14739366 15682337)) (.spT (.lf 13936509 13936509) (.lf 14732176 15667957))) (.lf 20809788 20809788)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p10 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13923396 13923396) (.lf 14725000 15657804)) (.spT (.lf 13910347 13910347) (.lf 14710634 15636255))) (.lf 20790629 20790629)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_113_p11 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26303147 26303147) (.lf 27925078 29726530)) (.spT (.lf 26289641 26289641) (.lf 27925078 29712881))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_113 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14112878 14112878) (.lf 14882854 15848371)) (.spT (.lf 14098912 14098912) (.lf 14868306 15833823))) (.lf 20930969 20930969)) (.spT (.spC (.spT (.lf 14085014 14085014) (.lf 14853800 15818311)) (.spT (.lf 14071184 14071184) (.lf 14846537 15803784))) (.lf 20910015 20910015))) (.spC (.spT (.lf 26391035 26391035) (.lf 27972955 29823199)) (.spT (.lf 26375554 26375554) (.lf 27959303 29809547)))) (.spT (.spC (.spT (.spC (.spT (.lf 14057420 14057420) (.lf 14836239 15785984)) (.spT (.lf 14043724 14043724) (.lf 14821793 15771538))) (.lf 20889368 20889368)) (.spT (.spC (.spT (.lf 14030093 14030093) (.lf 14807305 15763128)) (.spT (.lf 14016529 14016529) (.lf 14792872 15748696))) (.lf 20869025 20869025))) (.spC (.spT (.lf 26360411 26360411) (.lf 27959290 29798098)) (.spT (.lf 26345602 26345602) (.lf 27945651 29784459))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14003030 14003030) (.lf 14778437 15729672)) (.spT (.lf 13989597 13989597) (.lf 14778437 15715254))) (.lf 20848982 20848982)) (.spT (.spC (.spT (.lf 13976228 13976228) (.lf 14763977 15706851)) (.spT (.lf 13962924 13962924) (.lf 14749573 15692447))) (.lf 20829238 20829238))) (.spC (.spT (.lf 26331124 26331124) (.lf 27932006 29748321)) (.spT (.lf 26316973 26316973) (.lf 27932006 29748321)))) (.spT (.spC (.spT (.spC (.spT (.lf 13949685 13949685) (.lf 14739366 15682337)) (.spT (.lf 13936509 13936509) (.lf 14732176 15667957))) (.lf 20809788 20809788)) (.spT (.spC (.spT (.lf 13923396 13923396) (.lf 14725000 15657804)) (.spT (.lf 13910347 13910347) (.lf 14710634 15636255))) (.lf 20790629 20790629))) (.spC (.spT (.lf 26303147 26303147) (.lf 27925078 29726530)) (.spT (.lf 26289641 26289641) (.lf 27925078 29712881)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226545001701457493656246157312, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226390259196546821121883766784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226312887944091484854702571520, 0, true⟩) (by decide +kernel) c4_B2a_sub_113_p0 c4_B2a_sub_113_p1) c4_B2a_sub_113_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226467630449002157389064962048, 0, true⟩) (by decide +kernel) c4_B2a_sub_113_p3 c4_B2a_sub_113_p4) c4_B2a_sub_113_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226699744206368166190608547840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226622372953912829923427352576, 0, true⟩) (by decide +kernel) c4_B2a_sub_113_p6 c4_B2a_sub_113_p7) c4_B2a_sub_113_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226777115458823502457789743104, 0, true⟩) (by decide +kernel) c4_B2a_sub_113_p9 c4_B2a_sub_113_p10) c4_B2a_sub_113_p11)))

private theorem c4_B2a_sub_114_p0 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13897361 13897361) (.lf 14696268 15624004)) (.spT (.lf 13884437 13884437) (.lf 14681916 15602477))) (.lf 20771759 20771759)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p1 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13871575 13871575) (.lf 14674768 15594215)) (.spT (.lf 13858775 13858775) (.lf 14667599 15579877))) (.lf 20753175 20753175)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p2 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26276454 26276454) (.lf 27911463 29704660)) (.spT (.lf 26263582 26263582) (.lf 27911463 29691031))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p3 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13846036 13846036) (.lf 14648884 15561545)) (.spT (.lf 13833358 13833358) (.lf 14648884 15554385))) (.lf 20734874 20734874)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p4 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13820742 13820742) (.lf 14634592 15538985)) (.spT (.lf 13808186 13808186) (.lf 14627439 15531832))) (.lf 20716853 20716853)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p5 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩ ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26251022 26251022) (.lf 27897834 29668777)) (.spT (.lf 26238771 26238771) (.lf 27897834 29655155))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p6 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13795690 13795690) (.lf 14608730 15513648)) (.spT (.lf 13783253 13783253) (.lf 14601583 15499353))) (.lf 20699110 20699110)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p7 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13770877 13770877) (.lf 14598302 15485277)) (.spT (.lf 13758559 13758559) (.lf 14584087 15471063))) (.lf 20681641 20681641)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p8 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩ ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26226827 26226827) (.lf 27892653 29643780)) (.spT (.lf 26215186 26215186) (.lf 27892653 29630161))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p9 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13746301 13746301) (.lf 14569852 15464318)) (.spT (.lf 13734101 13734101) (.lf 14555651 15450118))) (.lf 20664445 20664445)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p10 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 13721959 13721959) (.lf 14555630 15441845)) (.spT (.lf 13709876 13709876) (.lf 14541444 15427658))) (.lf 20647517 20647517)) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2a_sub_114_p11 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 26203845 26203845) (.lf 27887455 29624629)) (.spT (.lf 26192803 26192803) (.lf 27887455 29611012))) = true :=
  (evalC4Tree_of_params p_fn4_B2a_s1_2 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2a_sub_114 :
    evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13897361 13897361) (.lf 14696268 15624004)) (.spT (.lf 13884437 13884437) (.lf 14681916 15602477))) (.lf 20771759 20771759)) (.spT (.spC (.spT (.lf 13871575 13871575) (.lf 14674768 15594215)) (.spT (.lf 13858775 13858775) (.lf 14667599 15579877))) (.lf 20753175 20753175))) (.spC (.spT (.lf 26276454 26276454) (.lf 27911463 29704660)) (.spT (.lf 26263582 26263582) (.lf 27911463 29691031)))) (.spT (.spC (.spT (.spC (.spT (.lf 13846036 13846036) (.lf 14648884 15561545)) (.spT (.lf 13833358 13833358) (.lf 14648884 15554385))) (.lf 20734874 20734874)) (.spT (.spC (.spT (.lf 13820742 13820742) (.lf 14634592 15538985)) (.spT (.lf 13808186 13808186) (.lf 14627439 15531832))) (.lf 20716853 20716853))) (.spC (.spT (.lf 26251022 26251022) (.lf 27897834 29668777)) (.spT (.lf 26238771 26238771) (.lf 27897834 29655155))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13795690 13795690) (.lf 14608730 15513648)) (.spT (.lf 13783253 13783253) (.lf 14601583 15499353))) (.lf 20699110 20699110)) (.spT (.spC (.spT (.lf 13770877 13770877) (.lf 14598302 15485277)) (.spT (.lf 13758559 13758559) (.lf 14584087 15471063))) (.lf 20681641 20681641))) (.spC (.spT (.lf 26226827 26226827) (.lf 27892653 29643780)) (.spT (.lf 26215186 26215186) (.lf 27892653 29630161)))) (.spT (.spC (.spT (.spC (.spT (.lf 13746301 13746301) (.lf 14569852 15464318)) (.spT (.lf 13734101 13734101) (.lf 14555651 15450118))) (.lf 20664445 20664445)) (.spT (.spC (.spT (.lf 13721959 13721959) (.lf 14555630 15441845)) (.spT (.lf 13709876 13709876) (.lf 14541444 15427658))) (.lf 20647517 20647517))) (.spC (.spT (.lf 26203845 26203845) (.lf 27887455 29624629)) (.spT (.lf 26192803 26192803) (.lf 27887455 29611012)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227163971721100183793695719424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227009229216189511259333328896, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423226931857963734174992152133632, 0, true⟩) (by decide +kernel) c4_B2a_sub_114_p0 c4_B2a_sub_114_p1) c4_B2a_sub_114_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227086600468644847526514524160, 0, true⟩) (by decide +kernel) c4_B2a_sub_114_p3 c4_B2a_sub_114_p4) c4_B2a_sub_114_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227318714226010856328058109952, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227241342973555520060876914688, 0, true⟩) (by decide +kernel) c4_B2a_sub_114_p6 c4_B2a_sub_114_p7) c4_B2a_sub_114_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423227396085478466192595239305216, 0, true⟩) (by decide +kernel) c4_B2a_sub_114_p9 c4_B2a_sub_114_p10) c4_B2a_sub_114_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423224997576652350768312622252032, 0, true⟩ ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spC (.spT (.spC (.spT (.lf 15280829 16321371) (.lf 21310826 21310826)) (.spT (.lf 15265892 16297908) (.lf 21284476 21284476))) (.spC (.spT (.lf 26687596 26687596) (.lf 28157533 30162476)) (.spT (.lf 26666208 26666208) (.lf 28129982 30134925)))) (.spT (.spC (.spT (.lf 15233708 16266987) (.lf 21258493 21258493)) (.spT (.lf 15211458 16236372) (.lf 21232872 21232872))) (.spC (.spT (.lf 26645221 26645221) (.lf 28130089 30120529)) (.spT (.lf 26624628 26624628) (.lf 28116341 30093031))))) (.spC (.spT (.spC (.spT (.lf 15189230 16209939) (.lf 21207609 21207609)) (.spT (.spC (.lf 15174418 16186673) (.lf 15174418 16186673)) (.lf 21182700 21182700))) (.spC (.spT (.lf 26604427 26604427) (.lf 28102712 30070221)) (.spT (.lf 26584613 26584613) (.lf 28088984 30042764)))) (.spT (.spC (.spT (.spC (.lf 15152201 16154311) (.lf 15152201 16154311)) (.lf 21158141 21158141)) (.spT (.spC (.lf 15068297 16131091) (.lf 15068297 16131091)) (.lf 21133928 21133928))) (.spC (.spT (.lf 26565181 26565181) (.lf 28075282 30030883)) (.spT (.lf 26546128 26546128) (.lf 28061580 30003479)))))) (.spC (.spC (.spT (.spC (.spT (.spC (.lf 15046171 16101941) (.lf 15046171 16101941)) (.lf 21110057 21110057)) (.spT (.spC (.lf 15024120 16080093) (.spT (.lf 14300785 14300785) (.lf 15038792 16050749))) (.lf 21086525 21086525))) (.spC (.spT (.lf 26527450 26527450) (.lf 28061439 29983180)) (.spT (.lf 26509142 26509142) (.lf 28034062 29955803)))) (.spT (.spC (.spT (.spC (.lf 15024130 16025638) (.spT (.lf 14271091 14271091) (.lf 15009473 16010980))) (.lf 21063327 21063327)) (.spT (.spC (.lf 14987454 15964387) (.spT (.lf 14241687 14241687) (.lf 14987454 15986341))) (.lf 21040461 21040461))) (.spC (.spT (.lf 26491200 26491200) (.lf 28020373 29944091)) (.spT (.lf 26473621 26473621) (.lf 28020373 29916754))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14227093 14227093) (.lf 14977461 15973265)) (.spT (.lf 14212570 14212570) (.lf 14955532 15951336))) (.lf 21017921 21017921)) (.spT (.spC (.spT (.lf 14198119 14198119) (.lf 14948276 15935775)) (.spT (.lf 14183738 14183738) (.lf 14933678 15921177))) (.lf 20995706 20995706))) (.spC (.spT (.lf 26456401 26456401) (.lf 28013713 29898444)) (.spT (.lf 26439536 26439536) (.lf 28013713 29898444)))) (.spT (.spC (.spT (.spC (.spT (.lf 14169427 14169427) (.lf 14926390 15910800)) (.spT (.lf 14155186 14155186) (.lf 14911813 15896224))) (.lf 20973811 20973811)) (.spT (.spC (.spT (.lf 14141014 14141014) (.lf 14897265 15872035)) (.spT (.lf 14126912 14126912) (.lf 14889984 15864754))) (.lf 20952233 20952233))) (.spC (.spT (.lf 26423022 26423022) (.lf 27986369 29862007)) (.spT (.lf 26406856 26406856) (.lf 27986369 29848335))))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226235516691636148587521376256, 0, true⟩ ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14112878 14112878) (.lf 14882854 15848371)) (.spT (.lf 14098912 14098912) (.lf 14868306 15833823))) (.lf 20930969 20930969)) (.spT (.spC (.spT (.lf 14085014 14085014) (.lf 14853800 15818311)) (.spT (.lf 14071184 14071184) (.lf 14846537 15803784))) (.lf 20910015 20910015))) (.spC (.spT (.lf 26391035 26391035) (.lf 27972955 29823199)) (.spT (.lf 26375554 26375554) (.lf 27959303 29809547)))) (.spT (.spC (.spT (.spC (.spT (.lf 14057420 14057420) (.lf 14836239 15785984)) (.spT (.lf 14043724 14043724) (.lf 14821793 15771538))) (.lf 20889368 20889368)) (.spT (.spC (.spT (.lf 14030093 14030093) (.lf 14807305 15763128)) (.spT (.lf 14016529 14016529) (.lf 14792872 15748696))) (.lf 20869025 20869025))) (.spC (.spT (.lf 26360411 26360411) (.lf 27959290 29798098)) (.spT (.lf 26345602 26345602) (.lf 27945651 29784459))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 14003030 14003030) (.lf 14778437 15729672)) (.spT (.lf 13989597 13989597) (.lf 14778437 15715254))) (.lf 20848982 20848982)) (.spT (.spC (.spT (.lf 13976228 13976228) (.lf 14763977 15706851)) (.spT (.lf 13962924 13962924) (.lf 14749573 15692447))) (.lf 20829238 20829238))) (.spC (.spT (.lf 26331124 26331124) (.lf 27932006 29748321)) (.spT (.lf 26316973 26316973) (.lf 27932006 29748321)))) (.spT (.spC (.spT (.spC (.spT (.lf 13949685 13949685) (.lf 14739366 15682337)) (.spT (.lf 13936509 13936509) (.lf 14732176 15667957))) (.lf 20809788 20809788)) (.spT (.spC (.spT (.lf 13923396 13923396) (.lf 14725000 15657804)) (.spT (.lf 13910347 13910347) (.lf 14710634 15636255))) (.lf 20790629 20790629))) (.spC (.spT (.lf 26303147 26303147) (.lf 27925078 29726530)) (.spT (.lf 26289641 26289641) (.lf 27925078 29712881)))))) = true) ∧
    (evalC4Tree fn4_B2a_s1_2 ⟨6277101735386680763835789423226854486711278838724970938368, 0, true⟩ ⟨6277101735386680763835789423227473456730921528862420500480, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13897361 13897361) (.lf 14696268 15624004)) (.spT (.lf 13884437 13884437) (.lf 14681916 15602477))) (.lf 20771759 20771759)) (.spT (.spC (.spT (.lf 13871575 13871575) (.lf 14674768 15594215)) (.spT (.lf 13858775 13858775) (.lf 14667599 15579877))) (.lf 20753175 20753175))) (.spC (.spT (.lf 26276454 26276454) (.lf 27911463 29704660)) (.spT (.lf 26263582 26263582) (.lf 27911463 29691031)))) (.spT (.spC (.spT (.spC (.spT (.lf 13846036 13846036) (.lf 14648884 15561545)) (.spT (.lf 13833358 13833358) (.lf 14648884 15554385))) (.lf 20734874 20734874)) (.spT (.spC (.spT (.lf 13820742 13820742) (.lf 14634592 15538985)) (.spT (.lf 13808186 13808186) (.lf 14627439 15531832))) (.lf 20716853 20716853))) (.spC (.spT (.lf 26251022 26251022) (.lf 27897834 29668777)) (.spT (.lf 26238771 26238771) (.lf 27897834 29655155))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 13795690 13795690) (.lf 14608730 15513648)) (.spT (.lf 13783253 13783253) (.lf 14601583 15499353))) (.lf 20699110 20699110)) (.spT (.spC (.spT (.lf 13770877 13770877) (.lf 14598302 15485277)) (.spT (.lf 13758559 13758559) (.lf 14584087 15471063))) (.lf 20681641 20681641))) (.spC (.spT (.lf 26226827 26226827) (.lf 27892653 29643780)) (.spT (.lf 26215186 26215186) (.lf 27892653 29630161)))) (.spT (.spC (.spT (.spC (.spT (.lf 13746301 13746301) (.lf 14569852 15464318)) (.spT (.lf 13734101 13734101) (.lf 14555651 15450118))) (.lf 20664445 20664445)) (.spT (.spC (.spT (.lf 13721959 13721959) (.lf 14555630 15441845)) (.spT (.lf 13709876 13709876) (.lf 14541444 15427658))) (.lf 20647517 20647517))) (.spC (.spT (.lf 26203845 26203845) (.lf 27887455 29624629)) (.spT (.lf 26192803 26192803) (.lf 27887455 29611012)))))) = true) :=
  ⟨c4_B2a_sub_112, c4_B2a_sub_113, c4_B2a_sub_114⟩
