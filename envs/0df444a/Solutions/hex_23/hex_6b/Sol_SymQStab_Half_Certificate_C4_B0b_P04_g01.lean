-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B0b_P04_g01
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T22:16:56.266047+00:00
-- url     : https://prove2.me/submissions/50a02691-67a4-422b-9f97-e76898e8c993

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
import Definitions.hex_f7.hex_7c.Def_YuHalf_Cert_Data_C4_B0b_Base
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

private theorem c4_B0b_sub_73_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10178242 10178242) (.lf 12876652 12876652)) (.spT (.lf 10163167 10163167) (.lf 12862807 12862807))) (.spC (.spT (.lf 15575062 15575062) (.lf 16804433 17030630)) (.spT (.lf 15562448 15562448) (.lf 16796231 17022428)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10148158 10148158) (.lf 12849028 12849028)) (.spT (.lf 10133215 10133215) (.lf 12835312 12835312))) (.spC (.spT (.lf 15549897 15549897) (.lf 16788090 17014230)) (.spT (.lf 15537409 15537409) (.lf 16771711 16997852)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22316311 22316311) (.lf 27714362 27714362)) (.spT (.lf 22297353 22297353) (.lf 27700319 27700319))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10118337 10118337) (.lf 12821661 12821661)) (.spT (.lf 10103524 10103524) (.lf 12808073 12808073))) (.spC (.spT (.lf 15524984 15524984) (.lf 16763498 16989765)) (.spT (.lf 15512622 15512622) (.lf 16747151 16973418)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10088774 10088774) (.lf 12794548 12794548)) (.spT (.lf 10074089 10074089) (.lf 12781086 12781086))) (.spC (.spT (.lf 15500322 15500322) (.lf 16733797 16959962)) (.spT (.lf 15488084 15488084) (.lf 16725626 16951791)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22278637 22278637) (.lf 27686509 27686509)) (.spT (.lf 22260159 22260159) (.lf 27672931 27672931))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10059467 10059467) (.lf 12767687 12767687)) (.spT (.lf 10044908 10044908) (.lf 12754349 12754349))) (.spC (.spT (.lf 15475907 15475907) (.lf 16717391 16943643)) (.spT (.lf 15463791 15463791) (.lf 16701082 16927333)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10030411 10030411) (.lf 12741073 12741073)) (.spT (.lf 10015977 10015977) (.lf 12727858 12727858))) (.spC (.spT (.lf 15451735 15451735) (.lf 16692915 16919110)) (.spT (.lf 15439740 15439740) (.lf 16676629 16902824)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22241918 22241918) (.lf 27659579 27659579)) (.spT (.lf 22223909 22223909) (.lf 27646453 27646453))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10001604 10001604) (.lf 12714704 12714704)) (.spT (.lf 9987293 9987293) (.lf 12701610 12701610))) (.spC (.spT (.lf 15427804 15427804) (.lf 16672185 16898494)) (.spT (.lf 15415928 15415928) (.lf 16655928 16882236)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9973043 9973043) (.lf 12688577 12688577)) (.spT (.lf 9958853 9958853) (.lf 12675603 12675603))) (.spC (.spT (.lf 15404110 15404110) (.lf 16650712 16876919)) (.spT (.lf 15392352 15392352) (.lf 16634459 16860666)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_73_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22206130 22206130) (.lf 27633547 27633547)) (.spT (.lf 22188577 22188577) (.lf 27620860 27620860))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_73 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10178242 10178242) (.lf 12876652 12876652)) (.spT (.lf 10163167 10163167) (.lf 12862807 12862807))) (.spC (.spT (.lf 15575062 15575062) (.lf 16804433 17030630)) (.spT (.lf 15562448 15562448) (.lf 16796231 17022428)))) (.spT (.spC (.spT (.lf 10148158 10148158) (.lf 12849028 12849028)) (.spT (.lf 10133215 10133215) (.lf 12835312 12835312))) (.spC (.spT (.lf 15549897 15549897) (.lf 16788090 17014230)) (.spT (.lf 15537409 15537409) (.lf 16771711 16997852))))) (.spC (.spT (.lf 22316311 22316311) (.lf 27714362 27714362)) (.spT (.lf 22297353 22297353) (.lf 27700319 27700319)))) (.spT (.spC (.spT (.spC (.spT (.lf 10118337 10118337) (.lf 12821661 12821661)) (.spT (.lf 10103524 10103524) (.lf 12808073 12808073))) (.spC (.spT (.lf 15524984 15524984) (.lf 16763498 16989765)) (.spT (.lf 15512622 15512622) (.lf 16747151 16973418)))) (.spT (.spC (.spT (.lf 10088774 10088774) (.lf 12794548 12794548)) (.spT (.lf 10074089 10074089) (.lf 12781086 12781086))) (.spC (.spT (.lf 15500322 15500322) (.lf 16733797 16959962)) (.spT (.lf 15488084 15488084) (.lf 16725626 16951791))))) (.spC (.spT (.lf 22278637 22278637) (.lf 27686509 27686509)) (.spT (.lf 22260159 22260159) (.lf 27672931 27672931))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10059467 10059467) (.lf 12767687 12767687)) (.spT (.lf 10044908 10044908) (.lf 12754349 12754349))) (.spC (.spT (.lf 15475907 15475907) (.lf 16717391 16943643)) (.spT (.lf 15463791 15463791) (.lf 16701082 16927333)))) (.spT (.spC (.spT (.lf 10030411 10030411) (.lf 12741073 12741073)) (.spT (.lf 10015977 10015977) (.lf 12727858 12727858))) (.spC (.spT (.lf 15451735 15451735) (.lf 16692915 16919110)) (.spT (.lf 15439740 15439740) (.lf 16676629 16902824))))) (.spC (.spT (.lf 22241918 22241918) (.lf 27659579 27659579)) (.spT (.lf 22223909 22223909) (.lf 27646453 27646453)))) (.spT (.spC (.spT (.spC (.spT (.lf 10001604 10001604) (.lf 12714704 12714704)) (.spT (.lf 9987293 9987293) (.lf 12701610 12701610))) (.spC (.spT (.lf 15427804 15427804) (.lf 16672185 16898494)) (.spT (.lf 15415928 15415928) (.lf 16655928 16882236)))) (.spT (.spC (.spT (.lf 9973043 9973043) (.lf 12688577 12688577)) (.spT (.lf 9958853 9958853) (.lf 12675603 12675603))) (.spC (.spT (.lf 15404110 15404110) (.lf 16650712 16876919)) (.spT (.lf 15392352 15392352) (.lf 16634459 16860666))))) (.spC (.spT (.lf 22206130 22206130) (.lf 27633547 27633547)) (.spT (.lf 22188577 22188577) (.lf 27620860 27620860)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B0b_sub_73_p0 c4_B0b_sub_73_p1) c4_B0b_sub_73_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B0b_sub_73_p3 c4_B0b_sub_73_p4) c4_B0b_sub_73_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B0b_sub_73_p6 c4_B0b_sub_73_p7) c4_B0b_sub_73_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B0b_sub_73_p9 c4_B0b_sub_73_p10) c4_B0b_sub_73_p11)))

private theorem c4_B0b_sub_74_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9944724 9944724) (.lf 12662688 12662688)) (.spT (.lf 9855560 9983703) (.lf 12649832 12649832))) (.spC (.spT (.lf 15380651 15380651) (.lf 16629932 16856291)) (.spT (.lf 15369009 15369009) (.lf 16613707 16840067)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 9846148 9974412) (.lf 12637034 12637034)) (.spT (.lf 9831753 9960049) (.lf 12624295 12624295))) (.spC (.spT (.lf 15357423 15357423) (.lf 16600398 16826656)) (.spT (.lf 15345896 15345896) (.lf 16592288 16818547)))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22171248 22171248) (.lf 27608389 27608389)) (.spT (.lf 22154140 22154140) (.lf 27596131 27596131))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spC (.spT (.spC (.lf 9822144 9956289) (.lf 9822144 9951493)) (.lf 12611613 12611613)) (.spT (.spC (.lf 9802979 9937166) (.spT (.lf 9190438 9190438) (.lf 9807766 9937166))) (.lf 12598989 12598989))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15334424 15334424) (.lf 16584182 16810546)) (.spT (.lf 15323010 15323010) (.lf 16567987 16794350))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212221648590663367194327384064, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9183399 9183399) (.lf 9798216 9927036)) (.spT (.lf 9176375 9176375) (.lf 9793432 9922251))) (.lf 12586422 12586422)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212221648590663367194327384064, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9169365 9169365) (.lf 9783870 9913385)) (.spT (.lf 9162370 9162370) (.lf 9779093 9908608))) (.lf 12573911 12573911)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15311651 15311651) (.lf 16559936 16786226)) (.spT (.lf 15300348 15300348) (.lf 16551854 16778144))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_74_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22137250 22137250) (.lf 27584082 27584082)) (.spT (.lf 22120575 22120575) (.lf 27572241 27572241))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_74 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9944724 9944724) (.lf 12662688 12662688)) (.spT (.lf 9855560 9983703) (.lf 12649832 12649832))) (.spC (.spT (.lf 15380651 15380651) (.lf 16629932 16856291)) (.spT (.lf 15369009 15369009) (.lf 16613707 16840067)))) (.spT (.spC (.spT (.lf 9846148 9974412) (.lf 12637034 12637034)) (.spT (.lf 9831753 9960049) (.lf 12624295 12624295))) (.spC (.spT (.lf 15357423 15357423) (.lf 16600398 16826656)) (.spT (.lf 15345896 15345896) (.lf 16592288 16818547))))) (.spC (.spT (.lf 22171248 22171248) (.lf 27608389 27608389)) (.spT (.lf 22154140 22154140) (.lf 27596131 27596131)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 9822144 9956289) (.lf 9822144 9951493)) (.lf 12611613 12611613)) (.spT (.spC (.lf 9802979 9937166) (.spT (.lf 9190438 9190438) (.lf 9807766 9937166))) (.lf 12598989 12598989))) (.spC (.spT (.lf 15334424 15334424) (.lf 16584182 16810546)) (.spT (.lf 15323010 15323010) (.lf 16567987 16794350)))) (.spT (.spC (.spT (.spC (.spT (.lf 9183399 9183399) (.lf 9798216 9927036)) (.spT (.lf 9176375 9176375) (.lf 9793432 9922251))) (.lf 12586422 12586422)) (.spT (.spC (.spT (.lf 9169365 9169365) (.lf 9783870 9913385)) (.spT (.lf 9162370 9162370) (.lf 9779093 9908608))) (.lf 12573911 12573911))) (.spC (.spT (.lf 15311651 15311651) (.lf 16559936 16786226)) (.spT (.lf 15300348 15300348) (.lf 16551854 16778144))))) (.spC (.spT (.lf 22137250 22137250) (.lf 27584082 27584082)) (.spT (.lf 22120575 22120575) (.lf 27572241 27572241))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B0b_sub_74_p0 c4_B0b_sub_74_p1) c4_B0b_sub_74_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) c4_B0b_sub_74_p3 c4_B0b_sub_74_p4) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212221648590663367194327384064, 0, true⟩) (by decide +kernel) c4_B0b_sub_74_p5 c4_B0b_sub_74_p6) c4_B0b_sub_74_p7)) c4_B0b_sub_74_p8))

private theorem c4_B0b_sub_75_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212240991403777201261122682880, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9155389 9155389) (.lf 9774318 9904079)) (.spT (.lf 9148422 9148422) (.lf 9764777 9894539))) (.lf 12561457 12561457)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212240991403777201261122682880, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9141469 9141469) (.lf 9758686 9887795)) (.spT (.lf 9134531 9134531) (.lf 9753923 9883032))) (.lf 12549059 12549059)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15289101 15289101) (.lf 16535694 16762088)) (.spT (.lf 15277908 15277908) (.lf 16527624 16754018))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212260334216891035327917981696, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9127607 9127607) (.lf 9744398 9873612)) (.spT (.lf 9120697 9120697) (.lf 9739642 9868857))) (.lf 12536717 12536717)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212260334216891035327917981696, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9113801 9113801) (.lf 9728790 9860012)) (.spT (.lf 9106919 9106919) (.lf 9728790 9855267))) (.lf 12524430 12524430)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15266770 15266770) (.lf 16519523 16745842)) (.spT (.lf 15255687 15255687) (.lf 16511468 16737788))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22104113 22104113) (.lf 27560605 27560605)) (.spT (.lf 22087860 22087860) (.lf 27549171 27549171))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212279677030004869394713280512, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9100051 9100051) (.lf 9715884 9846016)) (.spT (.lf 9093197 9093197) (.lf 9711140 9841272))) (.lf 12512197 12512197)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212279677030004869394713280512, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9086358 9086358) (.lf 9705049 9835201)) (.spT (.lf 9079532 9079532) (.lf 9695581 9825733))) (.lf 12500020 12500020)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15244657 15244657) (.lf 16495352 16721776)) (.spT (.lf 15233681 15233681) (.lf 16487309 16713733))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212299019843118703461508579328, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9072719 9072719) (.lf 9690833 9821084)) (.spT (.lf 9065921 9065921) (.lf 9686103 9816354))) (.lf 12487896 12487896)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212299019843118703461508579328, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9059136 9059136) (.lf 9676626 9806892)) (.spT (.lf 9052366 9052366) (.lf 9671901 9802167))) (.lf 12475827 12475827)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15222759 15222759) (.lf 16479156 16705507)) (.spT (.lf 15211889 15211889) (.lf 16463103 16689453))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_75_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22071815 22071815) (.lf 27537936 27537936)) (.spT (.lf 22055973 22055973) (.lf 27526898 27526898))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_75 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9155389 9155389) (.lf 9774318 9904079)) (.spT (.lf 9148422 9148422) (.lf 9764777 9894539))) (.lf 12561457 12561457)) (.spT (.spC (.spT (.lf 9141469 9141469) (.lf 9758686 9887795)) (.spT (.lf 9134531 9134531) (.lf 9753923 9883032))) (.lf 12549059 12549059))) (.spC (.spT (.lf 15289101 15289101) (.lf 16535694 16762088)) (.spT (.lf 15277908 15277908) (.lf 16527624 16754018)))) (.spT (.spC (.spT (.spC (.spT (.lf 9127607 9127607) (.lf 9744398 9873612)) (.spT (.lf 9120697 9120697) (.lf 9739642 9868857))) (.lf 12536717 12536717)) (.spT (.spC (.spT (.lf 9113801 9113801) (.lf 9728790 9860012)) (.spT (.lf 9106919 9106919) (.lf 9728790 9855267))) (.lf 12524430 12524430))) (.spC (.spT (.lf 15266770 15266770) (.lf 16519523 16745842)) (.spT (.lf 15255687 15255687) (.lf 16511468 16737788))))) (.spC (.spT (.lf 22104113 22104113) (.lf 27560605 27560605)) (.spT (.lf 22087860 22087860) (.lf 27549171 27549171)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9100051 9100051) (.lf 9715884 9846016)) (.spT (.lf 9093197 9093197) (.lf 9711140 9841272))) (.lf 12512197 12512197)) (.spT (.spC (.spT (.lf 9086358 9086358) (.lf 9705049 9835201)) (.spT (.lf 9079532 9079532) (.lf 9695581 9825733))) (.lf 12500020 12500020))) (.spC (.spT (.lf 15244657 15244657) (.lf 16495352 16721776)) (.spT (.lf 15233681 15233681) (.lf 16487309 16713733)))) (.spT (.spC (.spT (.spC (.spT (.lf 9072719 9072719) (.lf 9690833 9821084)) (.spT (.lf 9065921 9065921) (.lf 9686103 9816354))) (.lf 12487896 12487896)) (.spT (.spC (.spT (.lf 9059136 9059136) (.lf 9676626 9806892)) (.spT (.lf 9052366 9052366) (.lf 9671901 9802167))) (.lf 12475827 12475827))) (.spC (.spT (.lf 15222759 15222759) (.lf 16479156 16705507)) (.spT (.lf 15211889 15211889) (.lf 16463103 16689453))))) (.spC (.spT (.lf 22071815 22071815) (.lf 27537936 27537936)) (.spT (.lf 22055973 22055973) (.lf 27526898 27526898))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212240991403777201261122682880, 0, true⟩) (by decide +kernel) c4_B0b_sub_75_p0 c4_B0b_sub_75_p1) c4_B0b_sub_75_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212260334216891035327917981696, 0, true⟩) (by decide +kernel) c4_B0b_sub_75_p3 c4_B0b_sub_75_p4) c4_B0b_sub_75_p5)) c4_B0b_sub_75_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212279677030004869394713280512, 0, true⟩) (by decide +kernel) c4_B0b_sub_75_p7 c4_B0b_sub_75_p8) c4_B0b_sub_75_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212299019843118703461508579328, 0, true⟩) (by decide +kernel) c4_B0b_sub_75_p10 c4_B0b_sub_75_p11) c4_B0b_sub_75_p12)) c4_B0b_sub_75_p13))

private theorem c4_B0b_sub_76_p0 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212318362656232537528303878144, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9045608 9045608) (.lf 9664651 9796158)) (.spT (.lf 9038865 9038865) (.lf 9655218 9786724))) (.lf 12463811 12463811)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p1 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212318362656232537528303878144, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9032135 9032135) (.lf 9649852 9780708)) (.spT (.lf 9025418 9025418) (.lf 9645143 9775999))) (.lf 12451849 12451849)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p2 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15201072 15201072) (.lf 16451566 16679784)) (.spT (.lf 15190308 15190308) (.lf 16443548 16671766))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p3 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212337705469346371595099176960, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9018716 9018716) (.lf 9635867 9766831)) (.spT (.lf 9012026 9012026) (.lf 9631165 9762128))) (.lf 12439939 12439939)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p4 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212337705469346371595099176960, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 9005350 9005350) (.lf 9626471 9757451)) (.spT (.lf 8998688 8998688) (.lf 9617075 9748054))) (.lf 12428083 12428083)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p5 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15179596 15179596) (.lf 16433233 16661326)) (.spT (.lf 15168935 15168935) (.lf 16425205 16653298))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p6 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22040334 22040334) (.lf 27516055 27516055)) (.spT (.lf 22024895 22024895) (.lf 27505403 27505403))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p7 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212357048282460205661894475776, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8992038 8992038) (.lf 9612374 9739516)) (.spT (.lf 8985402 8985402) (.lf 9607681 9734822))) (.lf 12416278 12416278)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p8 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212357048282460205661894475776, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8978780 8978780) (.lf 9598307 9724821)) (.spT (.lf 8972170 8972170) (.lf 9593621 9720134))) (.lf 12404526 12404526)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p9 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15158326 15158326) (.lf 16417189 16645344)) (.spT (.lf 15147767 15147767) (.lf 16401157 16629311))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p10 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212376391095574039728689774592, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8965574 8965574) (.lf 9588382 9714999)) (.spT (.lf 8958991 8958991) (.lf 9579023 9705640))) (.lf 12392825 12392825)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p11 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212376391095574039728689774592, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩
      (.spT (.spC (.spT (.lf 8952421 8952421) (.lf 9573681 9700319)) (.spT (.lf 8945864 8945864) (.lf 9569008 9695646))) (.lf 12381175 12381175)) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p12 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spC (.spT (.lf 15137260 15137260) (.lf 16393342 16621424)) (.spT (.lf 15126803 15126803) (.lf 16385342 16613424))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B0b_sub_76_p13 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 22009652 22009652) (.lf 27494942 27494942)) (.spT (.lf 21994604 21994604) (.lf 27484667 27484667))) = true :=
  (evalC4Tree_of_params p_fn4_B0b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B0b_sub_76 :
    evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9045608 9045608) (.lf 9664651 9796158)) (.spT (.lf 9038865 9038865) (.lf 9655218 9786724))) (.lf 12463811 12463811)) (.spT (.spC (.spT (.lf 9032135 9032135) (.lf 9649852 9780708)) (.spT (.lf 9025418 9025418) (.lf 9645143 9775999))) (.lf 12451849 12451849))) (.spC (.spT (.lf 15201072 15201072) (.lf 16451566 16679784)) (.spT (.lf 15190308 15190308) (.lf 16443548 16671766)))) (.spT (.spC (.spT (.spC (.spT (.lf 9018716 9018716) (.lf 9635867 9766831)) (.spT (.lf 9012026 9012026) (.lf 9631165 9762128))) (.lf 12439939 12439939)) (.spT (.spC (.spT (.lf 9005350 9005350) (.lf 9626471 9757451)) (.spT (.lf 8998688 8998688) (.lf 9617075 9748054))) (.lf 12428083 12428083))) (.spC (.spT (.lf 15179596 15179596) (.lf 16433233 16661326)) (.spT (.lf 15168935 15168935) (.lf 16425205 16653298))))) (.spC (.spT (.lf 22040334 22040334) (.lf 27516055 27516055)) (.spT (.lf 22024895 22024895) (.lf 27505403 27505403)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8992038 8992038) (.lf 9612374 9739516)) (.spT (.lf 8985402 8985402) (.lf 9607681 9734822))) (.lf 12416278 12416278)) (.spT (.spC (.spT (.lf 8978780 8978780) (.lf 9598307 9724821)) (.spT (.lf 8972170 8972170) (.lf 9593621 9720134))) (.lf 12404526 12404526))) (.spC (.spT (.lf 15158326 15158326) (.lf 16417189 16645344)) (.spT (.lf 15147767 15147767) (.lf 16401157 16629311)))) (.spT (.spC (.spT (.spC (.spT (.lf 8965574 8965574) (.lf 9588382 9714999)) (.spT (.lf 8958991 8958991) (.lf 9579023 9705640))) (.lf 12392825 12392825)) (.spT (.spC (.spT (.lf 8952421 8952421) (.lf 9573681 9700319)) (.spT (.lf 8945864 8945864) (.lf 9569008 9695646))) (.lf 12381175 12381175))) (.spC (.spT (.lf 15137260 15137260) (.lf 16393342 16621424)) (.spT (.lf 15126803 15126803) (.lf 16385342 16613424))))) (.spC (.spT (.lf 22009652 22009652) (.lf 27494942 27494942)) (.spT (.lf 21994604 21994604) (.lf 27484667 27484667))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212347376875903288628496826368, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212328034062789454561701527552, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212318362656232537528303878144, 0, true⟩) (by decide +kernel) c4_B0b_sub_76_p0 c4_B0b_sub_76_p1) c4_B0b_sub_76_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212337705469346371595099176960, 0, true⟩) (by decide +kernel) c4_B0b_sub_76_p3 c4_B0b_sub_76_p4) c4_B0b_sub_76_p5)) c4_B0b_sub_76_p6) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212366719689017122695292125184, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212357048282460205661894475776, 0, true⟩) (by decide +kernel) c4_B0b_sub_76_p7 c4_B0b_sub_76_p8) c4_B0b_sub_76_p9) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207821158607266116998396903424, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212376391095574039728689774592, 0, true⟩) (by decide +kernel) c4_B0b_sub_76_p10 c4_B0b_sub_76_p11) c4_B0b_sub_76_p12)) c4_B0b_sub_76_p13))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10178242 10178242) (.lf 12876652 12876652)) (.spT (.lf 10163167 10163167) (.lf 12862807 12862807))) (.spC (.spT (.lf 15575062 15575062) (.lf 16804433 17030630)) (.spT (.lf 15562448 15562448) (.lf 16796231 17022428)))) (.spT (.spC (.spT (.lf 10148158 10148158) (.lf 12849028 12849028)) (.spT (.lf 10133215 10133215) (.lf 12835312 12835312))) (.spC (.spT (.lf 15549897 15549897) (.lf 16788090 17014230)) (.spT (.lf 15537409 15537409) (.lf 16771711 16997852))))) (.spC (.spT (.lf 22316311 22316311) (.lf 27714362 27714362)) (.spT (.lf 22297353 22297353) (.lf 27700319 27700319)))) (.spT (.spC (.spT (.spC (.spT (.lf 10118337 10118337) (.lf 12821661 12821661)) (.spT (.lf 10103524 10103524) (.lf 12808073 12808073))) (.spC (.spT (.lf 15524984 15524984) (.lf 16763498 16989765)) (.spT (.lf 15512622 15512622) (.lf 16747151 16973418)))) (.spT (.spC (.spT (.lf 10088774 10088774) (.lf 12794548 12794548)) (.spT (.lf 10074089 10074089) (.lf 12781086 12781086))) (.spC (.spT (.lf 15500322 15500322) (.lf 16733797 16959962)) (.spT (.lf 15488084 15488084) (.lf 16725626 16951791))))) (.spC (.spT (.lf 22278637 22278637) (.lf 27686509 27686509)) (.spT (.lf 22260159 22260159) (.lf 27672931 27672931))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10059467 10059467) (.lf 12767687 12767687)) (.spT (.lf 10044908 10044908) (.lf 12754349 12754349))) (.spC (.spT (.lf 15475907 15475907) (.lf 16717391 16943643)) (.spT (.lf 15463791 15463791) (.lf 16701082 16927333)))) (.spT (.spC (.spT (.lf 10030411 10030411) (.lf 12741073 12741073)) (.spT (.lf 10015977 10015977) (.lf 12727858 12727858))) (.spC (.spT (.lf 15451735 15451735) (.lf 16692915 16919110)) (.spT (.lf 15439740 15439740) (.lf 16676629 16902824))))) (.spC (.spT (.lf 22241918 22241918) (.lf 27659579 27659579)) (.spT (.lf 22223909 22223909) (.lf 27646453 27646453)))) (.spT (.spC (.spT (.spC (.spT (.lf 10001604 10001604) (.lf 12714704 12714704)) (.spT (.lf 9987293 9987293) (.lf 12701610 12701610))) (.spC (.spT (.lf 15427804 15427804) (.lf 16672185 16898494)) (.spT (.lf 15415928 15415928) (.lf 16655928 16882236)))) (.spT (.spC (.spT (.lf 9973043 9973043) (.lf 12688577 12688577)) (.spT (.lf 9958853 9958853) (.lf 12675603 12675603))) (.spC (.spT (.lf 15404110 15404110) (.lf 16650712 16876919)) (.spT (.lf 15392352 15392352) (.lf 16634459 16860666))))) (.spC (.spT (.lf 22206130 22206130) (.lf 27633547 27633547)) (.spT (.lf 22188577 22188577) (.lf 27620860 27620860)))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9944724 9944724) (.lf 12662688 12662688)) (.spT (.lf 9855560 9983703) (.lf 12649832 12649832))) (.spC (.spT (.lf 15380651 15380651) (.lf 16629932 16856291)) (.spT (.lf 15369009 15369009) (.lf 16613707 16840067)))) (.spT (.spC (.spT (.lf 9846148 9974412) (.lf 12637034 12637034)) (.spT (.lf 9831753 9960049) (.lf 12624295 12624295))) (.spC (.spT (.lf 15357423 15357423) (.lf 16600398 16826656)) (.spT (.lf 15345896 15345896) (.lf 16592288 16818547))))) (.spC (.spT (.lf 22171248 22171248) (.lf 27608389 27608389)) (.spT (.lf 22154140 22154140) (.lf 27596131 27596131)))) (.spT (.spC (.spT (.spC (.spT (.spC (.lf 9822144 9956289) (.lf 9822144 9951493)) (.lf 12611613 12611613)) (.spT (.spC (.lf 9802979 9937166) (.spT (.lf 9190438 9190438) (.lf 9807766 9937166))) (.lf 12598989 12598989))) (.spC (.spT (.lf 15334424 15334424) (.lf 16584182 16810546)) (.spT (.lf 15323010 15323010) (.lf 16567987 16794350)))) (.spT (.spC (.spT (.spC (.spT (.lf 9183399 9183399) (.lf 9798216 9927036)) (.spT (.lf 9176375 9176375) (.lf 9793432 9922251))) (.lf 12586422 12586422)) (.spT (.spC (.spT (.lf 9169365 9169365) (.lf 9783870 9913385)) (.spT (.lf 9162370 9162370) (.lf 9779093 9908608))) (.lf 12573911 12573911))) (.spC (.spT (.lf 15311651 15311651) (.lf 16559936 16786226)) (.spT (.lf 15300348 15300348) (.lf 16551854 16778144))))) (.spC (.spT (.lf 22137250 22137250) (.lf 27584082 27584082)) (.spT (.lf 22120575 22120575) (.lf 27572241 27572241))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9155389 9155389) (.lf 9774318 9904079)) (.spT (.lf 9148422 9148422) (.lf 9764777 9894539))) (.lf 12561457 12561457)) (.spT (.spC (.spT (.lf 9141469 9141469) (.lf 9758686 9887795)) (.spT (.lf 9134531 9134531) (.lf 9753923 9883032))) (.lf 12549059 12549059))) (.spC (.spT (.lf 15289101 15289101) (.lf 16535694 16762088)) (.spT (.lf 15277908 15277908) (.lf 16527624 16754018)))) (.spT (.spC (.spT (.spC (.spT (.lf 9127607 9127607) (.lf 9744398 9873612)) (.spT (.lf 9120697 9120697) (.lf 9739642 9868857))) (.lf 12536717 12536717)) (.spT (.spC (.spT (.lf 9113801 9113801) (.lf 9728790 9860012)) (.spT (.lf 9106919 9106919) (.lf 9728790 9855267))) (.lf 12524430 12524430))) (.spC (.spT (.lf 15266770 15266770) (.lf 16519523 16745842)) (.spT (.lf 15255687 15255687) (.lf 16511468 16737788))))) (.spC (.spT (.lf 22104113 22104113) (.lf 27560605 27560605)) (.spT (.lf 22087860 22087860) (.lf 27549171 27549171)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9100051 9100051) (.lf 9715884 9846016)) (.spT (.lf 9093197 9093197) (.lf 9711140 9841272))) (.lf 12512197 12512197)) (.spT (.spC (.spT (.lf 9086358 9086358) (.lf 9705049 9835201)) (.spT (.lf 9079532 9079532) (.lf 9695581 9825733))) (.lf 12500020 12500020))) (.spC (.spT (.lf 15244657 15244657) (.lf 16495352 16721776)) (.spT (.lf 15233681 15233681) (.lf 16487309 16713733)))) (.spT (.spC (.spT (.spC (.spT (.lf 9072719 9072719) (.lf 9690833 9821084)) (.spT (.lf 9065921 9065921) (.lf 9686103 9816354))) (.lf 12487896 12487896)) (.spT (.spC (.spT (.lf 9059136 9059136) (.lf 9676626 9806892)) (.spT (.lf 9052366 9052366) (.lf 9671901 9802167))) (.lf 12475827 12475827))) (.spC (.spT (.lf 15222759 15222759) (.lf 16479156 16705507)) (.spT (.lf 15211889 15211889) (.lf 16463103 16689453))))) (.spC (.spT (.lf 22071815 22071815) (.lf 27537936 27537936)) (.spT (.lf 22055973 22055973) (.lf 27526898 27526898))))) = true) ∧
    (evalC4Tree fn4_B0b_s0_4 ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423212386062502130956762087424000, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 9045608 9045608) (.lf 9664651 9796158)) (.spT (.lf 9038865 9038865) (.lf 9655218 9786724))) (.lf 12463811 12463811)) (.spT (.spC (.spT (.lf 9032135 9032135) (.lf 9649852 9780708)) (.spT (.lf 9025418 9025418) (.lf 9645143 9775999))) (.lf 12451849 12451849))) (.spC (.spT (.lf 15201072 15201072) (.lf 16451566 16679784)) (.spT (.lf 15190308 15190308) (.lf 16443548 16671766)))) (.spT (.spC (.spT (.spC (.spT (.lf 9018716 9018716) (.lf 9635867 9766831)) (.spT (.lf 9012026 9012026) (.lf 9631165 9762128))) (.lf 12439939 12439939)) (.spT (.spC (.spT (.lf 9005350 9005350) (.lf 9626471 9757451)) (.spT (.lf 8998688 8998688) (.lf 9617075 9748054))) (.lf 12428083 12428083))) (.spC (.spT (.lf 15179596 15179596) (.lf 16433233 16661326)) (.spT (.lf 15168935 15168935) (.lf 16425205 16653298))))) (.spC (.spT (.lf 22040334 22040334) (.lf 27516055 27516055)) (.spT (.lf 22024895 22024895) (.lf 27505403 27505403)))) (.spT (.spC (.spT (.spC (.spT (.spC (.spT (.lf 8992038 8992038) (.lf 9612374 9739516)) (.spT (.lf 8985402 8985402) (.lf 9607681 9734822))) (.lf 12416278 12416278)) (.spT (.spC (.spT (.lf 8978780 8978780) (.lf 9598307 9724821)) (.spT (.lf 8972170 8972170) (.lf 9593621 9720134))) (.lf 12404526 12404526))) (.spC (.spT (.lf 15158326 15158326) (.lf 16417189 16645344)) (.spT (.lf 15147767 15147767) (.lf 16401157 16629311)))) (.spT (.spC (.spT (.spC (.spT (.lf 8965574 8965574) (.lf 9588382 9714999)) (.spT (.lf 8958991 8958991) (.lf 9579023 9705640))) (.lf 12392825 12392825)) (.spT (.spC (.spT (.lf 8952421 8952421) (.lf 9573681 9700319)) (.spT (.lf 8945864 8945864) (.lf 9569008 9695646))) (.lf 12381175 12381175))) (.spC (.spT (.lf 15137260 15137260) (.lf 16393342 16621424)) (.spT (.lf 15126803 15126803) (.lf 16385342 16613424))))) (.spC (.spT (.lf 22009652 22009652) (.lf 27494942 27494942)) (.spT (.lf 21994604 21994604) (.lf 27484667 27484667))))) = true) :=
  ⟨c4_B0b_sub_73, c4_B0b_sub_74, c4_B0b_sub_75, c4_B0b_sub_76⟩
