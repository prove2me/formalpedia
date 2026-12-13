-- Prove2me | solution 1 for SymQStab.Half.Certificate.C4_B2b_P02_g02
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-12T23:39:33.094291+00:00
-- url     : https://prove2.me/submissions/c1507792-559f-456d-9376-2dcafef262ed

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
import Definitions.hex_d1.hex_bf.Def_YuHalf_Cert_Data_C4_B2b_Base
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

private theorem c4_B2b_sub_47_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10997636 10997636) (.lf 11468474 13211974)) (.spT (.lf 10980563 10980563) (.lf 11457252 13200752))) (.lf 18052481 18052481)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10963567 10963567) (.lf 11441146 13176768)) (.spT (.lf 10946648 10946648) (.lf 11429973 13160008))) (.lf 18025060 18025060)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23703194 23703194) (.lf 24501267 28283668)) (.spT (.lf 23681031 23681031) (.lf 24477293 28259694))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10929805 10929805) (.lf 11413666 13142023)) (.spT (.lf 10913037 10913037) (.lf 11402536 13125328))) (.lf 17997934 17997934)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10896345 10896345) (.lf 11385906 13106951)) (.spT (.lf 10879728 10879728) (.lf 11374798 13090289))) (.lf 17971098 17971098)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩ ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23659152 23659152) (.lf 24465452 28236443)) (.spT (.lf 23637554 23637554) (.lf 24453495 28212527))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10863185 10863185) (.lf 11358103 13071264)) (.spT (.lf 10846716 10846716) (.lf 11341473 13054634))) (.lf 17944547 17944547)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10830319 10830319) (.lf 11330430 13038834)) (.spT (.lf 10813996 10813996) (.lf 11319365 13022237))) (.lf 17918279 17918279)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩ ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23616232 23616232) (.lf 24441490 28192087)) (.spT (.lf 23595184 23595184) (.lf 24417621 28168218))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10797745 10797745) (.lf 11302811 13001676)) (.spT (.lf 10781566 10781566) (.lf 11291768 12985111))) (.lf 17892290 17892290)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10765458 10765458) (.lf 11270111 12968450)) (.spT (.lf 10749420 10749420) (.lf 11259116 12951957))) (.lf 17866576 17866576)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_47_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23574405 23574405) (.lf 24417645 28154646)) (.spT (.lf 23553892 23553892) (.lf 24393823 28118913))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_47 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10997636 10997636) (.lf 11468474 13211974)) (.spT (.lf 10980563 10980563) (.lf 11457252 13200752))) (.lf 18052481 18052481)) (.spT (.spC (.spT (.lf 10963567 10963567) (.lf 11441146 13176768)) (.spT (.lf 10946648 10946648) (.lf 11429973 13160008))) (.lf 18025060 18025060))) (.spC (.spT (.lf 23703194 23703194) (.lf 24501267 28283668)) (.spT (.lf 23681031 23681031) (.lf 24477293 28259694)))) (.spT (.spC (.spT (.spC (.spT (.lf 10929805 10929805) (.lf 11413666 13142023)) (.spT (.lf 10913037 10913037) (.lf 11402536 13125328))) (.lf 17997934 17997934)) (.spT (.spC (.spT (.lf 10896345 10896345) (.lf 11385906 13106951)) (.spT (.lf 10879728 10879728) (.lf 11374798 13090289))) (.lf 17971098 17971098))) (.spC (.spT (.lf 23659152 23659152) (.lf 24465452 28236443)) (.spT (.lf 23637554 23637554) (.lf 24453495 28212527))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10863185 10863185) (.lf 11358103 13071264)) (.spT (.lf 10846716 10846716) (.lf 11341473 13054634))) (.lf 17944547 17944547)) (.spT (.spC (.spT (.lf 10830319 10830319) (.lf 11330430 13038834)) (.spT (.lf 10813996 10813996) (.lf 11319365 13022237))) (.lf 17918279 17918279))) (.spC (.spT (.lf 23616232 23616232) (.lf 24441490 28192087)) (.spT (.lf 23595184 23595184) (.lf 24417621 28168218)))) (.spT (.spC (.spT (.spC (.spT (.lf 10797745 10797745) (.lf 11302811 13001676)) (.spT (.lf 10781566 10781566) (.lf 11291768 12985111))) (.lf 17892290 17892290)) (.spT (.spC (.spT (.lf 10765458 10765458) (.lf 11270111 12968450)) (.spT (.lf 10749420 10749420) (.lf 11259116 12951957))) (.lf 17866576 17866576))) (.spC (.spT (.lf 23574405 23574405) (.lf 24417645 28154646)) (.spT (.lf 23553892 23553892) (.lf 24393823 28118913)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211921834987398939159000252416, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211883149361171271025409654784, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211863806548057436958614355968, 0, true⟩) (by decide +kernel) c4_B2b_sub_47_p0 c4_B2b_sub_47_p1) c4_B2b_sub_47_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211902492174285105092204953600, 0, true⟩) (by decide +kernel) c4_B2b_sub_47_p3 c4_B2b_sub_47_p4) c4_B2b_sub_47_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211960520613626607292590850048, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211941177800512773225795551232, 0, true⟩) (by decide +kernel) c4_B2b_sub_47_p6 c4_B2b_sub_47_p7) c4_B2b_sub_47_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423211979863426740441359386148864, 0, true⟩) (by decide +kernel) c4_B2b_sub_47_p9 c4_B2b_sub_47_p10) c4_B2b_sub_47_p11)))

private theorem c4_B2b_sub_48_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10733454 10733454) (.lf 11249457 12935570)) (.spT (.lf 10717557 10717557) (.lf 11232986 12919100))) (.lf 17841132 17841132)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10701729 10701729) (.lf 11221984 12903402)) (.spT (.lf 10685971 10685971) (.lf 11211025 12881484))) (.lf 17815957 17815957)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23533641 23533641) (.lf 24372838 28095549)) (.spT (.lf 23513649 23513649) (.lf 24360954 28083666))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10670281 10670281) (.lf 11194587 12870474)) (.spT (.lf 10654660 10654660) (.lf 11178188 12848609))) (.lf 17791045 17791045)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10639106 10639106) (.lf 11167558 12832910)) (.spT (.lf 10623620 10623620) (.lf 11151216 12816567))) (.lf 17766395 17766395)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩ ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23493912 23493912) (.lf 24349036 28055249)) (.spT (.lf 23474427 23474427) (.lf 24325304 28031517))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10608200 10608200) (.lf 11140621 12804451)) (.spT (.lf 10592847 10592847) (.lf 11124341 12788172))) (.lf 17742001 17742001)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10577559 10577559) (.lf 11113125 12769606)) (.spT (.lf 10562337 10562337) (.lf 11096838 12753319))) (.lf 17717862 17717862)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩ ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23455190 23455190) (.lf 24319620 28008286)) (.spT (.lf 23436199 23436199) (.lf 24319620 27996376))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10547181 10547181) (.lf 11090722 12739933)) (.spT (.lf 10532089 10532089) (.lf 11069039 12718250))) (.lf 17693973 17693973)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10517062 10517062) (.lf 11063755 12708327)) (.spT (.lf 10502098 10502098) (.lf 11047525 12686686))) (.lf 17670332 17670332)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_48_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23417450 23417450) (.lf 24307780 27976661)) (.spT (.lf 23398940 23398940) (.lf 24283995 27952877))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_48 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10733454 10733454) (.lf 11249457 12935570)) (.spT (.lf 10717557 10717557) (.lf 11232986 12919100))) (.lf 17841132 17841132)) (.spT (.spC (.spT (.lf 10701729 10701729) (.lf 11221984 12903402)) (.spT (.lf 10685971 10685971) (.lf 11211025 12881484))) (.lf 17815957 17815957))) (.spC (.spT (.lf 23533641 23533641) (.lf 24372838 28095549)) (.spT (.lf 23513649 23513649) (.lf 24360954 28083666)))) (.spT (.spC (.spT (.spC (.spT (.lf 10670281 10670281) (.lf 11194587 12870474)) (.spT (.lf 10654660 10654660) (.lf 11178188 12848609))) (.lf 17791045 17791045)) (.spT (.spC (.spT (.lf 10639106 10639106) (.lf 11167558 12832910)) (.spT (.lf 10623620 10623620) (.lf 11151216 12816567))) (.lf 17766395 17766395))) (.spC (.spT (.lf 23493912 23493912) (.lf 24349036 28055249)) (.spT (.lf 23474427 23474427) (.lf 24325304 28031517))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10608200 10608200) (.lf 11140621 12804451)) (.spT (.lf 10592847 10592847) (.lf 11124341 12788172))) (.lf 17742001 17742001)) (.spT (.spC (.spT (.lf 10577559 10577559) (.lf 11113125 12769606)) (.spT (.lf 10562337 10562337) (.lf 11096838 12753319))) (.lf 17717862 17717862))) (.spC (.spT (.lf 23455190 23455190) (.lf 24319620 28008286)) (.spT (.lf 23436199 23436199) (.lf 24319620 27996376)))) (.spT (.spC (.spT (.spC (.spT (.lf 10547181 10547181) (.lf 11090722 12739933)) (.spT (.lf 10532089 10532089) (.lf 11069039 12718250))) (.lf 17693973 17693973)) (.spT (.spC (.spT (.lf 10517062 10517062) (.lf 11063755 12708327)) (.spT (.lf 10502098 10502098) (.lf 11047525 12686686))) (.lf 17670332 17670332))) (.spC (.spT (.lf 23417450 23417450) (.lf 24307780 27976661)) (.spT (.lf 23398940 23398940) (.lf 24283995 27952877)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212076577492309611693362642944, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212037891866081943559772045312, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212018549052968109492976746496, 0, true⟩) (by decide +kernel) c4_B2b_sub_48_p0 c4_B2b_sub_48_p1) c4_B2b_sub_48_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212057234679195777626567344128, 0, true⟩) (by decide +kernel) c4_B2b_sub_48_p3 c4_B2b_sub_48_p4) c4_B2b_sub_48_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212115263118537279826953240576, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212095920305423445760157941760, 0, true⟩) (by decide +kernel) c4_B2b_sub_48_p6 c4_B2b_sub_48_p7) c4_B2b_sub_48_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212134605931651113893748539392, 0, true⟩) (by decide +kernel) c4_B2b_sub_48_p9 c4_B2b_sub_48_p10) c4_B2b_sub_48_p11)))

private theorem c4_B2b_sub_49_p0 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10487198 10487198) (.lf 11042498 12674521)) (.spT (.lf 10472361 10472361) (.lf 11020994 12658392))) (.lf 17646935 17646935)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p1 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10457587 10457587) (.lf 11010283 12640518)) (.spT (.lf 10442875 10442875) (.lf 10999552 12624421))) (.lf 17623780 17623780)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p2 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23380666 23380666) (.lf 24272143 27929741)) (.spT (.lf 23362625 23362625) (.lf 24272143 27929741))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p3 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10428225 10428225) (.lf 10983439 12610227)) (.spT (.lf 10413637 10413637) (.lf 10972724 12594153))) (.lf 17600862 17600862)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p4 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10399110 10399110) (.lf 10962029 12579046)) (.spT (.lf 10384644 10384644) (.lf 10951335 12568351))) (.lf 17578180 17578180)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p5 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩ ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23344813 23344813) (.lf 24248434 27898171)) (.spT (.lf 23327229 23327229) (.lf 24236588 27874479))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p6 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10370238 10370238) (.lf 10935308 12547394)) (.spT (.lf 10355892 10355892) (.lf 10924624 12536710))) (.lf 17555730 17555730)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p7 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10341606 10341606) (.lf 10913953 12517814)) (.spT (.lf 10327379 10327379) (.lf 10903295 12507156))) (.lf 17533510 17533510)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p8 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩ ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23309868 23309868) (.lf 24224783 27857719)) (.spT (.lf 23292729 23292729) (.lf 24212954 27845890))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p9 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10313212 10313212) (.lf 10892668 12490252)) (.spT (.lf 10299102 10299102) (.lf 10876696 12474281))) (.lf 17511515 17511515)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p10 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩
      (.spT (.spC (.spT (.lf 10285051 10285051) (.lf 10866064 12458718)) (.spT (.lf 10271058 10271058) (.lf 10855426 12448080))) (.lf 17489745 17489745)) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

private theorem c4_B2b_sub_49_p11 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spT (.lf 23275808 23275808) (.lf 24201126 27835036)) (.spT (.lf 23259103 23259103) (.lf 24189321 27811425))) = true :=
  (evalC4Tree_of_params p_fn4_B2b_s0_4 _ _ _ _ _).trans (by decide +kernel)

theorem c4_B2b_sub_49 :
    evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10487198 10487198) (.lf 11042498 12674521)) (.spT (.lf 10472361 10472361) (.lf 11020994 12658392))) (.lf 17646935 17646935)) (.spT (.spC (.spT (.lf 10457587 10457587) (.lf 11010283 12640518)) (.spT (.lf 10442875 10442875) (.lf 10999552 12624421))) (.lf 17623780 17623780))) (.spC (.spT (.lf 23380666 23380666) (.lf 24272143 27929741)) (.spT (.lf 23362625 23362625) (.lf 24272143 27929741)))) (.spT (.spC (.spT (.spC (.spT (.lf 10428225 10428225) (.lf 10983439 12610227)) (.spT (.lf 10413637 10413637) (.lf 10972724 12594153))) (.lf 17600862 17600862)) (.spT (.spC (.spT (.lf 10399110 10399110) (.lf 10962029 12579046)) (.spT (.lf 10384644 10384644) (.lf 10951335 12568351))) (.lf 17578180 17578180))) (.spC (.spT (.lf 23344813 23344813) (.lf 24248434 27898171)) (.spT (.lf 23327229 23327229) (.lf 24236588 27874479))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10370238 10370238) (.lf 10935308 12547394)) (.spT (.lf 10355892 10355892) (.lf 10924624 12536710))) (.lf 17555730 17555730)) (.spT (.spC (.spT (.lf 10341606 10341606) (.lf 10913953 12517814)) (.spT (.lf 10327379 10327379) (.lf 10903295 12507156))) (.lf 17533510 17533510))) (.spC (.spT (.lf 23309868 23309868) (.lf 24224783 27857719)) (.spT (.lf 23292729 23292729) (.lf 24212954 27845890)))) (.spT (.spC (.spT (.spC (.spT (.lf 10313212 10313212) (.lf 10892668 12490252)) (.spT (.lf 10299102 10299102) (.lf 10876696 12474281))) (.lf 17511515 17511515)) (.spT (.spC (.spT (.lf 10285051 10285051) (.lf 10866064 12458718)) (.spT (.lf 10271058 10271058) (.lf 10855426 12448080))) (.lf 17489745 17489745))) (.spC (.spT (.lf 23275808 23275808) (.lf 24201126 27835036)) (.spT (.lf 23259103 23259103) (.lf 24189321 27811425)))))) = true :=
  (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212231319997220284227725033472, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212192634370992616094134435840, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212173291557878782027339137024, 0, true⟩) (by decide +kernel) c4_B2b_sub_49_p0 c4_B2b_sub_49_p1) c4_B2b_sub_49_p2) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212211977184106450160929734656, 0, true⟩) (by decide +kernel) c4_B2b_sub_49_p3 c4_B2b_sub_49_p4) c4_B2b_sub_49_p5)) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212270005623447952361315631104, 0, true⟩) (by decide +kernel) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212250662810334118294520332288, 0, true⟩) (by decide +kernel) c4_B2b_sub_49_p6 c4_B2b_sub_49_p7) c4_B2b_sub_49_p8) (evalC4Tree_spT_of (thM := ⟨6277101735386680763835789423207975901112176789532759293952, 0, true⟩) (by decide +kernel) (evalC4Tree_spC_of (cM := ⟨6277101735386680763835789423212289348436561786428110929920, 0, true⟩) (by decide +kernel) c4_B2b_sub_49_p9 c4_B2b_sub_49_p10) c4_B2b_sub_49_p11)))

end YuHalf.Cert.Data

theorem solution :
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211844463734943602891819057152, 0, true⟩ ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10997636 10997636) (.lf 11468474 13211974)) (.spT (.lf 10980563 10980563) (.lf 11457252 13200752))) (.lf 18052481 18052481)) (.spT (.spC (.spT (.lf 10963567 10963567) (.lf 11441146 13176768)) (.spT (.lf 10946648 10946648) (.lf 11429973 13160008))) (.lf 18025060 18025060))) (.spC (.spT (.lf 23703194 23703194) (.lf 24501267 28283668)) (.spT (.lf 23681031 23681031) (.lf 24477293 28259694)))) (.spT (.spC (.spT (.spC (.spT (.lf 10929805 10929805) (.lf 11413666 13142023)) (.spT (.lf 10913037 10913037) (.lf 11402536 13125328))) (.lf 17997934 17997934)) (.spT (.spC (.spT (.lf 10896345 10896345) (.lf 11385906 13106951)) (.spT (.lf 10879728 10879728) (.lf 11374798 13090289))) (.lf 17971098 17971098))) (.spC (.spT (.lf 23659152 23659152) (.lf 24465452 28236443)) (.spT (.lf 23637554 23637554) (.lf 24453495 28212527))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10863185 10863185) (.lf 11358103 13071264)) (.spT (.lf 10846716 10846716) (.lf 11341473 13054634))) (.lf 17944547 17944547)) (.spT (.spC (.spT (.lf 10830319 10830319) (.lf 11330430 13038834)) (.spT (.lf 10813996 10813996) (.lf 11319365 13022237))) (.lf 17918279 17918279))) (.spC (.spT (.lf 23616232 23616232) (.lf 24441490 28192087)) (.spT (.lf 23595184 23595184) (.lf 24417621 28168218)))) (.spT (.spC (.spT (.spC (.spT (.lf 10797745 10797745) (.lf 11302811 13001676)) (.spT (.lf 10781566 10781566) (.lf 11291768 12985111))) (.lf 17892290 17892290)) (.spT (.spC (.spT (.lf 10765458 10765458) (.lf 11270111 12968450)) (.spT (.lf 10749420 10749420) (.lf 11259116 12951957))) (.lf 17866576 17866576))) (.spC (.spT (.lf 23574405 23574405) (.lf 24417645 28154646)) (.spT (.lf 23553892 23553892) (.lf 24393823 28118913)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423211999206239854275426181447680, 0, true⟩ ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10733454 10733454) (.lf 11249457 12935570)) (.spT (.lf 10717557 10717557) (.lf 11232986 12919100))) (.lf 17841132 17841132)) (.spT (.spC (.spT (.lf 10701729 10701729) (.lf 11221984 12903402)) (.spT (.lf 10685971 10685971) (.lf 11211025 12881484))) (.lf 17815957 17815957))) (.spC (.spT (.lf 23533641 23533641) (.lf 24372838 28095549)) (.spT (.lf 23513649 23513649) (.lf 24360954 28083666)))) (.spT (.spC (.spT (.spC (.spT (.lf 10670281 10670281) (.lf 11194587 12870474)) (.spT (.lf 10654660 10654660) (.lf 11178188 12848609))) (.lf 17791045 17791045)) (.spT (.spC (.spT (.lf 10639106 10639106) (.lf 11167558 12832910)) (.spT (.lf 10623620 10623620) (.lf 11151216 12816567))) (.lf 17766395 17766395))) (.spC (.spT (.lf 23493912 23493912) (.lf 24349036 28055249)) (.spT (.lf 23474427 23474427) (.lf 24325304 28031517))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10608200 10608200) (.lf 11140621 12804451)) (.spT (.lf 10592847 10592847) (.lf 11124341 12788172))) (.lf 17742001 17742001)) (.spT (.spC (.spT (.lf 10577559 10577559) (.lf 11113125 12769606)) (.spT (.lf 10562337 10562337) (.lf 11096838 12753319))) (.lf 17717862 17717862))) (.spC (.spT (.lf 23455190 23455190) (.lf 24319620 28008286)) (.spT (.lf 23436199 23436199) (.lf 24319620 27996376)))) (.spT (.spC (.spT (.spC (.spT (.lf 10547181 10547181) (.lf 11090722 12739933)) (.spT (.lf 10532089 10532089) (.lf 11069039 12718250))) (.lf 17693973 17693973)) (.spT (.spC (.spT (.lf 10517062 10517062) (.lf 11063755 12708327)) (.spT (.lf 10502098 10502098) (.lf 11047525 12686686))) (.lf 17670332 17670332))) (.spC (.spT (.lf 23417450 23417450) (.lf 24307780 27976661)) (.spT (.lf 23398940 23398940) (.lf 24283995 27952877)))))) = true) ∧
    (evalC4Tree fn4_B2b_s0_4 ⟨6277101735386680763835789423212153948744764947960543838208, 0, true⟩ ⟨6277101735386680763835789423212308691249675620494906228736, 0, true⟩ ⟨6277101735386680763835789423207666416102355444464034512896, 0, true⟩ ⟨6277101735386680763835789423208285386121998134601484075008, 0, true⟩
      (.spC (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10487198 10487198) (.lf 11042498 12674521)) (.spT (.lf 10472361 10472361) (.lf 11020994 12658392))) (.lf 17646935 17646935)) (.spT (.spC (.spT (.lf 10457587 10457587) (.lf 11010283 12640518)) (.spT (.lf 10442875 10442875) (.lf 10999552 12624421))) (.lf 17623780 17623780))) (.spC (.spT (.lf 23380666 23380666) (.lf 24272143 27929741)) (.spT (.lf 23362625 23362625) (.lf 24272143 27929741)))) (.spT (.spC (.spT (.spC (.spT (.lf 10428225 10428225) (.lf 10983439 12610227)) (.spT (.lf 10413637 10413637) (.lf 10972724 12594153))) (.lf 17600862 17600862)) (.spT (.spC (.spT (.lf 10399110 10399110) (.lf 10962029 12579046)) (.spT (.lf 10384644 10384644) (.lf 10951335 12568351))) (.lf 17578180 17578180))) (.spC (.spT (.lf 23344813 23344813) (.lf 24248434 27898171)) (.spT (.lf 23327229 23327229) (.lf 24236588 27874479))))) (.spC (.spT (.spC (.spT (.spC (.spT (.lf 10370238 10370238) (.lf 10935308 12547394)) (.spT (.lf 10355892 10355892) (.lf 10924624 12536710))) (.lf 17555730 17555730)) (.spT (.spC (.spT (.lf 10341606 10341606) (.lf 10913953 12517814)) (.spT (.lf 10327379 10327379) (.lf 10903295 12507156))) (.lf 17533510 17533510))) (.spC (.spT (.lf 23309868 23309868) (.lf 24224783 27857719)) (.spT (.lf 23292729 23292729) (.lf 24212954 27845890)))) (.spT (.spC (.spT (.spC (.spT (.lf 10313212 10313212) (.lf 10892668 12490252)) (.spT (.lf 10299102 10299102) (.lf 10876696 12474281))) (.lf 17511515 17511515)) (.spT (.spC (.spT (.lf 10285051 10285051) (.lf 10866064 12458718)) (.spT (.lf 10271058 10271058) (.lf 10855426 12448080))) (.lf 17489745 17489745))) (.spC (.spT (.lf 23275808 23275808) (.lf 24201126 27835036)) (.spT (.lf 23259103 23259103) (.lf 24189321 27811425)))))) = true) :=
  ⟨c4_B2b_sub_47, c4_B2b_sub_48, c4_B2b_sub_49⟩
